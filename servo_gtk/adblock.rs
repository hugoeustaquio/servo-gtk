/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

//! Lightweight ABP-like filter list engine used by the Servo runner to block
//! matching network requests in `WebViewDelegate::load_web_resource` and hide
//! global cosmetic `##selector` elements.

use std::collections::HashSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

const TYPE_SCRIPT: u16 = 1 << 0;
const TYPE_IMAGE: u16 = 1 << 1;
const TYPE_STYLESHEET: u16 = 1 << 2;
const TYPE_XHR: u16 = 1 << 3;
const TYPE_SUBDOCUMENT: u16 = 1 << 4;
const TYPE_MEDIA: u16 = 1 << 5;
const TYPE_FONT: u16 = 1 << 6;
const TYPE_DOCUMENT: u16 = 1 << 7;
const TYPE_OTHER: u16 = 1 << 8;

/// Maximum global cosmetic `##selector` rules injected as a UserStyleSheet.
pub const MAX_COSMETIC_RULES: usize = 500;

#[derive(Debug, Default)]
pub struct AdblockEngine {
    blocked_domains: HashSet<String>,
    blocked_tp_domains: HashSet<String>,
    allowed_domains: HashSet<String>,
    block_rules: Vec<NetworkRule>,
    allow_rules: Vec<NetworkRule>,
    cosmetic_selectors: Vec<String>,
    rule_count: usize,
}

#[derive(Debug)]
struct NetworkRule {
    pattern: String,
    anchor_domain: bool,
    anchor_start: bool,
    anchor_end: bool,
    match_case: bool,
    literal_hint: String,
    third_party: Option<bool>,
    type_include: u16,
    type_exclude: u16,
    include_domains: Vec<String>,
    exclude_domains: Vec<String>,
}

#[derive(Default)]
struct ParsedOptions {
    third_party: Option<bool>,
    match_case: bool,
    type_include: u16,
    type_exclude: u16,
    include_domains: Vec<String>,
    exclude_domains: Vec<String>,
}

impl ParsedOptions {
    fn is_domain_fast_path(&self) -> bool {
        !self.match_case
            && self.type_include == 0
            && self.type_exclude == 0
            && self.include_domains.is_empty()
            && self.exclude_domains.is_empty()
    }
}

impl AdblockEngine {
    pub fn new() -> Self {
        Self::default()
    }

    /// Load every regular, non-hidden filter list file inside `dir`.
    pub fn load_from_dir(dir: &Path) -> Self {
        let mut engine = Self::new();
        let Ok(entries) = fs::read_dir(dir) else {
            return engine;
        };
        let mut paths = Vec::new();
        for entry in entries.flatten() {
            let path = entry.path();
            let name = entry.file_name();
            if !name.to_string_lossy().starts_with('.') && path.is_file() {
                paths.push(path);
            }
        }
        paths.sort();
        for path in paths {
            if let Ok(text) = fs::read_to_string(&path) {
                engine.add_list(&text);
            }
        }
        engine
    }

    pub fn rule_count(&self) -> usize {
        self.rule_count
    }

    pub fn add_list(&mut self, text: &str) {
        for raw in text.lines() {
            self.add_line(raw);
        }
    }

    pub fn add_line(&mut self, raw: &str) {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('!') || line.starts_with('[') {
            return;
        }
        if let Some(domain) = parse_hosts_line(line) {
            self.blocked_domains.insert(domain);
            self.rule_count += 1;
            return;
        }
        if line.starts_with('#') {
            if let Some(sel) = line.strip_prefix("##")
                && self.cosmetic_selectors.len() < MAX_COSMETIC_RULES
                && is_safe_css_selector(sel)
            {
                self.cosmetic_selectors.push(sel.trim().to_string());
                self.rule_count += 1;
            }
            return;
        }
        if line.contains("##")
            || line.contains("#@#")
            || line.contains("#?#")
            || line.contains("#%#")
            || line.contains("#$#")
            || line.contains("#@$#")
        {
            return;
        }

        let (is_allow, body) = match line.strip_prefix("@@") {
            Some(rest) => (true, rest),
            None => (false, line),
        };
        if body.is_empty() {
            return;
        }
        let (pattern_raw, options_raw) = split_options(body);
        if pattern_raw.is_empty()
            || (pattern_raw.starts_with('/') && pattern_raw.ends_with('/') && pattern_raw.len() > 2)
        {
            return;
        }
        let Some(opts) = parse_options(options_raw) else {
            return;
        };

        if let Some(domain) = extract_pure_domain(pattern_raw)
            && opts.is_domain_fast_path()
        {
            if is_allow && opts.third_party.is_none() {
                self.allowed_domains.insert(domain);
                self.rule_count += 1;
                return;
            }
            if !is_allow && opts.third_party == Some(true) {
                self.blocked_tp_domains.insert(domain);
                self.rule_count += 1;
                return;
            }
            if !is_allow && opts.third_party.is_none() {
                self.blocked_domains.insert(domain);
                self.rule_count += 1;
                return;
            }
        }

        let Some(rule) = build_network_rule(pattern_raw, opts) else {
            return;
        };
        if is_allow {
            self.allow_rules.push(rule);
        } else {
            self.block_rules.push(rule);
        }
        self.rule_count += 1;
    }

    /// Return `true` if the request for `url` should be blocked.
    ///
    /// Top-level main-frame navigations (`is_main_frame == true`) are never
    /// blocked by subresource filter rules so search URLs (e.g. searching for
    /// "adblock") and direct navigation cannot break.
    pub fn should_block(
        &self,
        url: &str,
        referrer_url: Option<&str>,
        destination: &str,
        is_main_frame: bool,
    ) -> bool {
        if is_main_frame || self.rule_count == 0 || is_exempt_scheme(url) {
            return false;
        }
        let host = extract_host(url).unwrap_or("");
        let source_host = referrer_url.and_then(extract_host).unwrap_or("");
        let is_third_party = !source_host.is_empty()
            && !host.is_empty()
            && base_domain(host) != base_domain(source_host);
        let type_mask = destination_to_type_mask(destination);
        let url_lower = url.to_ascii_lowercase();

        if matches_domain_set(&self.allowed_domains, host)
            || self
                .allow_rules
                .iter()
                .any(|r| r.matches(url, &url_lower, source_host, is_third_party, type_mask))
        {
            return false;
        }
        if matches_domain_set(&self.blocked_domains, host)
            || (is_third_party && matches_domain_set(&self.blocked_tp_domains, host))
        {
            return true;
        }
        self.block_rules
            .iter()
            .any(|r| r.matches(url, &url_lower, source_host, is_third_party, type_mask))
    }

    pub fn cosmetic_css(&self) -> String {
        let mut css = String::new();
        for sel in &self.cosmetic_selectors {
            let _ = writeln!(&mut css, "{sel} {{ display: none !important; }}");
        }
        css
    }
}

fn destination_to_type_mask(dest: &str) -> u16 {
    match dest.to_ascii_lowercase().as_str() {
        "script" | "worker" | "sharedworker" | "serviceworker" => TYPE_SCRIPT,
        "image" => TYPE_IMAGE,
        "style" | "stylesheet" => TYPE_STYLESHEET,
        "iframe" | "frame" | "subdocument" => TYPE_SUBDOCUMENT,
        "audio" | "video" | "track" | "media" => TYPE_MEDIA,
        "font" => TYPE_FONT,
        "document" => TYPE_DOCUMENT,
        "" | "none" | "empty" | "xmlhttprequest" | "xhr" => TYPE_XHR | TYPE_OTHER,
        _ => TYPE_OTHER,
    }
}

fn split_options(body: &str) -> (&str, Option<&str>) {
    let Some(idx) = body.rfind('$') else {
        return (body, None);
    };
    let candidate = &body[idx + 1..];
    if candidate.is_empty() || candidate.contains('/') {
        return (body, None);
    }
    (&body[..idx], Some(candidate))
}

fn parse_options(raw: Option<&str>) -> Option<ParsedOptions> {
    let mut opts = ParsedOptions::default();
    let Some(raw) = raw else {
        return Some(opts);
    };
    for token in raw.split(',').map(str::trim).filter(|t| !t.is_empty()) {
        if let Some(doms) = token.strip_prefix("domain=") {
            for d in doms.split('|').filter(|d| !d.is_empty()) {
                if let Some(exc) = d.strip_prefix('~') {
                    opts.exclude_domains.push(exc.to_ascii_lowercase());
                } else {
                    opts.include_domains.push(d.to_ascii_lowercase());
                }
            }
            continue;
        }
        let (neg, name) = match token.strip_prefix('~') {
            Some(rest) => (true, rest),
            None => (false, token),
        };
        match name {
            "third-party" | "3p" => opts.third_party = Some(!neg),
            "first-party" | "1p" => opts.third_party = Some(neg),
            "match-case" => opts.match_case = !neg,
            "important" | "all" => {}
            other => {
                if let Some(bit) = option_type_bit(other) {
                    if neg {
                        opts.type_exclude |= bit;
                    } else {
                        opts.type_include |= bit;
                    }
                } else if !neg {
                    return None;
                }
            }
        }
    }
    Some(opts)
}

fn option_type_bit(name: &str) -> Option<u16> {
    Some(match name {
        "script" => TYPE_SCRIPT,
        "image" => TYPE_IMAGE,
        "stylesheet" | "css" => TYPE_STYLESHEET,
        "xmlhttprequest" | "xhr" | "fetch" => TYPE_XHR,
        "subdocument" | "frame" => TYPE_SUBDOCUMENT,
        "media" => TYPE_MEDIA,
        "font" => TYPE_FONT,
        "document" => TYPE_DOCUMENT,
        "other" | "ping" | "websocket" => TYPE_OTHER,
        _ => return None,
    })
}

fn parse_hosts_line(line: &str) -> Option<String> {
    let mut parts = line.split_whitespace();
    let ip = parts.next()?;
    if ip != "0.0.0.0" && ip != "127.0.0.1" {
        return None;
    }
    let host = parts.next()?.split('#').next()?.trim().to_ascii_lowercase();
    if host.is_empty() || host == "localhost" || !host.contains('.') {
        return None;
    }
    Some(host)
}

fn is_safe_css_selector(sel: &str) -> bool {
    let s = sel.trim();
    !s.is_empty()
        && !s.contains('{')
        && !s.contains('}')
        && !s.contains(":-abp-")
        && !s.contains(":has-text(")
        && !s.contains(":xpath(")
        && !s.contains("+js(")
        && !s.contains(":style(")
}

fn extract_pure_domain(pattern: &str) -> Option<String> {
    let domain = pattern.strip_prefix("||")?.strip_suffix('^')?;
    if !domain.is_empty()
        && domain.contains('.')
        && domain
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
    {
        Some(domain.to_ascii_lowercase())
    } else {
        None
    }
}

fn build_network_rule(raw: &str, opts: ParsedOptions) -> Option<NetworkRule> {
    let (anchor_domain, anchor_start, rest) = if let Some(r) = raw.strip_prefix("||") {
        (true, false, r)
    } else if let Some(r) = raw.strip_prefix('|') {
        (false, true, r)
    } else {
        (false, false, raw)
    };
    let (anchor_end, core) = match rest.strip_suffix('|') {
        Some(r) => (true, r),
        None => (false, rest),
    };
    if core.is_empty() {
        return None;
    }
    let pattern = if opts.match_case {
        core.to_string()
    } else {
        core.to_ascii_lowercase()
    };
    let literal_hint = pattern
        .split(['*', '^'])
        .max_by_key(|s| s.len())
        .unwrap_or("")
        .to_string();
    Some(NetworkRule {
        pattern,
        anchor_domain,
        anchor_start,
        anchor_end,
        match_case: opts.match_case,
        literal_hint,
        third_party: opts.third_party,
        type_include: opts.type_include,
        type_exclude: opts.type_exclude,
        include_domains: opts.include_domains,
        exclude_domains: opts.exclude_domains,
    })
}

impl NetworkRule {
    fn matches(&self, url: &str, url_lower: &str, src_host: &str, is_tp: bool, ty: u16) -> bool {
        if let Some(req_tp) = self.third_party && req_tp != is_tp {
            return false;
        }
        if self.type_include != 0 && (ty & self.type_include) == 0 {
            return false;
        }
        if self.type_exclude != 0 && (ty & self.type_exclude) != 0 {
            return false;
        }
        if !self.include_domains.is_empty()
            && !self.include_domains.iter().any(|d| host_matches_domain(src_host, d))
        {
            return false;
        }
        if self.exclude_domains.iter().any(|d| host_matches_domain(src_host, d)) {
            return false;
        }
        let hay = if self.match_case { url } else { url_lower };
        if !self.literal_hint.is_empty() && !hay.contains(&self.literal_hint) {
            return false;
        }
        if self.anchor_domain {
            let Some(after_scheme) = hay.find("://").map(|i| &hay[i + 3..]) else {
                return false;
            };
            let host_end = after_scheme.find(['/', '?', '#']).unwrap_or(after_scheme.len());
            let mut offset = 0usize;
            while offset < host_end {
                if abp_match(&self.pattern, &after_scheme[offset..], true, self.anchor_end) {
                    return true;
                }
                match after_scheme[offset..host_end].find('.') {
                    Some(dot) => offset += dot + 1,
                    None => break,
                }
            }
            false
        } else {
            abp_match(&self.pattern, hay, self.anchor_start, self.anchor_end)
        }
    }
}

fn abp_match(pat: &str, text: &str, anchor_start: bool, anchor_end: bool) -> bool {
    let parts: Vec<&str> = pat.split('*').collect();
    if anchor_start {
        return match_parts(&parts, text, anchor_end);
    }
    if parts[0].is_empty() {
        return match_parts(&parts[1..], text, anchor_end);
    }
    (0..=text.len()).any(|i| text.is_char_boundary(i) && match_parts(&parts, &text[i..], anchor_end))
}

fn match_parts(parts: &[&str], text: &str, anchor_end: bool) -> bool {
    let Some((&first, rest)) = parts.split_first() else {
        return !anchor_end || text.is_empty();
    };
    let Some(after) = match_segment_at_start(first, text) else {
        return false;
    };
    if rest.is_empty() {
        return !anchor_end || after.is_empty();
    }
    (0..=after.len()).any(|i| after.is_char_boundary(i) && match_parts(rest, &after[i..], anchor_end))
}

fn match_segment_at_start<'a>(seg: &str, text: &'a str) -> Option<&'a str> {
    let mut ti = 0usize;
    let tb = text.as_bytes();
    for &p in seg.as_bytes() {
        if p == b'^' {
            if ti == tb.len() {
                continue;
            }
            if is_separator(tb[ti]) {
                ti += 1;
                continue;
            }
            return None;
        }
        if ti >= tb.len() || tb[ti] != p {
            return None;
        }
        ti += 1;
    }
    Some(&text[ti..])
}

fn is_separator(b: u8) -> bool {
    !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'%'))
}

fn is_exempt_scheme(url: &str) -> bool {
    let u = url.trim();
    u.starts_with("about:")
        || u.starts_with("data:")
        || u.starts_with("file:")
        || u.starts_with("blob:")
}

fn extract_host(url: &str) -> Option<&str> {
    let after = url.split_once("://")?.1;
    let authority = after.split(['/', '?', '#']).next()?;
    let host_port = authority.rsplit_once('@').map_or(authority, |(_, h)| h);
    let host = host_port.split(':').next()?;
    (!host.is_empty()).then_some(host)
}

fn base_domain(host: &str) -> String {
    let lower = host.to_ascii_lowercase();
    let labels: Vec<&str> = lower.split('.').collect();
    if labels.len() >= 2 {
        format!("{}.{}", labels[labels.len() - 2], labels[labels.len() - 1])
    } else {
        lower
    }
}

fn host_matches_domain(host: &str, domain: &str) -> bool {
    let h = host.to_ascii_lowercase();
    h == domain
        || (h.len() > domain.len()
            && h.ends_with(domain)
            && h.as_bytes()[h.len() - domain.len() - 1] == b'.')
}

fn matches_domain_set(set: &HashSet<String>, host: &str) -> bool {
    if set.is_empty() || host.is_empty() {
        return false;
    }
    let lower = host.to_ascii_lowercase();
    let mut slice = lower.as_str();
    loop {
        if set.contains(slice) {
            return true;
        }
        match slice.find('.') {
            Some(dot) => slice = &slice[dot + 1..],
            None => return false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blocks_abp_domains_and_respects_exceptions() {
        let mut engine = AdblockEngine::new();
        engine.add_list(
            "\
[Adblock Plus 2.0]
! Comment line
||doubleclick.net^
@@||safe.doubleclick.net^
||tracker.example.com^$third-party
/ads/banner*.js$script
##.ad-banner
",
        );

        assert!(engine.should_block("https://pubads.doubleclick.net/gampad", None, "Script", false));
        assert!(!engine.should_block("https://pubads.doubleclick.net/gampad", None, "Document", true));
        assert!(!engine.should_block("https://safe.doubleclick.net/ok.js", None, "Script", false));
        assert!(engine.should_block(
            "https://tracker.example.com/p.js",
            Some("https://news.org/article"),
            "Script",
            false,
        ));
        assert!(!engine.should_block(
            "https://tracker.example.com/p.js",
            Some("https://www.example.com/page"),
            "Script",
            false,
        ));
        assert!(engine.should_block("https://site.org/ads/banner_top.js", None, "Script", false));
        assert!(!engine.should_block("https://site.org/ads/banner_top.js", None, "Image", false));
        assert!(!engine.should_block("data:text/html,<h1>hi</h1>", None, "Document", false));
        assert!(engine.cosmetic_css().contains(".ad-banner { display: none !important; }"));
    }
}

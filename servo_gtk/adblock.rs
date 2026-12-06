/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

//! Lightweight ABP-like filter list engine used by the Servo runner to block
//! matching network requests in `WebViewDelegate::load_web_resource`, inject
//! global + domain-scoped cosmetic `##selector` / `#@#selector` stylesheets,
//! and auto-collapse blocked `<img>`/`<iframe>`/`<object>`/`<embed>` elements.

use std::collections::{HashMap, HashSet};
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

/// Maximum complex global cosmetic `##selector` rules injected as a UserStyleSheet.
/// Plain `#id`/`.class` selectors are uncapped because Servo's Stylo indexes them in
/// O(1) hash maps and groups them into comma-separated CSS blocks for fast parsing.
pub const MAX_GLOBAL_COMPLEX_COSMETIC_RULES: usize = 2500;
/// Maximum domain-scoped cosmetic selectors injected for a single host.
pub const MAX_SITE_COSMETIC_RULES: usize = 1000;
const SIMPLE_GROUP_CHUNK: usize = 128;

/// Result of evaluating a subresource request against the adblock engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BlockDecision {
    pub blocked: bool,
    /// Whether the matching DOM element (`<img>`/`<iframe>`/etc.) should be collapsed.
    /// Defaults to `true` for blocked requests unless overridden by `$~collapse`.
    pub collapse: bool,
}

impl BlockDecision {
    pub const ALLOW: Self = Self {
        blocked: false,
        collapse: false,
    };
}

#[derive(Debug, Clone)]
struct DomainCosmeticRule {
    selector: String,
    excludes: Vec<String>,
}

#[derive(Debug, Default)]
pub struct AdblockEngine {
    blocked_domains: HashSet<String>,
    blocked_tp_domains: HashSet<String>,
    allowed_domains: HashSet<String>,
    block_rules: Vec<NetworkRule>,
    allow_rules: Vec<NetworkRule>,
    /// Fast global `#id` / `.class` cosmetic selectors (deduplicated).
    global_simple_cosmetics: Vec<String>,
    global_simple_seen: HashSet<String>,
    /// Complex global cosmetic selectors (emitted one rule per line for fault isolation).
    global_complex_cosmetics: Vec<String>,
    global_complex_seen: HashSet<String>,
    /// Global cosmetic exceptions (`#@#selector`).
    global_cosmetic_exceptions: HashSet<String>,
    /// Domain-scoped cosmetic hiding rules keyed by positive domain (`example.com##sel`).
    domain_cosmetic_hides: HashMap<String, Vec<DomainCosmeticRule>>,
    /// Domain-scoped cosmetic exceptions keyed by domain (`example.com#@#sel` or `~example.com##sel`).
    domain_cosmetic_exceptions: HashMap<String, HashSet<String>>,
    rule_count: usize,
}

#[derive(Debug)]
struct NetworkRule {
    pattern: String,
    anchor_domain: bool,
    anchor_start: bool,
    anchor_end: bool,
    match_case: bool,
    collapse: bool,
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
    collapse: Option<bool>,
    type_include: u16,
    type_exclude: u16,
    include_domains: Vec<String>,
    exclude_domains: Vec<String>,
}

impl ParsedOptions {
    fn is_domain_fast_path(&self) -> bool {
        !self.match_case
            && self.collapse != Some(false)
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

        // Ignore extended/procedural/scriptlet/snippet cosmetic syntaxes.
        if line.contains("#?#")
            || line.contains("#%#")
            || line.contains("#$#")
            || line.contains("#@$#")
            || line.contains("#@?#")
        {
            return;
        }

        // Cosmetic exception rule: `[domains]#@#selector`
        if let Some((domains_part, sel)) = split_cosmetic_rule(line, "#@#") {
            self.add_cosmetic_exception(domains_part, sel);
            return;
        }

        // Cosmetic hiding rule: `[domains]##selector`
        if let Some((domains_part, sel)) = split_cosmetic_rule(line, "##") {
            self.add_cosmetic_hide(domains_part, sel);
            return;
        }

        if line.starts_with('#') {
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

    fn push_global_cosmetic(&mut self, selector: &str) {
        if is_simple_css_selector(selector) {
            if self.global_simple_seen.insert(selector.to_string()) {
                self.global_simple_cosmetics.push(selector.to_string());
                self.rule_count += 1;
            }
        } else if self.global_complex_cosmetics.len() < MAX_GLOBAL_COMPLEX_COSMETIC_RULES
            && self.global_complex_seen.insert(selector.to_string())
        {
            self.global_complex_cosmetics.push(selector.to_string());
            self.rule_count += 1;
        }
    }

    fn add_cosmetic_hide(&mut self, domains_part: &str, sel_raw: &str) {
        let sel = sel_raw.trim();
        if !is_safe_css_selector(sel) {
            return;
        }
        if domains_part.is_empty() {
            self.push_global_cosmetic(sel);
            return;
        }
        let Some((includes, excludes)) = parse_cosmetic_domains(domains_part) else {
            return;
        };
        if includes.is_empty() {
            // Negative-only domains (`~example.com##.ad`): global rule excluded on those domains.
            self.push_global_cosmetic(sel);
            for dom in excludes {
                self.domain_cosmetic_exceptions
                    .entry(dom)
                    .or_default()
                    .insert(sel.to_string());
            }
            return;
        }
        for dom in includes {
            self.domain_cosmetic_hides
                .entry(dom)
                .or_default()
                .push(DomainCosmeticRule {
                    selector: sel.to_string(),
                    excludes: excludes.clone(),
                });
        }
        self.rule_count += 1;
    }

    fn add_cosmetic_exception(&mut self, domains_part: &str, sel_raw: &str) {
        let sel = sel_raw.trim();
        if !is_safe_css_selector(sel) {
            return;
        }
        if domains_part.is_empty() {
            if self.global_cosmetic_exceptions.insert(sel.to_string()) {
                self.rule_count += 1;
            }
            return;
        }
        let Some((includes, _excludes)) = parse_cosmetic_domains(domains_part) else {
            return;
        };
        if includes.is_empty() {
            return;
        }
        for dom in includes {
            self.domain_cosmetic_exceptions
                .entry(dom)
                .or_default()
                .insert(sel.to_string());
        }
        self.rule_count += 1;
    }

    /// Evaluate whether `url` should be blocked and whether its DOM element should collapse.
    ///
    /// Top-level main-frame navigations (`is_main_frame == true`) are never
    /// blocked by subresource filter rules so search URLs and direct navigation cannot break.
    pub fn check_request(
        &self,
        url: &str,
        referrer_url: Option<&str>,
        destination: &str,
        is_main_frame: bool,
    ) -> BlockDecision {
        if is_main_frame || self.rule_count == 0 || is_exempt_scheme(url) {
            return BlockDecision::ALLOW;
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
            return BlockDecision::ALLOW;
        }
        if matches_domain_set(&self.blocked_domains, host)
            || (is_third_party && matches_domain_set(&self.blocked_tp_domains, host))
        {
            return BlockDecision {
                blocked: true,
                collapse: true,
            };
        }
        if let Some(rule) = self
            .block_rules
            .iter()
            .find(|r| r.matches(url, &url_lower, source_host, is_third_party, type_mask))
        {
            return BlockDecision {
                blocked: true,
                collapse: rule.collapse,
            };
        }
        BlockDecision::ALLOW
    }

    /// Convenience wrapper returning only whether `url` should be blocked.
    pub fn should_block(
        &self,
        url: &str,
        referrer_url: Option<&str>,
        destination: &str,
        is_main_frame: bool,
    ) -> bool {
        self.check_request(url, referrer_url, destination, is_main_frame)
            .blocked
    }

    /// Build the default global cosmetic stylesheet (simple `#id`/`.class` rules prioritized
    /// and grouped, followed by complex rules up to [`MAX_GLOBAL_COSMETIC_RULES`]).
    pub fn cosmetic_css(&self) -> String {
        self.build_global_cosmetic_css(None)
    }

    /// Return `true` if `host` (or any parent domain) has a domain `#@#` exception that
    /// could override an active global cosmetic rule.
    pub fn has_domain_cosmetic_exceptions(&self, host: &str) -> bool {
        let lower = host.to_ascii_lowercase();
        let mut slice = lower.as_str();
        while !slice.is_empty() {
            if let Some(excs) = self.domain_cosmetic_exceptions.get(slice)
                && excs.iter().any(|s| {
                    self.global_simple_seen.contains(s) || self.global_complex_seen.contains(s)
                })
            {
                return true;
            }
            match slice.find('.') {
                Some(dot) => slice = &slice[dot + 1..],
                None => break,
            }
        }
        false
    }

    /// Build the global cosmetic stylesheet excluding any rules excepted for `host`.
    pub fn global_cosmetic_css_for_host(&self, host: &str) -> String {
        let excluded = self.collect_domain_exceptions(host);
        self.build_global_cosmetic_css(Some(&excluded))
    }

    fn build_global_cosmetic_css(&self, extra_excluded: Option<&HashSet<&str>>) -> String {
        let is_excluded = |s: &str| {
            self.global_cosmetic_exceptions.contains(s)
                || extra_excluded.is_some_and(|ex| ex.contains(s))
        };
        let mut simple = Vec::with_capacity(self.global_simple_cosmetics.len());
        for sel in &self.global_simple_cosmetics {
            if !is_excluded(sel) {
                simple.push(sel.as_str());
            }
        }
        let mut complex = Vec::new();
        for sel in &self.global_complex_cosmetics {
            if complex.len() >= MAX_GLOBAL_COMPLEX_COSMETIC_RULES {
                break;
            }
            if !is_excluded(sel) {
                complex.push(sel.as_str());
            }
        }
        format_cosmetic_css(&simple, &complex)
    }

    /// Build the per-site cosmetic stylesheet containing only domain-scoped rules
    /// matching `host` (and its parent domains), respecting `#@#` exceptions.
    pub fn site_cosmetic_css_for_host(&self, host: &str) -> String {
        if host.is_empty() || self.domain_cosmetic_hides.is_empty() {
            return String::new();
        }
        let lower = host.to_ascii_lowercase();
        let excluded = self.collect_domain_exceptions(&lower);
        let mut seen: HashSet<&str> = HashSet::new();
        let mut simple = Vec::new();
        let mut complex = Vec::new();
        let mut count = 0usize;

        let mut slice = lower.as_str();
        while !slice.is_empty() && count < MAX_SITE_COSMETIC_RULES {
            if let Some(rules) = self.domain_cosmetic_hides.get(slice) {
                for rule in rules {
                    if count >= MAX_SITE_COSMETIC_RULES {
                        break;
                    }
                    let sel = rule.selector.as_str();
                    if self.global_cosmetic_exceptions.contains(sel)
                        || excluded.contains(sel)
                        || rule
                            .excludes
                            .iter()
                            .any(|ex| host_matches_domain(&lower, ex))
                    {
                        continue;
                    }
                    if seen.insert(sel) {
                        if is_simple_css_selector(sel) {
                            simple.push(sel);
                        } else {
                            complex.push(sel);
                        }
                        count += 1;
                    }
                }
            }
            match slice.find('.') {
                Some(dot) => slice = &slice[dot + 1..],
                None => break,
            }
        }

        format_cosmetic_css(&simple, &complex)
    }

    fn collect_domain_exceptions(&self, host_lower: &str) -> HashSet<&str> {
        let mut excluded = HashSet::new();
        if self.domain_cosmetic_exceptions.is_empty() || host_lower.is_empty() {
            return excluded;
        }
        let mut slice = host_lower;
        while !slice.is_empty() {
            if let Some(set) = self.domain_cosmetic_exceptions.get(slice) {
                for sel in set {
                    excluded.insert(sel.as_str());
                }
            }
            match slice.find('.') {
                Some(dot) => slice = &slice[dot + 1..],
                None => break,
            }
        }
        excluded
    }
}

/// Extract the lowercase hostname from an HTTP(S) URL, returning `None` for non-host URLs.
pub fn extract_host_owned(url: &str) -> Option<String> {
    if is_exempt_scheme(url) {
        return None;
    }
    extract_host(url).map(|h| h.to_ascii_lowercase())
}

/// Return `true` when a blocked Fetch destination represents a visual DOM element
/// (`<img>`, `<iframe>`, `<object>`, `<embed>`) that should be collapsed to remove blank boxes.
pub fn is_collapsible_destination(dest: &str) -> bool {
    matches!(
        dest.to_ascii_lowercase().as_str(),
        "image" | "iframe" | "frame" | "subdocument" | "object" | "embed"
    )
}

/// Build a tiny, CSP-safe JavaScript snippet that collapses DOM elements whose resolved
/// source URL matches any entry in `blocked_urls`.
pub fn collapse_blocked_elements_script(blocked_urls: &[String]) -> Option<String> {
    if blocked_urls.is_empty() {
        return None;
    }
    let json = serde_json::to_string(blocked_urls).ok()?;
    Some(format!(
        "(function(u){{var s=new Set(u),els=document.querySelectorAll('img,iframe,object,embed');\
         for(var i=0;i<els.length;i++){{var e=els[i],r=e.currentSrc||e.src||e.data||'';\
         if(r&&s.has(r))e.style.setProperty('display','none','important');}}}})({json});"
    ))
}

fn format_cosmetic_css(simple: &[&str], complex: &[&str]) -> String {
    let mut css = String::new();
    for chunk in simple.chunks(SIMPLE_GROUP_CHUNK) {
        for (i, sel) in chunk.iter().enumerate() {
            if i > 0 {
                css.push(',');
            }
            css.push_str(sel);
        }
        css.push_str(" { display: none !important; }\n");
    }
    for sel in complex {
        let _ = writeln!(&mut css, "{sel} {{ display: none !important; }}");
    }
    css
}

fn split_cosmetic_rule<'a>(line: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let (left, right) = line.split_once(sep)?;
    let domains = left.trim();
    if !domains.is_empty() && !is_valid_cosmetic_domain_list(domains) {
        return None;
    }
    Some((domains, right))
}

fn is_valid_cosmetic_domain_list(s: &str) -> bool {
    s.bytes().all(|b| {
        b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'~' | b',' | b' ' | b'\t')
    })
}

fn parse_cosmetic_domains(raw: &str) -> Option<(Vec<String>, Vec<String>)> {
    let mut includes = Vec::new();
    let mut excludes = Vec::new();
    for tok in raw.split(',').map(str::trim).filter(|t| !t.is_empty()) {
        let (neg, dom) = match tok.strip_prefix('~') {
            Some(rest) => (true, rest.trim()),
            None => (false, tok),
        };
        if dom.is_empty() || !dom.contains('.') {
            return None;
        }
        let lower = dom.to_ascii_lowercase();
        if neg {
            excludes.push(lower);
        } else {
            includes.push(lower);
        }
    }
    if includes.is_empty() && excludes.is_empty() {
        return None;
    }
    Some((includes, excludes))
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
            "collapse" => opts.collapse = Some(!neg),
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
        && !s.contains(['{', '}', '\n', '\r'])
        && !s.contains(":-abp-")
        && !s.contains(":has-text(")
        && !s.contains(":xpath(")
        && !s.contains("+js(")
        && !s.contains(":style(")
        && !s.contains(":upward(")
        && !s.contains(":remove(")
        && !s.contains(":matches-css(")
        && !s.contains(":matches-path(")
        && !s.contains(":watch-attr(")
}

/// Return `true` for plain `#id` or `.class` CSS selectors guaranteed to parse
/// validly and index into Stylo's O(1) hash maps.
fn is_simple_css_selector(sel: &str) -> bool {
    let bytes = sel.as_bytes();
    if bytes.len() < 2 || (bytes[0] != b'#' && bytes[0] != b'.') {
        return false;
    }
    let rest_start = match bytes[1] {
        b'a'..=b'z' | b'A'..=b'Z' | b'_' => 2,
        b'-' => {
            if bytes.len() < 3 || !(bytes[2].is_ascii_alphabetic() || bytes[2] == b'_') {
                return false;
            }
            3
        }
        _ => return false,
    };
    bytes[rest_start..]
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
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
        collapse: opts.collapse.unwrap_or(true),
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
        if let Some(req_tp) = self.third_party
            && req_tp != is_tp
        {
            return false;
        }
        if self.type_include != 0 && (ty & self.type_include) == 0 {
            return false;
        }
        if self.type_exclude != 0 && (ty & self.type_exclude) != 0 {
            return false;
        }
        if !self.include_domains.is_empty()
            && !self
                .include_domains
                .iter()
                .any(|d| host_matches_domain(src_host, d))
        {
            return false;
        }
        if self
            .exclude_domains
            .iter()
            .any(|d| host_matches_domain(src_host, d))
        {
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
            let host_end = after_scheme
                .find(['/', '?', '#'])
                .unwrap_or(after_scheme.len());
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
    (0..=text.len())
        .any(|i| text.is_char_boundary(i) && match_parts(&parts, &text[i..], anchor_end))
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
    (0..=after.len())
        .any(|i| after.is_char_boundary(i) && match_parts(rest, &after[i..], anchor_end))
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
||nocollapse.example.com^$~collapse
##.ad-banner
###top-ad
news.example.com,~clean.news.example.com##.sponsored-slot
news.example.com#@#.ad-banner
~exempt.org##.global-promo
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

        // Collapse defaults to true unless $~collapse is set.
        let collapsed = engine.check_request("https://doubleclick.net/ad.png", None, "Image", false);
        assert_eq!(
            collapsed,
            BlockDecision {
                blocked: true,
                collapse: true
            }
        );
        let kept = engine.check_request("https://nocollapse.example.com/ad.png", None, "Image", false);
        assert_eq!(
            kept,
            BlockDecision {
                blocked: true,
                collapse: false
            }
        );

        // Global cosmetics group simple #id/.class selectors.
        let global = engine.cosmetic_css();
        assert!(global.contains(".ad-banner,#top-ad,.global-promo { display: none !important; }"));

        // Domain-scoped cosmetics apply to matching subdomains and honor ~exclusions.
        let news_site = engine.site_cosmetic_css_for_host("www.news.example.com");
        assert!(news_site.contains(".sponsored-slot { display: none !important; }"));
        assert!(engine.site_cosmetic_css_for_host("clean.news.example.com").is_empty());
        assert!(engine.site_cosmetic_css_for_host("other.org").is_empty());

        // Domain #@#-exceptions and ~domain rules suppress matching global selectors.
        assert!(engine.has_domain_cosmetic_exceptions("www.news.example.com"));
        let news_global = engine.global_cosmetic_css_for_host("www.news.example.com");
        assert!(!news_global.contains(".ad-banner"));
        assert!(news_global.contains("#top-ad"));

        assert!(engine.has_domain_cosmetic_exceptions("exempt.org"));
        let exempt_global = engine.global_cosmetic_css_for_host("exempt.org");
        assert!(!exempt_global.contains(".global-promo"));
        assert!(exempt_global.contains(".ad-banner"));

        // Auto-collapse helper targets visual elements only.
        assert!(is_collapsible_destination("Image"));
        assert!(is_collapsible_destination("Iframe"));
        assert!(!is_collapsible_destination("Script"));
        let script = collapse_blocked_elements_script(&["https://ads.test/a.png".to_string()]).unwrap();
        assert!(script.contains("https://ads.test/a.png"));
        assert!(script.contains("display','none','important'"));
    }

    #[test]
    fn simple_global_cosmetics_are_uncapped_past_2500() {
        let mut engine = AdblockEngine::new();
        for i in 0..3000 {
            engine.add_line(&format!("##.ad-slot-{i}"));
        }
        engine.add_line("##.publicidade");
        let css = engine.cosmetic_css();
        assert!(css.contains(".ad-slot-0"));
        assert!(css.contains(".ad-slot-2999"));
        assert!(css.contains(".publicidade"));
        assert!(!is_simple_css_selector(".-123"));
        assert!(!is_simple_css_selector(".--custom"));
        assert!(is_simple_css_selector(".-ad-box"));
    }
}

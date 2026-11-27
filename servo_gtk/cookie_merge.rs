/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

//! Safe multi-tab merging of Servo's `cookie_jar.json` during runner shutdown.
//!
//! Because each `servo-gtk` tab runs in its own runner subprocess with an
//! in-memory copy of `cookie_jar.json`, closing an idle tab after a logged-in
//! tab would otherwise overwrite the logged-in tab's cookies. Merging on-disk
//! cookies with the runner's flushed jar under an advisory file lock preserves
//! the newest cookie for every `(domain, name, path)` tuple.

use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::path::Path;

use serde_json::{Map, Value};

const COOKIE_JAR_FILE: &str = "cookie_jar.json";
const LOCK_FILE: &str = ".cookie_jar.lock";

/// Advisory exclusive file lock guard (Unix `flock`).
pub(crate) struct CookieJarLock {
    _file: File,
}

impl CookieJarLock {
    pub fn acquire(config_dir: &Path) -> Option<Self> {
        let _ = fs::create_dir_all(config_dir);
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .open(config_dir.join(LOCK_FILE))
            .ok()?;
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd;
            const LOCK_EX: i32 = 2;
            unsafe extern "C" {
                fn flock(fd: i32, operation: i32) -> i32;
            }
            unsafe {
                flock(file.as_raw_fd(), LOCK_EX);
            }
        }
        Some(Self { _file: file })
    }
}

/// Snapshot the raw `cookie_jar.json` currently on disk before Servo flushes.
pub(crate) fn read_existing_cookie_jar(config_dir: &Path) -> Option<Value> {
    let raw = fs::read_to_string(config_dir.join(COOKIE_JAR_FILE)).ok()?;
    serde_json::from_str(&raw).ok()
}

/// Merge `existing` (from disk before `drop(servo)`) into the freshly flushed
/// `cookie_jar.json` written by Servo, keeping the newer entry for each cookie.
pub(crate) fn merge_flushed_cookie_jar(config_dir: &Path, existing: Option<Value>) {
    let Some(existing) = existing else {
        return;
    };
    let path = config_dir.join(COOKIE_JAR_FILE);
    let Ok(raw_new) = fs::read_to_string(&path) else {
        return;
    };
    let Ok(flushed) = serde_json::from_str::<Value>(&raw_new) else {
        return;
    };
    let merged = merge_cookie_jar_values(existing, flushed);
    if let Ok(json) = serde_json::to_string(&merged) {
        let tmp = config_dir.join(format!(".cookie_jar.tmp.{}", std::process::id()));
        if fs::write(&tmp, json.as_bytes()).is_ok() {
            let _ = fs::rename(&tmp, &path);
        }
    }
}

/// Pure JSON merge of two Servo `cookie_jar.json` payloads.
pub(crate) fn merge_cookie_jar_values(existing: Value, flushed: Value) -> Value {
    let mut base = match flushed {
        Value::Object(map) => map,
        other => return other,
    };
    let existing_map = existing
        .get("cookies_map")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    let flushed_map = base
        .get("cookies_map")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();

    let mut merged_domains: Map<String, Value> = Map::new();
    let mut all_domains: Vec<String> = existing_map
        .keys()
        .chain(flushed_map.keys())
        .cloned()
        .collect();
    all_domains.sort();
    all_domains.dedup();

    for domain in all_domains {
        let mut by_key: HashMap<(String, String), Value> = HashMap::new();
        for source in [existing_map.get(&domain), flushed_map.get(&domain)] {
            let Some(entries) = source.and_then(Value::as_array) else {
                continue;
            };
            for entry in entries {
                let key = cookie_identity(entry);
                match by_key.get(&key) {
                    Some(prev) if cookie_timestamp(prev) > cookie_timestamp(entry) => {}
                    _ => {
                        by_key.insert(key, entry.clone());
                    }
                }
            }
        }
        let mut combined: Vec<Value> = by_key.into_values().collect();
        combined.sort_by_key(|v| cookie_identity(v));
        merged_domains.insert(domain, Value::Array(combined));
    }

    base.insert("cookies_map".to_string(), Value::Object(merged_domains));
    Value::Object(base)
}

fn cookie_identity(entry: &Value) -> (String, String) {
    let raw = entry.get("cookie").and_then(Value::as_str).unwrap_or("");
    let mut parts = raw.split(';');
    let first = parts.next().unwrap_or("").trim();
    let name = first.split_once('=').map_or(first, |(n, _)| n.trim());
    let path = parts
        .find_map(|attr| {
            let (k, v) = attr.trim().split_once('=')?;
            k.eq_ignore_ascii_case("path").then(|| v.trim())
        })
        .unwrap_or("/");
    (name.to_string(), path.to_string())
}

fn cookie_timestamp(entry: &Value) -> (u64, u64) {
    let ts = entry
        .get("last_access")
        .or_else(|| entry.get("creation_time"));
    let secs = ts
        .and_then(|t| t.get("secs_since_epoch"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let nanos = ts
        .and_then(|t| t.get("nanos_since_epoch"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    (secs, nanos)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn merge_keeps_newer_cookies_and_preserves_other_domains() {
        let existing = json!({
            "version": 1,
            "max_per_host": 150,
            "cookies_map": {
                "google.com": [
                    { "cookie": "SID=logged_in; Path=/", "last_access": { "secs_since_epoch": 200, "nanos_since_epoch": 0 } }
                ],
                "example.com": [
                    { "cookie": "theme=dark; Path=/", "last_access": { "secs_since_epoch": 150, "nanos_since_epoch": 0 } }
                ]
            }
        });
        let flushed = json!({
            "version": 1,
            "max_per_host": 150,
            "cookies_map": {
                "example.com": [
                    { "cookie": "theme=old; Path=/", "last_access": { "secs_since_epoch": 100, "nanos_since_epoch": 0 } },
                    { "cookie": "new=1; Path=/", "last_access": { "secs_since_epoch": 250, "nanos_since_epoch": 0 } }
                ]
            }
        });

        let merged = merge_cookie_jar_values(existing, flushed);
        let map = merged["cookies_map"].as_object().unwrap();
        assert_eq!(map["google.com"].as_array().unwrap().len(), 1);
        assert_eq!(map["google.com"][0]["cookie"], "SID=logged_in; Path=/");

        let ex = map["example.com"].as_array().unwrap();
        assert_eq!(ex.len(), 2);
        assert!(ex.iter().any(|c| c["cookie"] == "theme=dark; Path=/"));
        assert!(ex.iter().any(|c| c["cookie"] == "new=1; Path=/"));
    }
}

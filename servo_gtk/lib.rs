/* This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/. */

/// C-ABI / FFI layer, exposing the library's GObjects to C and
/// GObject-Introspection consumers. Split into one submodule per class.
#[path = "ffi/lib.rs"]
pub mod ffi;
pub mod adblock;
mod cookie_merge;
pub mod key_tables;
pub mod proto_ipc;
mod resource_reader;
pub mod runner;
pub mod servo_runner;
pub mod user_content;
pub mod web_view;

pub use user_content::{UserContentManager, UserScript, UserStyleSheet};
pub use web_view::{LoadEvent, WebView};

/// Hand off to the Servo runner subprocess if this process was spawned as one.
///
/// Consumers MUST call this as the very first statement in their `main()`.
/// When the process was launched as the runner subprocess, this runs the
/// runner and terminates the process without returning. Otherwise it returns
/// immediately and normal application startup can proceed.
pub fn run_as_runner_if_requested() {
    runner::run_if_requested();
}

/// Configure the directory where Servo runner subprocesses store session data
/// (cookies, HTTP cache, webstorage, HSTS, auth cache).
///
/// Must be called before spawning any [`WebView`]. When unset, runners default
/// to `$XDG_CONFIG_HOME/servo-gtk`.
pub fn set_config_dir(path: std::path::PathBuf) {
    servo_runner::set_config_dir(path);
}

/// Configure the HTTP `User-Agent` (and `navigator.userAgent`) used by newly
/// spawned Servo runner subprocesses.
///
/// When unset or empty, runners fall back to Servo's built-in default.
pub fn set_user_agent(user_agent: String) {
    servo_runner::set_user_agent(user_agent);
}

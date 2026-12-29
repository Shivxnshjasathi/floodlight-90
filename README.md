# Floodlight 90

A 3D night-match football game for the browser, with FIFA/PES-style controls, realistic players and spoken commentary. It has a manager career, a national-teams cup and two-player matches, and it runs on phones, laptops and desktops.

## Run it

This web build cannot be opened by double-clicking `index.html`. Serve the project folder locally instead; the game engine and assets are included in the folder.

```sh
cd floodlight_football_site
python3 -m http.server 8000
```

Then open `http://localhost:8000`. On a phone, open `http://<your computer's IP>:8000` on the same Wi-Fi, turn it sideways, and add it to the home screen for full screen. To put it on the internet, see **Publish it** below.

Keep the full folder together when serving: the game uses files from `a/`, `assets/` and `icons/`, as well as `index.html`.

## Ways to play

| Mode | What it is |
| --- | --- |
| **Quick match** | Any two clubs, 11 v 11 or 7 v 7, with extra time and penalties if you want them. |
| **Manager career** | Take over one of 66 clubs in the Albion Premier League, Liga Ibérica or Continental Soccer League. Buy and sell players, pick the team, and play for the league, the domestic cup and the Champions Cup. The board can sack you, and other clubs can hire you. |
| **Nations Cup** | Take one of 57 countries through a 48-team tournament, from naming a squad to the final. |
| **Two players** | One screen, no internet needed. Play each other or share a team, with any mix of keyboard, controllers and touch. Career and Nations Cup matches can be played by two people as well. |

In a career or a cup, each match can be played, managed from the touchline or simulated.

All clubs and players are invented. The countries are real, their players are not.

## Nations Cup rules

The format follows the 2026 World Cup regulations:

- Twelve groups of four. The top two and the eight best third-placed teams reach the round of 32.
- Teams level on points are separated by their results against each other first, then goal difference and goals in all group matches, then cards, then world ranking.
- Level knock-out matches go to extra time, then penalties.
- Five substitutions in three stoppages, plus one of each in extra time. A head injury allows an extra change.
- Two bookings in different matches mean a one-match ban. Single bookings are wiped after the group stage and after the quarter-finals.
- Hot matches have a drinks break in each half.

The **Rules** tab in the tournament explains the rest.

## Saving

Careers, tournaments and half-finished matches save by themselves in the browser. Close the tab at any time and pick up from the front page. There are three career slots and one tournament.

Saves stay in that browser, on that device and at that address. Clearing site data deletes them, and private windows forget them. To keep a copy or move a career to another device, use **Office > Back up to a file**, then **Load a backup file** on an empty career slot.

## Your own music

The songs in `assets/music` play in the menus, on pause and, more quietly, behind the half-time and full-time statistics. They fade out when play starts.

Pick a song or change the music and crowd volume under **Settings > Sound & input**. If you publish the game, only include songs you are allowed to share.

## Controls

The full list is in the game under **Controls**, and it shows the right button names for the pad you are holding.

| With the ball | Keyboard | Xbox | PlayStation |
| --- | --- | --- | --- |
| Move | WASD or arrows | Left stick | Left stick |
| Sprint / close control | Shift / C | RT / LT | R2 / L2 |
| Pass (hold for power) | S or J | A | ✕ |
| Through ball | W or L | Y | △ |
| Lob or cross | A or U | X | □ |
| Shoot (hold for power) | D or K | B | ○ |
| Curl / chip modifier | E / Q | RB / LB | R1 / L1 |
| Feint past a defender | | Flick right stick | Flick right stick |

| Without the ball | Keyboard | Xbox | PlayStation |
| --- | --- | --- | --- |
| Contain, tap to tackle | S or J | A | ✕ |
| Standing / slide tackle | D or K / A or U | B / X | ○ / □ |
| Rush the keeper | W or L | Y | △ |
| Switch player | Q | LB or right stick | L1 or right stick |
| Second man press | E | RB | R1 |
| Camera / pause / skip replay | V / Esc / Space | View / Menu / A | Create / Options / ✕ |

If you steer with the arrow keys, WASD becomes the action keys. If you steer with WASD, use J K L U. The game works out which one you are using.

Plug in or pair a controller at any time and press a button to wake it. If a phone does not see the pad over plain `http://`, use an `https://` host, because some browsers only allow controllers on secure pages.

Prefer PES? **Settings > Sound & input > Controller layout > PES style** puts shoot on X / □.

## Publish it

Upload this complete folder to any static-site host; it does not need a server component.

- **Cloudflare Pages** suits heavy traffic. Requests for static files are free and unlimited, with a limit of 25 MB per file.
- **GitHub Pages** is fine to begin with. It has a soft limit of 100 GB a month and is not meant for commercial sites.

After changing the game or songs, upload all updated files together. Players get the update on their next visit, download only what changed, and keep their saves.

A first visit downloads about 2.5 to 4 MB before the menu, and about 14 MB in total once a match has been played. Later visits download next to nothing, and the game then works offline too.

## If it runs slowly

The game picks a quality level for your device and lowers the resolution by itself when needed. To go further, open **Settings > Graphics** and choose Low, or set the frame rate to 30 FPS to save battery. Press `F` for a frame-rate counter. The half-time and full-time scenes can be skipped with any button, or switched off under **Cutscenes**. **Background blur** sets how soft the background looks in close-ups.

You can also force a level in the address, for example `index.html?q=low`.

## Developer and feedback

Developed by [Shivansh](https://github.com/Shivxnshjasathi).

- [GitHub profile](https://github.com/Shivxnshjasathi)
- [Buy me a coffee](https://buymeacoffee.com/shivxnsh)
- [Send feedback](https://forms.gle/FQZX2LMGZqKTYukv5)
- [Contact: shivanshjasathi1@gmail.com](mailto:shivanshjasathi1@gmail.com)

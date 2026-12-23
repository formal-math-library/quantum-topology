# Audit tables

These tables were written by AI auditors. Later tables supersede earlier ones. The newest is `known-faults.csv`, followed by the tables starting with 9. Many findings in the older tables have since been repaired.

| File | What it holds |
|---|---|
| `0-serious-findings.csv` | Serious faults found by the audits. |
| `1a-ballooning-scan.csv` | Proof files scanned for ballooning, with the number of definitions and lines that only each proof reaches. |
| `1b-what-the-proofs-define.csv` | Definitions made for proofs, with what each one is. |
| `2-assay-all-declarations.csv` | Results of the assay across the library. |
| `3a-assay-undecided-pinnacles.csv` | Results of the assay for declarations beneath pinnacles listed as undecided. |
| `3b-assay-beneath-large-proofs.csv` | Results of the assay for declarations beneath large proofs. |
| `4a-six-tests-all-items.csv` | The result of the six tests for each declaration tested. |
| `4b-six-tests-all-faults.csv` | The faults those tests found, with their severity. |
| `5a-420-against-their-papers.csv` | How many parts of its main result each listed pinnacle leaves out, and which. |
| `5b-missing-parts.csv` | Each left-out part in full, with its source. |
| `6-definition-checks.csv` | Results of checking definitions against their sources, with the checkers' notes. |
| `8a-newer-six-tests-serious-findings.csv` | Serious faults found by the six tests. |
| `8b-newer-six-tests-all-faults.csv` | All faults found in the newer round of the six tests, with their severity. |
| `9a-changed-declarations-all-items.csv` | Results of the six tests on declarations that changed after the audit. |
| `9b-changed-declarations-all-faults.csv` | The faults found in those changed declarations. |
| `9d-left-out-parts.csv` | The latest state of each part that had been left out of a main result. |
| `known-faults.csv` | This table lists the faults known at release, each with its grade, the reason, any theorem that proves agreement with the source, and the pinnacles above it. |

## Terms

- **Declaration:** a definition or statement in the Lean library.
- **Pinnacle:** one of the main results that the library tracks, each with other results and definitions beneath it.
- **Assay:** a comparison of each declaration with the text it cites.
- **Six tests:** a fixed set of six checks of a declaration against its source.
- **Ballooning:** when a proof defines unusually many notions of its own.

Where a table says that a source differs or fails, it reports how AI auditors read that source. We do not assert that
the authors are wrong.

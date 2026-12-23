# Quantum topology in Lean

Maintained by David Jordan and Shayne Longpre. Not an officially supported Anthropic product. Issues are welcome. Pull requests from outside are not accepted for now: see [CONTRIBUTING.md](CONTRIBUTING.md).

A Lean 4 library of quantum topology and the mathematics around it: knots and braids, 3- and 4-manifolds, quantum
groups, tensor categories, topological field theories, knot homologies and topological phases. It proves 1,819
results, most of them from the literature, including those grouped under 421 landmarks that we call pinnacles. Of
these pinnacles, 380 are fully proved, among them the geometric Langlands equivalence in characteristic zero, in a
formulation of our own, with its supporting results; 34 more contain conjectures stated without proof; in 5 Lean
contradicts our reading of a listed result, or part of one; one contains a result that is left open (see below); and
one a published result that is not yet proved here. In all, 58 conjectures are stated without proof. Beyond the
pinnacles, it proves 62 theorems that a definition agrees with the definition in its source, and 7 further
results. The library has 356,343 Lean files and 77 million lines.
More pinnacles will be added in the same format.

To browse the library, clone it and open `wiki/index.html`.

## What is here

| Folder or file | Contents |
|---|---|
| `library/` | The Lean project |
| `pinnacles/` | The pinnacles, their results and sources, the definitions with the grade of any known fault, the definitions under review, the files beneath each pinnacle, the axioms each check printed, the catalogue, the claims that Lean contradicts, and the differences from a source that the library states openly |
| `wiki/` | A website that explains the 421 pinnacles in English: statements, the last steps of the proofs, key lemmas and definitions. AI wrote it with a generator designed by David Jordan, Agnes Beaudry and Nima Afkhami-Jeddi. It works offline. `wiki/papers/` holds, for each pinnacle, a book of background and a paper |
| `browse/` | A website of every result, definition, source and known fault, which works offline |
| `english/` | Definitions and statements read back into English by AI |
| `audit/` | Tables of what the audits found: see [audit/README.md](audit/README.md) |
| `docs/conventions.md` | How the library reads passages that their sources leave open |
| `STANDARD.md` | A draft standard for a finished pinnacle, not yet applied to these tables |
| `tools/` | A script that checks the files for private material |
| `third_party/` | Mathlib's licence, and MathJax with its licence |
| `BIBLIOGRAPHY.md` | The sources behind the citation keys |
| `ATTRIBUTION.md` | Files adapted from Mathlib |
| `CONTRIBUTING.md` | How to report a mismatch |
| `SECURITY.md` | How to build safely and report a vulnerability |
| `CODE_OF_CONDUCT.md` | The code of conduct and how to report a breach |
| `LICENSE-CC-BY-4.0` | The licence of the English text |

## Inside the library

Each result has three parts. `pinnacles/results.csv` says where they are.

- **The statement**, `foo`, is in a file whose name ends in `Statements.lean`. It ends in `sorry` on purpose.
- **The proof**, `foo_proved`, is in a separate file.
- **The check**, in `Check/`, shows that the proof has the type of the statement and prints its axioms.

The library also holds tests of definitions, proofs that different definitions agree, and further checked results that
are listed only in `pinnacles/axioms.csv`.

Comments give further reading after `See more:`, works cited without a link after `Original citation:`, the attribution
of a result after `First proved or stated (we believe):`, choices of interpretation after `Convention:`, the line of a
proof after `Route:` and the result's identifier after `Catalogue:`.

## How far to trust it

- **Proofs.** Lean checks them. `pinnacles/axioms.csv` shows that each result rests only on `propext`,
  `Classical.choice` and `Quot.sound`. The library declares no axioms and does not use `native_decide`. Every Lean file
  was built from source, in shares on many machines. This exact
  copy has not been built in one run.
- **Definitions.** Lean cannot tell whether a definition means what its source means. We call 412 pinnacles finished:
  AI readers know of no critical fault beneath their results and of no major fault that the library does not state
  openly, and no definition still owes a proof that it agrees with its source. AI made this judgement, and it misses
  faults. 5 more meet the same bar and contain a claim that Lean contradicts. The other 4 are unfinished: one has a
  result still to prove, and in three a definition or statement is not yet shown to match its source;
  `pinnacles/definitions-under-review.csv` names them and says what is missing. In 4 pinnacles a definition or
  result is known to differ from its source in more than a detail, and the library says so;
  `pinnacles/openly-stated-differences.csv` lists them.
- **Review.** Mathematicians audited parts of the library. None has refereed the proofs. Most audits were done by AI.
  `audit/known-faults.csv` is the current list of faults. The older tables in `audit/` record what earlier audits
  found, and many of those findings have since been repaired.
- **Unproved statements.** Besides the conjectures, about 80 other statements have no proof here.
  `audit/9d-left-out-parts.csv` lists parts of main results that are left out or only stated.
- **Further reading.** The `See more:` lines were written by AI. They point to texts, open ones where possible, that
  state the same definition or result. These are not always the texts we used when writing the library. Where the work
  first cited has no open copy, or its terms limit use, it is named after `Original citation:` without a link, and an
  open text follows after `See more:`. Each listed result also says who, we believe, first proved or stated it; this
  too is an AI judgement, given without a link. Links go only to arXiv, authors' own pages, their institutions, course
  pages, publishers, open archives and open projects such as Wikipedia. A few books with no open copy stand after
  `See more:` by name. Names of files and declarations such as `refuted` refer to our reading. If you find a wrong reference, please open an issue.
- **Known faults.** `audit/known-faults.csv` lists 94 minor faults, 4 major differences from a source that
  the library states openly, and 34 issues that we trace to the literature. An AI panel graded them.
  `pinnacles/openly-stated-differences.csv` is a separate list, by pinnacle, and the two overlap only in part.
  Definitions in which a fault was found, and which no result here needs, were left out.
- **Claims that Lean contradicts.** For 44 published claims and conjectures, Lean contradicts our formal reading. We
  share them so that the authors and others can check whether our reading is the intended one; we do not assert that
  the authors are wrong. `pinnacles/claims-lean-contradicts.csv` lists each claim with the Lean theorem against our
  reading, which has not been refereed. For most of these claims the library states or proves a modified form instead.
  For one proposition of Ozsváth and Szabó on the contact class, Lean has an example that seems to contradict it; an
  expert has yet to check it, so it is left open and not listed.

## Building

Install [elan](https://github.com/leanprover/elan), which fetches Lean 4.33.1. Mathlib is pinned to v4.33.1.

```
# clone this repository first
cd library                # inside the clone
lake exe cache get        # download Mathlib, already built
lake build Check.R0001    # check one result
lake build                # check all results
lake build Canon          # build every file
```

Checking all results takes many hours on a large machine.

## How it was made

Claude wrote the Lean, working as teams of agents. David Jordan and Shayne Longpre led the project. David led the
mathematical direction and audited the library. Agnes Beaudry and Nima Afkhami-Jeddi gave expert guidance and
co-designed the grading and verification. Shayne Longpre and Tianyi Peng led the engineering at Anthropic.

## Licence

Copyright 2026 Anthropic PBC. Licensed under the Apache License 2.0, except where noted.

See `LICENSE`, `NOTICE` and `ATTRIBUTION.md`.

All text that is not code is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This covers the
text in `wiki/`, `browse/`, `english/`, `docs/`, `pinnacles/` and `audit/`, as well as `STANDARD.md` and the other
Markdown files. The text of the licence is in `LICENSE-CC-BY-4.0`.

Parts by David Jordan, Agnes Beaudry and Nima Afkhami-Jeddi are credited in `NOTICE`.

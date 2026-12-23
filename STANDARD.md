# The standard

Draft. What a pinnacle must meet to be on the finished list, how an issue is classed, and what a library must bring
to be entered here.

## 1. The finished list

A pinnacle is on the finished list only if all of these hold on the copy of the library in this repository.

1. Every result is stated, its statement has been read as matching its source, and Lean accepts its proof. No part
   of a main result is left out or unproved.
2. It is a theorem. A pinnacle that holds an open conjecture, stated and not proved, is not on the list.
3. Nothing above minor stands beneath it, by any audit on record. A most-serious finding of an earlier audit that
   has not been rechecked counts as standing.
4. No declaration beneath it was changed after its audit without being audited again.
5. The library builds from a clean copy, and the proof of each result rests on Lean's three standard axioms only.

Every other pinnacle is on the needs-attention list, with the reason and what a person has to do.

A result is formalised as the full statement its source makes. Where the library proves less, or something else,
the difference is stated beside the declaration and in the report; a narrower statement is never passed off under
the name of the wider one.

## 2. Classes of issue

| Class | Meaning | Colour in the figures |
|---|---|---|
| Critical | The declaration says something other than its source, and a main result is emptied or changed by it. | red |
| Major | The declaration differs from its source in a way that changes what is proved. | orange |
| Comparison owed | The notion is defined by a characterisation or a formula where the source defines it otherwise, and nothing in the library proves the two agree. One step below major, whether or not the library says so. | orange |
| Suspected | A referee doubts the declaration and no compiled check has settled it. | hollow |
| Stated difference | The declaration differs from its source and the library says so clearly, beside the declaration. | yellow |
| Minor | A difference that does not change what is proved. | blue |

Rules for classing:

- A class of critical or major needs a compiled check: a Lean file that builds and shows the fault. A finding that
  rests on reading alone is at most suspected.
- A difference is a fault only when a case is named, in the source's own setting, on which the library and the
  source disagree.
- A fault is counted for the declaration it is shown for. It is counted for a declaration built on that one only
  where it is a genuine fault of the later declaration too.
- A comparison owed is closed by a Lean proof of agreement, or by the source's own passage where the source itself
  defines the notion in the library's form.
- Where two referees differ, the graver reading stands until a third decides.
- A point about the source's own wording is classed by its effect on what the library proves.

## 3. What a library brings to be entered

Entries and pull requests from outside are not accepted for now.

1. **Further reading.** After `See more:`, each result names a published text that states it, with the page, and each
   definition cites a passage that states it.
2. **Tests before definitions.** For each definition, tests written from the source by an agent that has not seen
   the definition, frozen before the definition is written, with deliberately wrong definitions that the tests must
   reject.
3. **Statements read back.** Each statement read back into words by a reader who has not seen the source, and the
   reading compared with the source.
4. **Proofs.** No `sorry` and no added axiom in a proof. A check file for each result that shows the proof has the
   type of its statement and prints its axioms.
5. **An audit to this standard.** The tests of the audit tooling run on every definition and statement beneath each
   pinnacle, with a table of every flagged row, the compiled check behind each grave one, and a referee's class for
   each.
6. **A clean build** from an empty folder, with its log.
7. **A referee report for each pinnacle**, generated from the tables, that lists every issue on record and says what
   was not checked.
8. **A record of what changed after the audit**, so that rule 4 of the finished list can be checked by script.

## 4. What the standard does not give

It does not certify a proof. A mathematician who reads a finished pinnacle and its report, and agrees, is the only
certification there is.

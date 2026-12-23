/-
Finite sequences of circles and intervals.
-/
import Mathlib.Data.List.Basic

/-!
# Sequences of circles and intervals

Lauda and Pfeiffer take as objects of `2Cob^ext` the finite sequences with entries in `{0, 1}`,
`0` for a circle and `1` for an interval.

## Main definitions

* `OpenClosedWord`: the sequences.
* `OpenClosedWord.circle`, `OpenClosedWord.interval`: the sequences `(0)` and `(1)`.
-/

/-- An object of `2Cob^ext`, the category with a single colour, whose objects are written without
the colours: a finite sequence with entries in `{0, 1}`, the entry `0` standing for a circle and
the entry `1` for an interval.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
@[ext]
structure OpenClosedWord : Type where
  /-- The sequence. -/
  seq : List (Fin 2)

namespace OpenClosedWord

/-- The circle, as the sequence `(0)`.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
def circle : OpenClosedWord := ⟨[0]⟩

/-- The interval, as the sequence `(1)`.

See more: lauda-pfeiffer-open-closed-strings p.16 -/
def interval : OpenClosedWord := ⟨[1]⟩

end OpenClosedWord

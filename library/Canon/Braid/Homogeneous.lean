import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# Homogeneous braid words

Stallings calls a word in the Artin generators of a braid group homogeneous when every generator
occurs in it and always with the same sign of the exponent.

## Main definition

* `Braid.IsHomogeneous w`: the word `w`, a list of generators with signs, is homogeneous.
-/

namespace Braid

/-- A word `w` in the generators `σ_1, …, σ_{m-1}` of the braid group on `m` strands and their
inverses, a list of pairs of an index and a sign, is **homogeneous** when every generator occurs
in it, itself or as its inverse, and none occurs both itself and as its inverse.

See more: standard textbooks
Convention: it is a property of the word, as in Stallings's work, not of the braid; on one strand there is no generator and the empty word is homogeneous. -/
def IsHomogeneous {m : ℕ} (w : List (Fin (m - 1) × Bool)) : Prop :=
  ∀ i : Fin (m - 1),
    (∃ s : Bool, (i, s) ∈ w) ∧ ¬ ((i, true) ∈ w ∧ (i, false) ∈ w)

end Braid

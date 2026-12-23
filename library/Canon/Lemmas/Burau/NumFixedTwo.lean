/-
The number of vectors over `ℤ/2` fixed by the Burau matrix of a braid at `t = -1`.
-/
import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.YangBaxter.VectorKauffman

/-!
# Vectors over `ℤ/2` fixed by the Burau matrix at `t = -1`

Over `ℤ/2` the Burau matrix of a braid at `t = -1` is the permutation matrix of the braid, so
the vectors it fixes are the vectors that are constant on the cycles of the permutation.

## Main result

* `Burau.numFixed_two_eq_two_pow_numCycles`: the Burau matrix at `t = -1` of a braid fixes
  `2 ^ c` vectors over `ℤ/2`, where `c` is the number of cycles of the permutation of the braid.
-/

namespace Burau

/-- The Burau matrix at `t = -1` of a braid fixes `2 ^ c` vectors over `ℤ/2`, where `c` is the
number of cycles of the permutation of the braid. -/
theorem numFixed_two_eq_two_pow_numCycles {n : ℕ} (β : Braid.BraidGroup n) :
    numFixed 2 β = 2 ^ Diagram.numCycles (Braid.BraidGroup.toPerm n β) := by
  have h1 : (-1 : (ZMod 2)ˣ) = 1 := by decide
  rw [numFixed, h1, ← Diagram.numCycles_inv, ← YangBaxter.card_filter_comp_eq 2,
    ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [rep_one_one_mulVec]
  exact eq_comm

end Burau

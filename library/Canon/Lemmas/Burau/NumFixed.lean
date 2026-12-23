/-
The number of vectors over `ℤ/p` fixed by the Burau matrix of a braid at `t = -1`.
-/
import Canon.Lemmas.Burau.FixedVectors
import Mathlib.Data.ZMod.Basic

/-!
# Vectors over `ℤ/p` fixed by the Burau matrix at `t = -1`

At `t = -1` the Burau matrix of the generator `σ i` replaces the coordinates `(c i, c (i + 1))` of
a vector by `(2 c i - c (i + 1), c i)`: this is the rule by which the colours of a Fox colouring
change at a crossing.  The number of vectors over `ℤ/p` that the matrix of a braid fixes is the
number of Fox colourings modulo `p` of the closure of the braid.

## Main definition

* `Burau.numFixed p β`: the number of vectors over `ℤ/p` fixed by the Burau matrix of `β` at
  `t = -1`.
-/

namespace Burau

open Matrix

/-- The number of vectors over `ℤ/p` that are fixed by the Burau matrix at `t = -1` of the braid
`β` on `n` strands; it is `0` when there are infinitely many, which happens for `p = 0` only. -/
noncomputable def numFixed (p : ℕ) {n : ℕ} (β : Braid.BraidGroup n) : ℕ :=
  Nat.card {v : Fin n → ZMod p // (rep (-1 : (ZMod p)ˣ) 1 n β).val *ᵥ v = v}

end Burau

/-
Counting the vectors fixed by a Burau matrix at `t = -1` from a diagonal form of the matrix.
-/
import Canon.Lemmas.Burau.ColouringHom
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.LinearAlgebra.SmithCount

/-!
# Fixed vectors of a Burau matrix from a diagonal form

Let `B` be the Burau matrix at `t = -1` of a braid, with integer entries.  If `U * (B - 1) * V`
is a diagonal matrix with entries `d i` for two invertible integer matrices `U` and `V`, then the
number of vectors over `ℤ/N` fixed by `B` is the product of the numbers `gcd (d i) N`: the fixed
vectors are the solutions modulo `N` of the system `(B - 1) v = 0`, which are counted by
`Matrix.card_mulVec_eq_zero_of_diagonal`.

## Main results

* `Burau.numFixed_eq_natCard_sub_one_mulVec`: the fixed vectors of `B` are the vectors killed by
  `B - 1`.
* `Burau.numFixed_eq_prod_gcd`: the number of fixed vectors from a diagonal form.
-/

namespace Burau

open Matrix

variable {n : ℕ}

/-- The vectors over `ℤ/N` fixed by the Burau matrix `B` of a braid at `t = -1` are the vectors
killed by `B - 1`. -/
theorem numFixed_eq_natCard_sub_one_mulVec (N : ℕ) (β : Braid.BraidGroup n) :
    numFixed N β = Nat.card {v : Fin n → ZMod N //
      ((rep (-1 : (ZMod N)ˣ) 1 n β).val - 1) *ᵥ v = 0} := by
  rw [numFixed]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [sub_mulVec, one_mulVec, sub_eq_zero]

/-- **Fixed vectors from a diagonal form.**  Let `B` be the integer Burau matrix at `t = -1` of
a braid on `n` strands.  If `U * (B - 1) * V` is the diagonal matrix with entries `d i`, for
invertible integer matrices `U` and `V`, then for `N ≠ 0` the number of vectors over `ℤ/N`
fixed by the Burau matrix is the product of the numbers `gcd (d i) N`. -/
theorem numFixed_eq_prod_gcd (N : ℕ) [NeZero N] (β : Braid.BraidGroup n)
    {U V : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U) (hV : IsUnit V) {d : Fin n → ℤ}
    (h : U * ((rep (-1 : ℤˣ) 1 n β).val - 1) * V = diagonal d) :
    numFixed N β = ∏ i, Nat.gcd (d i).natAbs N := by
  obtain ⟨U, rfl⟩ := hU
  obtain ⟨V, rfl⟩ := hV
  rw [numFixed_eq_natCard_sub_one_mulVec,
    ← card_mulVec_eq_zero_of_diagonal _ U.val U⁻¹.val V.val V⁻¹.val d h (Units.inv_mul U)
      (Units.mul_inv V) N, rep_neg_one_zmod]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [Matrix.map_sub Int.cast Int.cast_sub, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  rfl

end Burau

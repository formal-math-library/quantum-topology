import Canon.Burau.RowReduced
import Canon.Lemmas.Burau.Rep

/-!
# The two forms of the reduced Burau representation

The row form of the matrix of a generator is `D Mᵀ D`, for the matrix `M` of the column form
`Burau.reducedBurau` and the diagonal matrix `D` of alternating signs. Transposition reverses
products, so the matrix of a braid in row form is obtained from the matrix of the reversed braid
in column form.

## Main statements

* `Braid.BraidGroup.unop_reverse_unop_reverse`: reversal of braids is an involution.
* `Burau.rowReducedBurau_val_eq_transpose_reverse`: the matrix of a braid in row form.
* `Burau.rowReducedBurau_eq_one_iff_reverse`: the kernel of the row form is the reversed kernel.
-/

open LaurentPolynomial MulOpposite

namespace Braid.BraidGroup

variable {n : ℕ}

/-- Reversal of braids: the homomorphism to the opposite group that fixes every Artin
generator, so that a word goes to the word with its letters in the opposite order. -/
def reverse (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  lift (fun i => op (σ i))
    (fun i j h => by rw [← op_mul, ← op_mul, σ_comm h])
    (fun i j h => by rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc,
      σ_braid h])

/-- Reversal fixes every generator. -/
@[simp]
theorem reverse_σ (i : Fin (n - 1)) : reverse n (σ i) = op (σ i) :=
  lift_σ _ _ _ i

/-- Reversal of braids is an involution. -/
theorem unop_reverse_unop_reverse (β : BraidGroup n) :
    (reverse n (reverse n β).unop).unop = β := by
  induction β using Burau.braid_induction with
  | one => simp
  | σ i => simp
  | inv β h => rw [map_inv, unop_inv, map_inv, unop_inv, h]
  | mul β γ h₁ h₂ => rw [map_mul, unop_mul, map_mul, unop_mul, h₁, h₂]

/-- The reversed braid is trivial only for the trivial braid. -/
theorem unop_reverse_eq_one_iff {β : BraidGroup n} : (reverse n β).unop = 1 ↔ β = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one, unop_one]⟩
  rw [← unop_reverse_unop_reverse β, h, map_one, unop_one]

end Braid.BraidGroup

namespace Burau

open Matrix Braid.BraidGroup

variable {m : ℕ}

/-- The matrix of a braid in row form is `D Nᵀ D`, with `N` the reduced Burau matrix of the
reversed braid and `D` the matrix of alternating signs. -/
theorem rowReducedBurau_val_eq_transpose_reverse (β : Braid.BraidGroup m) :
    (rowReducedBurau m β).val = alternatingSigns (m - 1) *
      (reducedBurau m (reverse m β).unop).valᵀ * alternatingSigns (m - 1) := by
  induction β using braid_induction with
  | one => simp [alternatingSigns_mul_self]
  | σ i =>
    rw [reverse_σ, unop_op, reducedBurau_σ_val, rowReducedBurau, lift_σ, IsUnit.unit_spec,
      rowReducedGeneratorMatrix_eq_transpose]
  | inv β h =>
    rw [map_inv, map_inv, unop_inv, map_inv]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [h, ← alternatingSigns_transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one, mul_one, alternatingSigns_mul_self]
  | mul β γ h₁ h₂ =>
    rw [map_mul, map_mul, unop_mul, map_mul, Units.val_mul, Units.val_mul,
      alternatingSigns_transpose_mul, h₁, h₂]

/-- The kernel of the row form is the reversed kernel of the reduced Burau representation. -/
theorem rowReducedBurau_eq_one_iff_reverse (β : Braid.BraidGroup m) :
    rowReducedBurau m β = 1 ↔ reducedBurau m (reverse m β).unop = 1 := by
  rw [Units.ext_iff, Units.ext_iff, rowReducedBurau_val_eq_transpose_reverse, Units.val_one]
  constructor
  · intro h
    have h' := congrArg (fun A => alternatingSigns (m - 1) * A * alternatingSigns (m - 1)) h
    simp only [Matrix.mul_assoc, alternatingSigns_mul_self, mul_one] at h'
    rw [← Matrix.mul_assoc, alternatingSigns_mul_self, one_mul] at h'
    exact Matrix.transpose_eq_one.mp h'
  · intro h
    rw [h, Matrix.transpose_one, mul_one, alternatingSigns_mul_self]

end Burau

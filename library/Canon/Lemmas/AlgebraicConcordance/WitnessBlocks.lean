/-
Block diagonal forms of genus one Seifert matrices.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Genus one blocks

The forms used to show that the algebraic concordance group is large are orthogonal sums of the
genus one matrices with rows `a, 1` and `0, b`.

## Main results

* `AlgConc.Witness.dotProduct_blockDiagonal'_mulVec`: the form of a block diagonal matrix.
* `AlgConc.Witness.dotProduct_twist_mulVec`: the form of a genus one matrix.

This file contains lemmas and the auxiliary `AlgConc.Witness.twist` only.
-/

open Matrix

namespace AlgConc.Witness

/-- The genus one matrix with rows `a, 1` and `0, b`. -/
def twist (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; 0, b]

/-- The determinant of the skew part of a genus one matrix is one. -/
theorem det_twist_sub_transpose (a b : ℤ) : (twist a b - (twist a b)ᵀ).det = 1 := by
  simp [twist, det_fin_two]

/-- The form of a genus one matrix, over any ring. -/
theorem dotProduct_twist_mulVec {R : Type*} [CommRing R] (a b : ℤ) (u v : Fin 2 → R) :
    u ⬝ᵥ (twist a b).map (Int.cast : ℤ → R) *ᵥ v =
      a * u 0 * v 0 + u 0 * v 1 + b * u 1 * v 1 := by
  simp [twist, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- The form of a block diagonal matrix is the sum of the forms of its blocks. -/
theorem dotProduct_blockDiagonal'_mulVec {R : Type*} [CommRing R] {o : Type*} [Fintype o]
    [DecidableEq o] {m : o → Type*} [∀ i, Fintype (m i)] (M : ∀ i, Matrix (m i) (m i) R)
    (u v : (Σ i, m i) → R) :
    u ⬝ᵥ blockDiagonal' M *ᵥ v =
      ∑ i, (fun j => u ⟨i, j⟩) ⬝ᵥ M i *ᵥ fun j => v ⟨i, j⟩ := by
  simp only [dotProduct, mulVec, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [blockDiagonal'_apply_eq]
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ => by simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk)]
  · simp

/-- The form of a sum of genus one matrices, over any ring. -/
theorem dotProduct_twistSum_mulVec {R : Type*} [CommRing R] {o : Type*} [Fintype o]
    [DecidableEq o] (a b : o → ℤ) (u v : (Σ _ : o, Fin 2) → R) :
    u ⬝ᵥ (blockDiagonal' fun i => twist (a i) (b i)).map (Int.cast : ℤ → R) *ᵥ v =
      ∑ i, ((a i : R) * u ⟨i, 0⟩ * v ⟨i, 0⟩ + u ⟨i, 0⟩ * v ⟨i, 1⟩ +
        (b i : R) * u ⟨i, 1⟩ * v ⟨i, 1⟩) := by
  rw [blockDiagonal'_map _ _ Int.cast_zero, dotProduct_blockDiagonal'_mulVec]
  exact Finset.sum_congr rfl fun i _ => dotProduct_twist_mulVec _ _ _ _

end AlgConc.Witness

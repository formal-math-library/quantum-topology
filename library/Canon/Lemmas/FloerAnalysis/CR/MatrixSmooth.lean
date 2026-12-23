/-
Smooth families of matrices, entry by entry: determinants and inverses.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Smooth families of matrices

A family of matrices is smooth when all its entries are.  Then so are their
determinants and, where the determinant does not vanish, their inverses.

## Main results

* `FloerAnalysis.CR.contDiff_matrix_det`,
  `FloerAnalysis.CR.contDiff_matrix_inv`.
-/

namespace FloerAnalysis.CR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 : Type*}
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {r : WithTop ℕ∞}
  {n : Type*} [Fintype n]

variable [DecidableEq n]

/-- The determinant of a smooth family of matrices is smooth. -/
theorem contDiff_matrix_det {A : E → Matrix n n 𝕜}
    (hA : ∀ i j, ContDiff ℝ r fun x => A x i j) : ContDiff ℝ r fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => hA _ _)

/-- The adjugate of a smooth family of matrices is smooth. -/
theorem contDiff_matrix_adjugate {A : E → Matrix n n 𝕜}
    (hA : ∀ i j, ContDiff ℝ r fun x => A x i j) (i j : n) :
    ContDiff ℝ r fun x => (A x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_matrix_det fun k l => ?_
  by_cases h : k = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact hA k l

/-- The inverse of a smooth family of invertible matrices is smooth. -/
theorem contDiff_matrix_inv {A : E → Matrix n n 𝕜}
    (hA : ∀ i j, ContDiff ℝ r fun x => A x i j) (hd : ∀ x, (A x).det ≠ 0) (i j : n) :
    ContDiff ℝ r fun x => (A x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((contDiff_matrix_det hA).inv hd).mul (contDiff_matrix_adjugate hA i j)

end FloerAnalysis.CR

/-
Tests for the number κ of a partition.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.Combinatorics.Young.ContentSum.Sanity

/-!
# Tests for κ

* values on small diagrams;
* it is twice the content sum of the library, so it is even and transposition changes its sign.
-/

namespace YoungDiagram.KappaSanity

open Finset

/-- The number κ is twice the sum of the contents. -/
theorem kappa_eq_two_mul_contentSum (μ : YoungDiagram) : μ.kappa = 2 * μ.contentSum := by
  rw [ContentSumSanity.two_mul_contentSum_eq_sum_rowLen μ le_rfl, kappa,
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by ring

/-- The number κ is even. -/
theorem even_kappa (μ : YoungDiagram) : Even μ.kappa := by
  rw [kappa_eq_two_mul_contentSum]
  exact even_two_mul _

/-- Transposition changes the sign of κ. -/
theorem kappa_transpose (μ : YoungDiagram) : μ.transpose.kappa = -μ.kappa := by
  rw [kappa_eq_two_mul_contentSum, kappa_eq_two_mul_contentSum,
    ContentSumSanity.contentSum_transpose, mul_neg]

/-- Values: a box, a row and a column of three boxes, and the diagrams `(3, 1)` and `(2, 2, 1)`. -/
theorem kappa_values :
    (⊥ : YoungDiagram).kappa = 0 ∧ (ofRowLens [1] (by decide)).kappa = 0 ∧
      (ofRowLens [3] (by decide)).kappa = 6 ∧ (ofRowLens [1, 1, 1] (by decide)).kappa = -6 ∧
      (ofRowLens [3, 1] (by decide)).kappa = 4 ∧ (ofRowLens [2, 2, 1] (by decide)).kappa = -4 := by
  have h := ContentSumSanity.contentSum_values
  simp only [kappa_eq_two_mul_contentSum, h]
  norm_num

end YoungDiagram.KappaSanity

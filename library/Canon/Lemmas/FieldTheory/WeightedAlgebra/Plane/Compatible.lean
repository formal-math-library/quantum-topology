/-
The contractions of the weighted algebra of the plane are compatible with its translation ghosts.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Compatible
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane.GaugeFixing

/-!
# Compatible contractions for the plane

## Main results

* `BVTheory.isCompatible_planeGhosts`
-/

noncomputable section

namespace BVTheory

open InnerTranslations WeightedAlgebra

/-- The derivation for the second coordinate is minus a contraction. -/
theorem matrix_planeGhosts (i : Fin 2) :
    planeGhosts.matrix i = if i = 1 then -planeContractions.matrix 1 else 0 := by
  ext a b
  fin_cases i
  · simp [TranslationGhosts.matrix, planeGhosts]
  · simp [TranslationGhosts.matrix, planeGhosts, planeContractions]

/-- The contractions of the plane are compatible with the generators of the translations. -/
theorem isCompatible_planeGhosts : planeGhosts.IsCompatible planeContractions where
  matrix_anticomm i j := by
    rw [matrix_planeGhosts]
    split_ifs
    · rw [neg_mul, mul_neg, ← neg_add, planeContractions.matrix_anticomm, neg_zero]
    · rw [zero_mul, mul_zero, add_zero]
  ghostMatrix_comm i j := by
    have h0 : ∀ (i j : Fin 2) c a, contractionSum j c (structConst (i.castLE (by norm_num)) · a) =
        mulSign (i.castLE (by norm_num)) c *
          contractionConst j (mulIndex (i.castLE (by norm_num)) c) a := by decide +kernel
    ext a c
    have hg (a c : Fin 24) : planeGhosts.ghostMatrix i a c =
        (structConst (i.castLE (by norm_num)) c a : ℝ) := by
      simp [TranslationGhosts.ghostMatrix, planeGhosts]
    have h : ∑ e, structConst (i.castLE (by norm_num)) e a * contractionConst (1 - j) c e =
        ∑ e, structConst (i.castLE (by norm_num)) c e * contractionConst (1 - j) e a := by
      rw [sum_mul_contractionConst, sum_structConst, h0]
    have h' := congrArg (Int.cast (R := ℝ)) h
    push_cast at h'
    simpa [Matrix.mul_apply, hg, planeContractions, mul_comm] using h'
  sum_der_counit i b := by
    have h0 : ∀ b, contractionConst 0 b 22 = 0 := by decide +kernel
    simp [planeGhosts, planeAlgebra, h0]

end BVTheory

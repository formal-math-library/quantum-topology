/-
The one-loop formula for the logarithm of the integral in the two normalisations.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.Wheels
import Canon.Lemmas.ShortProofs.LoopExpansion.Normalisations
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# The one-loop formula in the two normalisations

The part with one loop of `log Z` is `-1/2 log A (e ^ h)` in wheels, and adding the logarithm of
the wheels element adds the modified Bernoulli numbers to it and changes no other loop part.

## Main results

* `ShortProofs.LoopExpansion.loopPart_openLogIntegral_add_log_wheelsElement`: the other loop
  parts are those of `log Z`.
* `ShortProofs.LoopExpansion.component_loopPart_one_openLogIntegral`: the one-loop formula in
  both normalisations.
-/

noncomputable section

namespace ShortProofs.LoopExpansion

open Jacobi Kontsevich
open scoped Manifold

/-- The logarithm of the wheels element changes the part with one loop alone. -/
theorem loopPart_openLogIntegral_add_log_wheelsElement
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {n : ℕ}
    (hn : n ≠ 1) :
    loopPart ℂ n (openLogIntegral K + GradedCompletion.log (wheelsElement ℂ)) =
      loopPart ℂ n (openLogIntegral K) := by
  rw [map_add, loopPart_log_wheelsElement, if_neg hn, add_zero]

/-- **The one-loop formula in both normalisations**: with `c` the series `log A (e ^ h)` the wheel
with `d` spokes has the coefficient `-1/2 c_d` in `log Z`, and `b_d - 1/2 c_d` after the logarithm
of the wheels element is added, `b` being the modified Bernoulli numbers. -/
theorem component_loopPart_one_openLogIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {A : LaurentPolynomial ℤ}
    (hA : Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) (d : ℕ) :
    GradedCompletion.component _ d (loopPart ℂ 1 (openLogIntegral K)) =
        (-(1 / 2 : ℂ) *
          ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
            ℂ)) • wheel ℂ d ∧
      GradedCompletion.component _ d
          (loopPart ℂ 1 (openLogIntegral K + GradedCompletion.log (wheelsElement ℂ))) =
        (algebraMap ℚ ℂ (modifiedBernoulli d) - (1 / 2 : ℂ) *
          ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
            ℂ)) • wheel ℂ d := by
  obtain ⟨D, hD, hM⟩ := K.exists_isotopic_isMorse
  rw [openLogIntegral_congr hD]
  have h1 := (congrArg (GradedCompletion.component _ d) (loopPart_one_openLogIntegral hM)).trans
    (((loopPart_one_eq_wheels_alexander_proved D).2.2.2.2 A
      ((Alexander.isNormalizedAlexanderPolynomial_toSphere_congr hD).1 hA)).2.2.1 d)
  refine ⟨h1, ?_⟩
  rw [map_add, map_add, h1, loopPart_log_wheelsElement, if_pos rfl]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [GradedCompletion.component_zero_log, modifiedBernoulli_zero, map_zero, add_zero, zero_sub,
      neg_mul]
  · have h2 : GradedCompletion.component _ d (GradedCompletion.log (wheelsElement ℂ)) =
        algebraMap ℚ ℂ (modifiedBernoulli d) • wheel ℂ d := by
      have h3 := SkeinStructure.LoopExpansion.component_loopPart_log 1
        (component_zero_wheelsElement ℂ) hd
      rw [loopPart_log_wheelsElement, if_pos rfl,
        SkeinStructure.LoopExpansion.loopComponent_component_wheelsElement ℂ 1 hd, if_pos rfl] at h3
      exact h3
    rw [h2, ← add_smul]
    congr 1
    ring

end ShortProofs.LoopExpansion

end

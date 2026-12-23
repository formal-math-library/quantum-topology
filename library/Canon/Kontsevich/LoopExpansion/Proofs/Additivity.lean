/-
The one-loop part of the Kontsevich integral is additive in one normalisation only.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.UnknotCase
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.ShortProofs.LoopExpansion.Normalisations
import Canon.Lemmas.StatementNotions.BaseChangeInjective
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# Additivity and the normalisation of the Kontsevich integral

An invariant of knots that is additive under connected sum vanishes on the unknot.  The one-loop
part of the integral with the wheels element as its value on the unknot does not vanish there.

## Main results

* `Kontsevich.exists_isConnectedSum_loopPart_one_ne`: in this normalisation the one-loop part is
  not additive.
-/

noncomputable section

namespace Kontsevich

open Jacobi SkeinStructure.LoopExpansion
open scoped Manifold

/-- The integral of the unknot among open diagrams is the wheels element. -/
theorem openIntegral_unknot_eq_wheelsElement : openIntegral Knot.unknot = wheelsElement ℂ := by
  obtain ⟨K, hK, hM⟩ := Knot.unknot.exists_isotopic_isMorse
  refine (openIntegral_congr hK).trans (GradedCompletion.ext fun d => ?_)
  rw [component_openIntegral_of_unknot hM hK.symm, baseChange_component_wheelsElement]

/-- **Additivity needs the value `1` on the unknot.**  Let the Kontsevich integral be normalised so
that its value on the unknot is the wheels element.  Then the one-loop part of the logarithm of
`χ⁻¹ I^fr` is not additive: the unknot is the connected sum of two unknots, and this part does not
vanish on it. -/
theorem exists_isConnectedSum_loopPart_one_ne :
    ∃ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K ∧
        loopPart ℂ 1 (GradedCompletion.log (openIntegral K)) ≠
          loopPart ℂ 1 (GradedCompletion.log (openIntegral K₁)) +
            loopPart ℂ 1 (GradedCompletion.log (openIntegral K₂)) := by
  refine ⟨Knot.unknot, Knot.unknot, Knot.unknot, Knot.isConnectedSum_unknot_right _, fun h => ?_⟩
  rw [left_eq_add, openIntegral_unknot_eq_wheelsElement,
    ShortProofs.LoopExpansion.loopPart_log_wheelsElement, if_pos rfl] at h
  have h2 : wheelsElement ℂ = 1 := by
    rw [← GradedCompletion.exp_log (component_zero_wheelsElement ℂ), h, GradedCompletion.exp_zero]
  have h3 := baseChange_component_wheelsElement (L := ℂ) 2
  rw [h2, GradedCompletion.component_one, if_neg two_ne_zero, component_two_wheelsElement_eq,
    ← map_zero (baseChange (algebraMap ℚ ℂ) _)] at h3
  refine wheel_two_rat_ne_zero ((smul_eq_zero.1 ?_).resolve_left (by norm_num : (1 / 48 : ℚ) ≠ 0))
  exact StatementNotions.baseChange_injective _ _ h3

end Kontsevich

end

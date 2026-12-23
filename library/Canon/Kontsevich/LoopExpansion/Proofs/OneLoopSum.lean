/-
The part with one loop of the integral of a connected sum.
-/
import Canon.Kontsevich.LoopExpansion.Proofs.Wheels
import Canon.Lemmas.KnotsQuivers.PlethysticSeries
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral

/-!
# The part with one loop of a connected sum

The series of Alexander–Conway weights of the normalised integral is multiplicative under
connected sum, and the part with one loop of the logarithm of the integral among open diagrams is
read off the logarithm of this series, so it is additive.

## Main results

* `SkeinStructure.LoopExpansion.loopPart_one_normalized_add`: additivity of the part with one loop.
-/

open scoped Manifold
open Jacobi

noncomputable section

namespace SkeinStructure.LoopExpansion

open Kontsevich

variable {K K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The part with one loop is additive under connected sum**, for the logarithm by disjoint
union of the integral normalised to be `1` on the unknot. -/
theorem loopPart_one_normalized_add (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse) (hK : K.IsMorse)
    (h : Knot.IsConnectedSum K₁ K₂ K) :
    loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) =
      loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₁)) +
        loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₂)) := by
  have key : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsMorse → ∃ c : PowerSeries ℂ, PowerSeries.constantCoeff c = 0 ∧
        (PowerSeries.exp ℂ).subst c = Kontsevich.LoopExpansion.conwayWeights
          (finalFramedIntegral L 0 * Ring.inverse (finalFramedIntegral hump 0)) ∧
        ∀ d, GradedCompletion.component _ d
            (loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral L))) =
          (-(1 / 2 : ℂ) * PowerSeries.coeff d c) • wheel ℂ d := by
    intro L hL
    obtain ⟨h0, hG⟩ := isComulSquare_finalFramedIntegral_mul_inverse hL
    obtain ⟨-, -, -, c, hc0, hc, -, hw⟩ := Kontsevich.LoopExpansion.oneLoop_symmetrizationInverse
      h0 hG (Kontsevich.LoopExpansion.finalFramedIntegral_mul_inverse_apply_one_eq_zero L)
    rw [normalizedOpenIntegral_eq L hL]
    exact ⟨c, hc0, hc, hw⟩
  obtain ⟨c, hc0, hc, hw⟩ := key K hK
  obtain ⟨c₁, hc₁0, hc₁, hw₁⟩ := key K₁ h₁
  obtain ⟨c₂, hc₂0, hc₂, hw₂⟩ := key K₂ h₂
  have hsum : c = c₁ + c₂ := by
    refine Kontsevich.LoopExpansion.eq_of_exp_subst_eq hc0
      (by rw [map_add, hc₁0, hc₂0, add_zero]) ?_
    rw [hc, KnotsQuivers.exp_subst_add hc₁0 hc₂0, hc₁, hc₂,
      normalized_mul_of_isConnectedSum h₁ h₂ hK h, Kontsevich.LoopExpansion.conwayWeights_mul]
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, hw, hw₁, hw₂, hsum, map_add, mul_add, add_smul]

end SkeinStructure.LoopExpansion

end

/-
The trace difference along the longitude of a two-bridge knot.
-/
import Canon.Bridge.Proofs.TwoBridgeSkein.Pair
import Canon.Bridge.Proofs.TwoBridgeSkein.SkeinAlgebra
import Canon.Bridge.Proofs.TwoBridgeSkein.Module
import Canon.Lemmas.Knot.PeripheralCommute

/-!
# The trace difference along the longitude of a two-bridge knot

For a peripheral pair `μ, ℓ` of a knot of bridge number two, the function
`(tr ρ(μ ℓ) - tr ρ(μ ℓ⁻¹)) / (tr ρ(μ) ^ 2 - 4)` extends to a regular function on the characters
of the knot group.

## Main results

* `Knot.exists_forall_trace_sub_eq_of_bridgeNumber_eq_two`
-/

noncomputable section

open scoped Manifold MatrixGroups
open Metric CharacterVariety

namespace Knot

/-- For a peripheral pair of a knot isotopic to one of bridge number two, the difference of the
traces at `μ ℓ` and `μ ℓ⁻¹` is a regular multiple of `tr ρ(μ) ^ 2 - 4`. -/
theorem exists_forall_trace_sub_eq_of_bridgeNumber_eq_two
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    (hb : bridgeNumber K₀ = 2) {x : K.complement} {μ ℓ : FundamentalGroup K.complement x}
    (hp : IsPeripheralPair K μ ℓ) :
    ∃ z : GroupSkeinAlgebra ℂ (FundamentalGroup K.complement x),
      ∀ ρ : FundamentalGroup K.complement x →* SL(2, ℂ),
        ((ρ μ).1.trace ^ 2 - 4) * GroupSkeinAlgebra.traceHom (R := ℂ) ρ z =
          (ρ (μ * ℓ)).1.trace - (ρ (μ * ℓ⁻¹)).1.trace := by
  obtain ⟨l, a, b, hab, hd, hconj⟩ := exists_isTwoBridgePair_of_bridgeNumber_eq_two hK hb hp
  obtain ⟨c, hac, ha, h₁, h₂⟩ := GroupSkeinAlgebra.exists_commute_of_isConj (commute_of_isPeripheralPair hp) hconj
  obtain ⟨z, hz⟩ := GroupSkeinAlgebra.exists_sq_sub_four_mul_eq hab hd hac
  refine ⟨z, fun ρ => ?_⟩
  have := congrArg (GroupSkeinAlgebra.traceHom (R := ℂ) ρ) hz
  rw [ha, h₁, h₂] at this
  simpa [map_ofNat] using this

end Knot

end

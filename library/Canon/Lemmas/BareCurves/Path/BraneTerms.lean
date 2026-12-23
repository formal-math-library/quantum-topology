/-
The terms of the skein-valued count for a brane in the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Path.Carry
import Canon.Lemmas.BareCurves.Value.SkeinClass

/-!
# The terms of the skein-valued count for one brane

## Main result

* `BareCurves.IsLagrangianPath.exists_isTermFunction`: the terms are the values of a function of
  curves.  A closed surface off the four-chain contributes a factor.
-/

open AlgebraicTopology ConifoldTransition Manifold Set SkeinCount
open Homfly (Annulus.region)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}

/-- **The terms of the count** for a brane in the resolved conifold are given by a function of
curves, and a closed surface off the four-chain contributes a factor. -/
theorem IsLagrangianPath.exists_isTermFunction
    (h : IsLagrangianPath i (fun _ => e) (fun _ => σ) fun _ => J)
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    (hc : IsClosed (range i)) (B : Brane J i 𝔰) :
    ∃ T : BareMap (range i) → CountSkein Annulus.region, IsTermFunction B T ∧
      ∀ u v : BareMap (range i), IsClean E (u.sum v) → IsEdgeHolomorphic J (u.sum v).toFun →
        (𝓡∂ 2).boundary u.carrier = ∅ → (∀ p, u.toFun p ∉ range B.chain.toFun) →
        v ∈ BareMap.reduced (range i) →
          T (u.sum v) = (∏ᶠ K : ConnectedComponents u.carrier, closedSign (Quotient.out K)) •
            (HahnSeries.single (-eulerCharacteristic u.carrier) 1 : Scalars) • T v := by
  have := he.isEmbedding.t2Space
  have := he.isEmbedding.secondCountableTopology
  have hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i :=
    FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 (h.isLagrangianEmbedding 0).1
  obtain ⟨B', rfl, hB, -⟩ := exists_isDeformation h.isSmoothFamily h.isTamed h.isLagrangianEmbedding
    hc (t₀ := 0) B
  obtain ⟨room, hr, hrs, hro⟩ := exists_room he hr h.isSmoothFamily h.isAlmostComplexStructure
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := exists_isCurveValue hi hc h.isSmoothFamily
    h.isAlmostComplexStructure h.isTamed h.isLagrangianEmbedding hr hrs hro B' hB (b := 0)
    (fun _ _ _ _ _ _ _ _ => rfl) fun _ _ _ => HahnSeries.coeff_zero
  exact ⟨fun u => T (0, u), ⟨hT (fun _ => 0) contDiff_const, fun u => hT1 (0, u),
    fun hJ u hu hu' hu'' D hD => (hT2 0 u hu hu' hu'').1 (fun _ _ => rfl) D hD⟩,
      fun u v h1 h2 h3 h4 h5 => hT3 0 u v h1 h2 h3 h4 h5 fun _ _ => rfl⟩

end BareCurves

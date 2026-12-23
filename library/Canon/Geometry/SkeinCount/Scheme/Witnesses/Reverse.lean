/-
Schemes for branes with the opposite orientation.
-/
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Reverse
import Canon.Geometry.SkeinCount.Scheme

/-!
# Schemes for branes with the opposite orientation

## Main definition

* `AdditionalLemmas.reverseScheme`: the same maps for the branes with the opposite orientation.
-/

open Set SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  (S : PerturbationScheme B.toBraneFamily A)

/-- The scheme with the same maps for the branes with the opposite orientation. -/
abbrev reverseScheme : PerturbationScheme (reverse B).toBraneFamily A :=
  { S with }

variable {S}

/-- An oriented arc has one Euler characteristic, so it has a weight with the sign of that too. -/
theorem isWeightedArc_signed {w : S.IntegralWeights} {γ : ℝ → S.Param} {q : S.over γ}
    (h : S.IsWeightedArc w γ q) : S.IsWeightedArc (signed S.curve w) γ q := by
  obtain ⟨δ, W, hδ, h0, hp, hW⟩ := h
  have hχ (x : ℝ) : (S.curve (δ x).1.2).smoothedEuler = (S.curve (δ 0).1.2).smoothedEuler :=
    (S.hasCurveTopology.1.comp_continuous
      ((continuous_snd.comp continuous_subtype_val).comp hδ.continuous)).apply_eq_of_isPreconnected
        isPreconnected_univ (mem_univ _) (mem_univ _)
  refine ⟨δ, (S.curve (δ 0).1.2).smoothedEuler.negOnePow • W, hδ, h0, hp, fun I hI => ?_⟩
  obtain ⟨ε, hε, hw⟩ := hW I hI
  refine ⟨ε, hε, fun x hx => ?_⟩
  show (S.curve (δ x).1.2).smoothedEuler.negOnePow • w _ _ = _
  rw [hw x hx, hχ, mul_smul_comm]

/-- Locally constant weights are so with the signs of the Euler characteristics too. -/
theorem isLocallyConstant_signed {w : S.IntegralWeights} {T : Type} [TopologicalSpace T]
    {γ : T → S.Param} (h : IsLocallyConstant fun q : S.over γ => w (γ q.1.1) q.1.2) :
    IsLocallyConstant fun q : S.over γ => signed S.curve w (γ q.1.1) q.1.2 :=
  (S.hasCurveTopology.1.comp_continuous (continuous_snd.comp continuous_subtype_val)).comp₂ h
    fun n x => n.negOnePow • x

end AdditionalLemmas

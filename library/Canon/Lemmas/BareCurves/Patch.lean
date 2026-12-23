/-
Lemmas only: holomorphic patches of curves.
-/
import Canon.Lemmas.BareCurves.Surfaces

/-!
# Holomorphic patches

A curve is often known as a set only, or as a surface whose complex structure is not that of its
domain.  Then its complex structure is that of its holomorphic patches.

## Main definitions

* `BareCurves.halfBall`: the closed upper half plane near a point.
* `BareCurves.IsPatch`: a part of a space that is parametrised holomorphically.
* `BareCurves.IsCurveOn`: surfaces that are holomorphic in patches.

This file contains definitions for lemmas only.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The closed upper half plane near `a`. -/
def halfBall (a : ℂ) (ε : ℝ) : Set ℂ :=
  {ζ | 0 ≤ ζ.im ∧ ‖ζ - a‖ < ε}

/-- The map `κ` of the half plane near `a` is an open part of the space `Z`, on which `f` is
holomorphic, with boundary points in `B`. -/
structure IsPatch (J : EndoField E X) {Z : Type} [TopologicalSpace Z] (f : Z → X) (B : Set Z)
    (a : ℂ) (ε : ℝ) (κ : ℂ → Z) : Prop where
  pos : 0 < ε
  im_nonneg : 0 ≤ a.im
  isOpenEmbedding : IsOpenEmbedding fun ζ : halfBall a ε => κ ζ
  mem_iff : ∀ ζ ∈ halfBall a ε, κ ζ ∈ B ↔ ζ.im = 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun ζ => f (κ ζ)) (halfBall a ε)
  injective : ∀ ζ ∈ halfBall a ε, 0 < ζ.im →
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (κ ζ)) ζ)
  mfderiv_eq : ∀ ζ ∈ halfBall a ε, 0 < ζ.im →
    (show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (κ ζ)) ζ Complex.I) =
      structureAt J (f (κ ζ)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (κ ζ)) ζ (1 : ℂ))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- On the open set `O` the map `w` is a surface with complex planes whose boundary lies in `L`, and
its boundary points have smooth holomorphic patches. -/
structure IsCurveOn (J : EndoField E X) (L : Set X) (w : S → X) (O : Set S) : Prop where
  contMDiffOn : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, E) ∞ w O
  hasComplexPlaneAt : ∀ x ∈ O, HasComplexPlaneAt J w x
  mem : ∀ x ∈ O, x ∈ (𝓡∂ 2).boundary S → w x ∈ L
  exists_isPatch : ∀ x ∈ O, x ∈ (𝓡∂ 2).boundary S → ∃ δ κ,
    IsPatch J w ((𝓡∂ 2).boundary S) 0 δ κ ∧ κ 0 = x ∧ MapsTo κ (halfBall 0 δ) O ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ (halfBall 0 δ) ∧
      Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) κ (halfBall 0 δ) 0)

end BareCurves

/-
Lemmas only: the flat part of the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.Brane.Ring
import Canon.Lemmas.BareCurves.IncludeSurface
import Canon.Lemmas.BareCurves.Phase
import Canon.Lemmas.BareCurves.Value.OpenPart
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict

/-!
# The flat part of the cotangent bundle

The cotangent bundle of three-space has an open part that is also an open part of the resolved
conifold.  It contains the shifted conormal of a knot, but not the zero section.

## Main result

* `BareCurves.isOpenPart_flatPart`: it is an open part.
-/

open Function Homfly Manifold Set SkeinCount Topology
open KnotContact
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h₀ κ : ℝ}

/-- **The flat part** of the cotangent bundle, as an open part. -/
theorem isOpenPart_flatPart (hh : 0 < h₀)
    (hF : SkeinCount.thickening Annulus.region ≤ SkeinCount.thickening phaseRegion)
    {i : SkeinCount.thickening Annulus.region → flatPart R h₀}
    (hi : ∀ m, (i m : Phase) = conormalPoint K b g N N' 0 0 0 (torusCoord 0 m))
    {σ : SymplecticForm 𝓘(ℝ, Phase) (flatPart R h₀)}
    (hσ : ∀ q (v w : Phase), σ.toFun q ![v, w] = phaseForm ![v, w]) {J : EndoField Phase Phase}
    (hJ : ∀ q, h₀ ≤ ‖q.2‖ → J q = slopeStructure (κ * ‖q.2‖))
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop}
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation Annulus.region)) → Prop}
    (hcl : ∀ c, closes ((OrientedFrameBundle.pushMap (preserves_includeSurface hF).2
      ((preserves_includeSurface hF).1.of_le (by simp)) rfl).comp c) ↔ closes' c) :
    IsOpenPart closes' σ (slopeField κ) i closes phase J (phaseBrane K b g N N') Subtype.val
      (includeSurface hF) where
  isLocalDiffeomorph := isLocalDiffeomorph_subtype_val _
  injective := Subtype.val_injective
  contMDiff := (preserves_includeSurface hF).1
  isEmbedding := .of_comp (preserves_includeSurface hF).1.continuous continuous_subtype_val
    .subtypeVal
  preserves := (preserves_includeSurface hF).2
  closes_iff c := (hcl c).symm
  form_eq x v w := by
    rw [mfderiv_opens_subtype_val]
    exact hσ x v w
  structure_eq x v := by
    rw [mfderiv_opens_subtype_val, hJ x.1 x.2.2.le]
    rfl
  comm m := by
    have h1 : phasePart (includeSurface hF m).1 ≠ 0 := fun h1 => by
      have h2 : ‖shadow (m : EuclideanSpace ℝ (Fin 3))‖ < 3 / 4 := by
        by_contra h2
        exact one_ne_zero ((if_neg h2).symm.trans h1)
      linarith [(Annulus.mem_thickening_region.1 m.2).1]
    exact (hi m).trans (if_neg h1).symm
  exists_eq x m hm := by
    have h1 : phasePart m.1 ≠ 0 := fun h1 => by
      have h2 := (congrArg Prod.snd hm).trans (congrArg Prod.snd (if_pos h1 :
        phaseBrane K b g N N' m = _))
      have h3 := x.2.2
      rw [h2, norm_zero] at h3
      exact hh.not_gt h3
    have h2 : m.1 ∈ SkeinCount.thickening Annulus.region := Annulus.mem_thickening_region.2
      ((mem_thickening_phaseRegion.1 m.2).resolve_left fun h2 =>
        h1 (if_pos (h2.trans (by norm_num))))
    exact ⟨⟨m.1, h2⟩, Subtype.ext ((hi _).trans ((if_neg h1).symm.trans hm.symm)), rfl⟩

end BareCurves

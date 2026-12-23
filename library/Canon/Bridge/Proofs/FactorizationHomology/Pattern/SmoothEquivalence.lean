/-
Tame planes and discs in the surface of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundTame
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothTopological
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart

/-!
# Tame planes and discs in the surface of a gluing pattern

The surface of a gluing pattern is the surface glued of pieces, with the orientations, so taking
discs from tame planes is an equivalence of fundamental groupoids.

## Main results

* `FactorizationHomology.Bridge.isPositiveAt_pattern_iff`.
* `FactorizationHomology.Bridge.isEquivalence_smoothPatternMap`.
-/

open Set CategoryTheory Topology Filter

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op DiscSystem

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- An embedded plane is positive in the glued pieces. -/
theorem isPositiveAt_symm_embeddedPlane
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) (v : ℂ) :
    (ofPattern P).orientation.IsPositiveAt
      ((surfaceHomeomorph.{u} P).symm ∘ embeddedPlane f) v := by
  refine (isDevelopingMap_planeDevelop P).isPositiveAt
    ((surfaceHomeomorph.{u} P).symm.continuous.comp
      (isOpenEmbedding_embeddedPlane f).continuous).continuousAt ?_
  rw [show planeDevelop P ∘ (surfaceHomeomorph.{u} P).symm ∘ embeddedPlane f = drawing P f from
    funext fun w => (drawing_apply P f w).symm]
  exact (Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
    (A := (LinearMap.equivOfDetNeZero _
      (det_fderiv_drawing_pos P f v).ne').toContinuousLinearEquiv)
    (((contDiff_drawing P f).differentiable (by simp) v).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun w => rfl))
    (Eventually.of_forall fun w => (contDiff_drawing P f).continuous.continuousAt)).2
      (det_fderiv_drawing_pos P f v)

/-- Positivity in the surface is positivity in the glued pieces. -/
theorem isPositiveAt_pattern_iff (k : ℂ → GluingPattern.markedInterval.surface.{u} P) (p : ℂ) :
    (surfaceOrientation (GluingPattern.markedInterval.surface.{u} P)).IsPositiveAt k p ↔
      (ofPattern P).orientation.IsPositiveAt ((surfaceHomeomorph.{u} P).symm ∘ k) p := by
  set σ := surfaceHomeomorph.{u} P
  constructor
  · intro h
    obtain ⟨f, hf⟩ :=
      exists_mem_embeddedPlaneChart_source (GluingPattern.markedInterval.surface.{u} P) (k p)
    refine ((isPositiveAt_symm_embeddedPlane P f _).comp (h.2.2 _ (mem_range_self f) hf)
      (((embeddedPlaneChart f).continuousAt hf).comp h.2.1) univ_mem
      (σ.symm.continuous.comp (isOpenEmbedding_embeddedPlane f).continuous).continuousOn
      (σ.symm.injective.comp (isOpenEmbedding_embeddedPlane f).injective).injOn).congr ?_
    filter_upwards [h.2.1.eventually_mem ((embeddedPlaneChart f).open_source.mem_nhds hf)]
      with w hw
    exact congrArg σ.symm ((embeddedPlaneChart f).left_inv hw)
  · intro h
    have hc : ContinuousAt k p := σ.symm.isInducing.continuousAt_iff.2 h.2.1
    refine ⟨manifoldInterior_eq_univ (GluingPattern.markedInterval.surface.{u} P) ▸ mem_univ _,
      hc, ?_⟩
    rintro _ ⟨f, rfl⟩ hf
    have he : ∀ z, (σ.toOpenPartialHomeomorph.trans (embeddedPlaneChart f)).symm z =
        σ.symm (embeddedPlane f z) := fun z => rfl
    have hp : σ.symm (k p) ∈ (σ.toOpenPartialHomeomorph.trans (embeddedPlaneChart f)).source :=
      ⟨trivial, by
        show σ (σ.symm (k p)) ∈ (embeddedPlaneChart f).source
        erw [σ.apply_symm_apply]
        exact hf⟩
    refine ((ofPattern P).orientation.isPlaneOrientationPreservingAt_chart_comp
      (e := σ.toOpenPartialHomeomorph.trans (embeddedPlaneChart f)) ?_ h hp).congr
        (Eventually.of_forall fun z => congrArg (embeddedPlaneChart f) (σ.apply_symm_apply (k z)))
    exact funext he ▸ isPositiveAt_symm_embeddedPlane P f _

/-- Discs in the surface carried to the glued pieces. -/
theorem smoothMap_comp_discsSystemMap :
    (smoothMap (GluingPattern.markedInterval.surface.{u} P)).comp
        (discsSystemMap (surfaceHomeomorph.{u} P).symm (isPositiveAt_pattern_iff P)) =
      smoothPatternMap.{u} P :=
  discSystemMap_ext fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- Taking discs from tame planes is an equivalence on paths. -/
instance isEquivalence_smoothPatternMap (r : ℕ) :
    (FundamentalGroupoid.map ((smoothPatternMap.{u} P).toMap r)).IsEquivalence := by
  rw [← smoothMap_comp_discsSystemMap.{u} P]
  have hd := isEquivalence_discsSystemMap (surfaceHomeomorph.{u} P).symm
    (isPositiveAt_pattern_iff P) r
  have hs := isEquivalence_smoothMap (GluingPattern.markedInterval.surface.{u} P) r
  change (FundamentalGroupoid.map (((discsSystemMap (surfaceHomeomorph.{u} P).symm
    (isPositiveAt_pattern_iff P)).toMap r).comp
      ((smoothMap (GluingPattern.markedInterval.surface.{u} P)).toMap r))).IsEquivalence
  erw [FundamentalGroupoid.map_comp]
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hs hd

end FactorizationHomology.Bridge

end

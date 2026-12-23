/-
Paths of morphisms of surfaces of planes whose composites with one map are tame are tame.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PatternModel

/-!
# Tame factors

A continuous path of morphisms between surfaces of planes is tame when its composite with one map
to the surface of a gluing pattern, or to a surface of planes, is: the derivative of the map is
invertible, so the derivatives of the morphisms are those of the composites after its inverse.

## Main results

* `FactorizationHomology.Bridge.isTameUnionPath_of_postcomp_pattern`.
-/

open Set CategoryTheory Topology
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

/-- Derivatives of factors in front of a map with invertible derivative are continuous when those
of the composites are. -/
theorem continuous_fderiv_of_comp {T : Type*} [TopologicalSpace T] {F : ℂ → ℂ}
    (hF : ContDiff ℝ ∞ F) (hdet : ∀ z, 0 < LinearMap.det (fderiv ℝ F z : ℂ →ₗ[ℝ] ℂ))
    {H : T → ℂ → ℂ} (hH : ∀ t, Differentiable ℝ (H t))
    (hc : Continuous fun q : T × ℂ => H q.1 q.2)
    (h : Continuous fun q : T × ℂ => fderiv ℝ (F ∘ H q.1) q.2) :
    Continuous fun q : T × ℂ => fderiv ℝ (H q.1) q.2 := by
  let e : ℂ → (ℂ ≃L[ℝ] ℂ) := fun z =>
    (LinearMap.equivOfDetNeZero _ (hdet z).ne').toContinuousLinearEquiv
  have he : ∀ z, ((e z : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := fun z =>
    ContinuousLinearMap.ext fun v => rfl
  have hinv : Continuous fun z => ContinuousLinearMap.inverse (fderiv ℝ F z) :=
    continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (he z ▸ (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (e z)).continuousAt :)
      (hF.continuous_fderiv (by simp)).continuousAt
  have key : ∀ q : T × ℂ, fderiv ℝ (H q.1) q.2 =
      (ContinuousLinearMap.inverse (fderiv ℝ F (H q.1 q.2))).comp
        (fderiv ℝ (F ∘ H q.1) q.2) := fun q => by
    rw [fderiv_comp q.2 (hF.differentiable (by simp) _) (hH q.1 q.2), ← he,
      ContinuousLinearMap.inverse_equiv]
    ext v
    simp
  simp only [key]
  exact (hinv.comp hc).clm_comp h

variable {s r m : ℕ}

/-- A continuous path of morphisms is a family of embeddings with fixed indices and continuous
maps. -/
theorem exists_family_of_path {a b : planesUnion.{u} s ⟶ planesUnion.{u} r} (α : Path a b) :
    ∃ H : I → PlanesEmbedding s r, (∀ t, α t = unionHom (H t)) ∧
      (∀ t t' i, (H t).index i = (H t').index i) ∧
      ∀ i, Continuous fun q : I × ℂ => complexMap (H q.1) i q.2 := by
  choose H hH using fun t => exists_eq_unionHom (α t)
  have hval : ∀ t i (z : ℂ), Surface.Hom.toContinuousMap ((unionPlanes (α t)).1 i)
      (ModelDisk.ofPlane (planeCoords z)) = Surface.Hom.toContinuousMap
        (unionIncl.{u} r ((H t).index i))
          (ModelDisk.ofPlane (planeCoords (complexMap (H t) i z))) := fun t i z => by
    rw [← hH t, unionHom, unionPlanes_glue, PlanesInto.precomp_apply]
    exact congrArg (fun w => Surface.Hom.toContinuousMap (unionIncl.{u} r ((H t).index i))
      (ModelDisk.ofPlane w)) (planeCoords.apply_symm_apply _).symm
  have hc : ∀ i, Continuous fun q : I × ℂ => Surface.Hom.toContinuousMap
      ((unionPlanes (α q.1)).1 i) (ModelDisk.ofPlane.{u} (planeCoords q.2)) := fun i => by
    have : LocallyCompactSpace (ModelDisk.{u} (Orthant (∅ : Finset (Fin 2)))) :=
      ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
        planeHomeomorph.symm).isOpenEmbedding.locallyCompactSpace
    exact continuous_eval.comp ((continuous_subtype_val.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp ((unionPlanesHomeomorph.continuous.comp α.continuous).comp
        continuous_fst)))).prodMk
      (ModelDisk.continuous_ofPlane.comp (planeCoords.continuous.comp continuous_snd)))
  have hloc : ∀ i, IsLocallyConstant fun t => (H t).index i := fun i =>
    (IsLocallyConstant.iff_isOpen_fiber).2 fun j => by
      have e : (fun t => (H t).index i) ⁻¹' {j} = (fun t => Surface.Hom.toContinuousMap
          ((unionPlanes (α t)).1 i) (ModelDisk.ofPlane.{u} (planeCoords 0))) ⁻¹'
            range (Surface.Hom.toContinuousMap (unionIncl.{u} r j)) := by
        ext t
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h => h ▸ (hval t i 0).symm ▸ mem_range_self _, fun ⟨x, hx⟩ =>
          ((isCover_unionIncl r).eq_of_eq (hx.trans (hval t i 0))).symm⟩
      rw [e]
      exact (Surface.Hom.isOpenEmbedding _).isOpen_range.preimage
        ((hc i).comp (f := fun t : I => (t, (0 : ℂ))) (by fun_prop))
  refine ⟨H, fun t => (hH t).symm, fun t t' i =>
    (hloc i).apply_eq_of_preconnectedSpace t t', fun i => ?_⟩
  have hemb : IsEmbedding fun z : ℂ => Surface.Hom.toContinuousMap
      (unionIncl.{u} r ((H 0).index i)) (ModelDisk.ofPlane (planeCoords z)) :=
    (Surface.Hom.isOpenEmbedding _).isEmbedding.comp
      (planeCoords.toHomeomorph.trans
        ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans planeHomeomorph.symm).symm).isEmbedding
  exact hemb.isInducing.continuous_iff.2 ((hc i).congr fun q => by
    rw [hval, (hloc i).apply_eq_of_preconnectedSpace q.1 0]
    rfl)

/-- A path whose composite with a map to the surface of a pattern is tame is tame. -/
theorem isTameUnionPath_of_postcomp_pattern {n : ℕ} (P : Surface.GluingPattern n)
    {a b : planesUnion.{u} s ⟶ planesUnion.{u} r} (α : Path a b)
    (f : planesUnion.{u} r ⟶ GluingPattern.markedInterval.surface.{u} P)
    {c d : planesUnion.{u} s ⟶ GluingPattern.markedInterval.surface.{u} P} (w : a ≫ f = c)
    (w' : b ≫ f = d)
    (h : IsTamePatternPath P (pathPostcomp (Surface.continuous_comp.{u} false) α f w w')) :
    IsTameUnionPath α := by
  obtain ⟨H, hα, hi, hc⟩ := exists_family_of_path α
  refine ⟨H, ⟨hi, hc, fun i => continuous_fderiv_of_comp
    (contDiff_drawing P ((unionPlanes f).1 ((H 0).index i)))
    (det_fderiv_drawing_pos P _)
    (fun t => (isPlaneEmbedding_complexMap (H t) i).differentiable) (hc i) ?_⟩, hα⟩
  refine (h.continuous_fderiv i).congr fun q => ?_
  rw [pathPostcomp_apply, hα q.1, unionPlanes_unionHom_comp, drawing_precomp, hi q.1 0 i]

end FactorizationHomology.Bridge

end

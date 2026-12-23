/-
Embeddings of planes in the surface of a gluing pattern as families of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ComplexMaps
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Orientation
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Other.Proofs.FactorizationHomology.PushOffDisc

/-!
# Planes embedded in the surface of a gluing pattern

Smooth embeddings of planes with disjoint images in the surface of a gluing pattern, read on the
glued pieces and precomposed with the radial identification of the open unit disc with the plane,
are positively embedded families of discs.

## Main definitions

* `FactorizationHomology.Bridge.PlanesInto`: embeddings of planes with disjoint images.
* `FactorizationHomology.Bridge.planesDiscs`: the families of discs, a continuous map.

## Main results

* `FactorizationHomology.Bridge.contDiff_reading`,
  `FactorizationHomology.Bridge.det_fderiv_reading_pos`: an embedding drawn in the plane is
  smooth with positive Jacobian.
-/

open Set CategoryTheory Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

/-- Embeddings of `r` planes in a surface with disjoint images. -/
abbrev PlanesInto (M : FactorizationHomology.Surface.{u} false) (r : ℕ) : Type u :=
  {g : Fin r → (FactorizationHomology.Surface.plane.{u} false ⟶ M) //
    Pairwise (Function.onFun Disjoint fun i => range (Surface.Hom.toContinuousMap (g i)))}

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- An embedding of the plane in the surface of a pattern, drawn in the plane. -/
def reading (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (GluingPattern.proj.{u} P (Surface.Hom.toContinuousMap f (ModelDisk.ofPlane p))).val

/-- An embedding drawn in the plane is smooth. -/
theorem contDiff_reading
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) :
    ContDiff ℝ ∞ (reading P f) :=
  contMDiff_iff_contDiff.1
    ((ModelWithCorners.contMDiff (orthantCorners (∅ : Finset (Fin 2)))).comp
    ((Manifold.contMDiff_of_atlas_eq (GluingPattern.atlas_eq_proj.{u} P) ∞).comp
      ((Surface.Hom.isEmbedding f).2.contMDiff.comp (ModelDisk.contMDiff_ofPlane ∞))))

/-- An embedding drawn in the plane has positive Jacobian determinant. -/
theorem det_fderiv_reading_pos
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (reading P f) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  let F : ModelDisk.{u} (Orthant ∅) → GluingPattern.Carrier.{u} P :=
    ⇑(Surface.Hom.toContinuousMap f)
  have hF : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) F (ModelDisk.ofPlane p) :=
    ((Surface.Hom.isEmbedding f).2.contMDiff _).mdifferentiableAt (by simp)
  have h := mfderiv_of_proj_eq_planeMap (GluingPattern.atlas_eq_proj.{u} P)
    (Surface.Hom.toContinuousMap f).continuous ((contDiff_reading P f).of_le (by simp))
    (fun x => congrArg (fun y => (GluingPattern.proj.{u} P (Surface.Hom.toContinuousMap f y)).val)
      (ModelDisk.ofPlane_toPlane x).symm) (ModelDisk.ofPlane p)
  rw [ModelDisk.toPlane_ofPlane] at h
  have hpres : (ModelDisk.orientation.{u} (orthantCorners ∅)
      ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (GluingPattern.atlas_eq_proj.{u} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)) F :=
    (Subtype.property (p := fun e => Surface.IsEmbedding _ _ e ∧ _) f).2
  rw [Manifold.Orientation.preserves_iff] at hpres
  obtain ⟨A, hA, ho⟩ := hpres (ModelDisk.ofPlane p)
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have e : (fderiv ℝ (reading P f) p :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = A' := by
    rw [← h]
    exact LinearMap.ext fun v => (hA v).symm
  rw [e]
  exact (_root_.Orientation.map_eq_iff_det_pos _ A' (by simp)).1 ho

/-- The radial identification of the open unit disc with the plane. -/
def spreadDisc : Canon.PlaneDisc ≃ₜ ℂ :=
  (Homeomorph.unitBall (E := ℂ)).symm

theorem squeeze_spreadDisc (z : Canon.PlaneDisc) : squeeze 1 (spreadDisc z) = z := by
  rw [squeeze_one_eq]
  exact congrArg Subtype.val ((Homeomorph.unitBall (E := ℂ)).apply_symm_apply z)

/-- The discs of embedded planes on the glued pieces. -/
def discsMap {r : ℕ} (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    C(Fin r × Canon.PlaneDisc, (ofPattern P).Surface) where
  toFun q := (surfaceHomeomorph.{u} P).symm (Surface.Hom.toContinuousMap (g.1 q.1)
    (ModelDisk.ofPlane (planePoint (spreadDisc q.2))))
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    (surfaceHomeomorph.{u} P).symm.continuous.comp
      ((Surface.Hom.toContinuousMap (g.1 i)).continuous.comp
        (ModelDisk.continuous_ofPlane.comp (planePoint.continuous.comp spreadDisc.continuous)))

/-- In the developing map a disc of embedded planes is the drawn embedding. -/
theorem planeDevelop_discsMap {r : ℕ}
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) (i : Fin r)
    (z : Canon.PlaneDisc) :
    planePoint (planeDevelop P (discsMap P g (i, z))) =
      reading P (g.1 i) (planePoint (spreadDisc z)) :=
  (planePoint_planeDevelop P _).trans
    (congrArg (fun m => (GluingPattern.proj.{u} P m).val)
      ((surfaceHomeomorph.{u} P).apply_symm_apply _))

/-- The discs of embedded planes are positively embedded. -/
theorem isPositiveEmbedding_discsMap {r : ℕ}
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    Canon.IsPositiveEmbedding (ofPattern P).orientation (discsMap P g) := by
  have hop : ∀ i, IsOpenEmbedding fun z : Canon.PlaneDisc => discsMap P g (i, z) := fun i =>
    (surfaceHomeomorph.{u} P).symm.isOpenEmbedding.comp
      ((Surface.Hom.isOpenEmbedding (g.1 i)).comp
        ((planePoint.toHomeomorph.trans
          (((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans planeHomeomorph.symm).symm)
          ).isOpenEmbedding.comp spreadDisc.isOpenEmbedding))
  refine Canon.isPositiveEmbedding_of_slices hop ?_ fun i z hz => ?_
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    replace h := (surfaceHomeomorph.{u} P).symm.injective h
    rcases eq_or_ne i j with rfl | hij
    · exact Prod.ext rfl (spreadDisc.injective (planePoint.injective
        (congrArg ModelDisk.toPlane (Surface.Hom.injective (g.1 i) h))))
    · exact absurd h ((g.2 hij).ne_of_mem (mem_range_self _) (mem_range_self _))
  · have hc : ContinuousOn (Canon.discToPlane fun w => discsMap P g (i, w)) (Metric.ball 0 1) :=
      continuousOn_iff_continuous_domRestrict.2
        ((hop i).continuous.congr fun w =>
          (Canon.discToPlane_coe (fun v => discsMap P g (i, v)) w).symm)
    refine (isDevelopingMap_planeDevelop P).isPositiveAt
      (hc.continuousAt (Metric.isOpen_ball.mem_nhds hz)) ?_
    -- near `z` the drawing is the drawn embedding of the inverse of the squeeze
    set s := OpenPartialHomeomorph.univUnitBall (E := ℂ) with hs
    let F : ℂ → ℂ := planePoint.symm ∘ reading P (g.1 i) ∘ planePoint
    have hF : ContDiff ℝ ∞ F :=
      planePoint.symm.contDiff.comp ((contDiff_reading P _).comp planePoint.contDiff)
    have hdet : ∀ v, 0 < LinearMap.det (fderiv ℝ F v : ℂ →ₗ[ℝ] ℂ) := fun v => by
      have h := det_fderiv_conj (g := F) (planeCoords v) (hF.differentiable (by simp))
      have e : planeCoords ∘ F ∘ planeCoords.symm = reading P (g.1 i) :=
        funext fun p => (planeCoords.apply_symm_apply _).trans
          (congrArg (reading P (g.1 i)) (planeCoords.apply_symm_apply p))
      rw [e, planeCoords.symm_apply_apply] at h
      exact h ▸ det_fderiv_reading_pos P _ _
    have hsd : Differentiable ℝ s :=
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by simp)
    have hzd : DifferentiableAt ℝ s.symm z :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn
        one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hsq : 0 < LinearMap.det (fderiv ℝ s (s.symm z) : ℂ →ₗ[ℝ] ℂ) := by
      have := isPlaneEmbedding_squeeze_one.det_pos (s.symm z)
      rwa [squeeze_one_eq] at this
    have hinv : 0 < LinearMap.det (fderiv ℝ s.symm z : ℂ →ₗ[ℝ] ℂ) := by
      have h1 : fderiv ℝ (s ∘ s.symm) z = ContinuousLinearMap.id ℝ ℂ := by
        rw [Filter.EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv using s.right_inv hv
      rw [fderiv_comp z (hsd _) hzd] at h1
      have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h1
      simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        show ((ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from rfl,
        LinearMap.det_id] at h2
      exact pos_of_mul_pos_right (h2 ▸ zero_lt_one) hsq.le
    have hG : DifferentiableAt ℝ (F ∘ s.symm) z :=
      ((hF.differentiable (by simp)) _).comp z hzd
    have hGdet : 0 < LinearMap.det (fderiv ℝ (F ∘ s.symm) z : ℂ →ₗ[ℝ] ℂ) := by
      rw [fderiv_comp z ((hF.differentiable (by simp)) _) hzd,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hdet _) hinv
    refine ((Canon.StringNet.PlanarWords.isPlaneOrientationPreservingAt_iff_det_pos
      (A := (LinearMap.equivOfDetNeZero _ hGdet.ne').toContinuousLinearEquiv)
      (hG.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)) ?_).2 hGdet).congr ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
      exact hF.continuous.continuousAt.comp (s.symm.continuousAt hv)
    · filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
      change F (s.symm v) = planeDevelop P (Canon.discToPlane (fun w => discsMap P g (i, w)) v)
      rw [show Canon.discToPlane (fun w => discsMap P g (i, w)) v =
        discsMap P g (i, ⟨v, hv⟩) from Canon.discToPlane_coe _ ⟨v, hv⟩]
      exact planePoint.injective ((planePoint.apply_symm_apply _).trans
        (planeDevelop_discsMap P g i ⟨v, hv⟩).symm)

/-- Embedded planes as embedded discs, continuously. -/
def planesDiscs (r : ℕ) : C(PlanesInto (GluingPattern.markedInterval.surface.{u} P) r,
    Canon.DiscEmbeddings (ofPattern P).orientation r) where
  toFun g := ⟨discsMap P g, isPositiveEmbedding_discsMap P g⟩
  continuous_toFun := by
    have : LocallyCompactSpace Canon.PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    have : LocallyCompactSpace (ModelDisk.{u} (Orthant (∅ : Finset (Fin 2)))) :=
      ((ModelDisk.homeomorph.{u} (H := Orthant ∅)).trans
        planeHomeomorph.symm).isOpenEmbedding.locallyCompactSpace
    refine (ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _
    let F : Fin r × (PlanesInto (GluingPattern.markedInterval.surface.{u} P) r × Canon.PlaneDisc)
        → (ofPattern P).Surface :=
      fun q => discsMap P q.2.1 (q.1, q.2.2)
    have hF : Continuous F := continuous_prod_of_discrete_left.2 fun i =>
      (surfaceHomeomorph.{u} P).symm.continuous.comp (continuous_eval.comp
        ((continuous_subtype_val.comp ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_fst))).prodMk
          (ModelDisk.continuous_ofPlane.comp (planePoint.continuous.comp
            (spreadDisc.continuous.comp continuous_snd)))))
    exact hF.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem planesDiscs_apply {r : ℕ}
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) (i : Fin r)
    (z : Canon.PlaneDisc) :
    surfaceHomeomorph.{u} P ((planesDiscs P r g).1 (i, z)) =
      Surface.Hom.toContinuousMap (g.1 i) (ModelDisk.ofPlane (planePoint (spreadDisc z))) :=
  (surfaceHomeomorph.{u} P).apply_symm_apply _

end FactorizationHomology.Bridge

end

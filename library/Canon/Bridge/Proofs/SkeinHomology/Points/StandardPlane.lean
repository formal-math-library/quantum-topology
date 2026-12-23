/-
The plane of the atlas as an embedded plane of its own oriented surface.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.PlaneFrames
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# The standard plane

The plane `ℝ × ℝ` is an embedded plane of its oriented surface, through the coordinate
`planeCoord`. Read as a map of the plane of the atlas it is the identity, so its configurations of
smaller discs are the maps `configMap`.

## Main definitions

* `RibbonGraphB.standardPlane`: the embedded plane.

## Main statements

* `RibbonGraphB.planeMap_standardPlane`: it is the identity of `ℝ × ℝ`.
-/

open CategoryTheory Set Filter Topology
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe u

/-- The lift of a point of the plane to the oriented surface of the plane. -/
def liftPoint (p : ℝ × ℝ) : orientedSurface.{u} (ℝ × ℝ) :=
  ULift.up.{u} p

theorem surfacePoint_liftPoint (p : ℝ × ℝ) : surfacePoint (liftPoint.{u} p) = p :=
  rfl

theorem contMDiff_liftPoint :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (orientedSurface.{u} (ℝ × ℝ)).corners ∞ liftPoint.{u} := by
  intro p
  refine contMDiffAt_iff.2 ⟨(continuous_uliftUp (X := ℝ × ℝ)).continuousAt, ?_⟩
  exact planeEquiv.contDiff.contDiffWithinAt

/-- A point of the model plane in the coordinate of the atlas. -/
def planeRect (y : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  planeCoord.symm (planePoint.symm y)

theorem contDiff_planeRect : ContDiff ℝ ∞ planeRect :=
  contDiff_planeCoord_symm.comp planePoint.symm.contDiff

theorem hasFDerivAt_planeRect (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planeRect ((planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).comp
      (planePoint.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) y := by
  have h : planeRect = fun y => planeCoordVec.symm (planePoint.symm y - planeCoord 0) := by
    funext y
    refine (planeCoord.symm_apply_eq).2 ?_
    rw [planeCoord_eq_add, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  rw [h]
  exact (planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt.comp y
    (planePoint.symm.toContinuousLinearEquiv.hasFDerivAt.sub_const _)

/-- The model plane and the oriented surface of the plane, identified. -/
def standardPlaneDiffeomorph :
    Diffeomorph (orthantCorners ∅) (orientedSurface.{u} (ℝ × ℝ)).corners
      (ModelDisk.{u} (Orthant ∅)) (orientedSurface.{u} (ℝ × ℝ)) ∞ where
  toFun x := liftPoint (planeRect (ModelDisk.toPlane x))
  invFun y := ModelDisk.ofPlane (planePoint (planeCoord (surfacePoint y)))
  left_inv x := by
    simp only [surfacePoint_liftPoint, planeRect, Homeomorph.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, ModelDisk.ofPlane_toPlane]
  right_inv y := by
    simp only [ModelDisk.toPlane_ofPlane, planeRect, LinearIsometryEquiv.symm_apply_apply,
      Homeomorph.symm_apply_apply]
    rfl
  contMDiff_toFun :=
    contMDiff_liftPoint.comp (contDiff_planeRect.contMDiff.comp (ModelDisk.contMDiff_toPlane ∞))
  contMDiff_invFun :=
    (ModelDisk.contMDiff_ofPlane ∞).comp
      (contDiff_planePoint_planeCoord.contMDiff.comp contMDiff_surfacePoint)

theorem preserves_standardPlane :
    (Surface.plane.{u} false).orientation.Preserves (orientedSurface.{u} (ℝ × ℝ)).orientation
      standardPlaneDiffeomorph.{u} := by
  intro (x : ModelDisk.{u} (Orthant ∅))
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (D := (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).comp
        (planePoint.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) ?_ ?_
  · refine ((standardPlaneDiffeomorph.{u}.contMDiff x).mdifferentiableAt (by simp)).mfderiv.trans ?_
    have hw : writtenInExtChartAt (orthantCorners ∅) (orientedSurface.{u} (ℝ × ℝ)).corners x
        standardPlaneDiffeomorph.{u} = planeEquiv ∘ planeRect := funext fun y => by
      show planeEquiv (planeRect (ModelDisk.toPlane
        (ModelDisk.up.{u} ((orthantCorners ∅).symm y)))) = _
      rw [ModelDisk.orthantCorners_symm_apply]
      rfl
    rw [hw, (orthantCorners ∅).range_eq_univ, fderivWithin_univ]
    exact (planeEquiv.hasFDerivAt.comp _ (hasFDerivAt_planeRect _)).fderiv
  · have h : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, 0 < L.det → 0 < LinearMap.det
        ((planeEquiv.toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∘ₗ
            (planeEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)) :=
      fun L hL => hL.trans_eq (LinearMap.det_conj _ _).symm
    refine lt_of_lt_of_eq (h (((planeCoordVec.symm : ℂ →L[ℝ] ℝ × ℝ).comp
      (planePoint.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)).comp
        (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) ?_) (congrArg LinearMap.det ?_)
    · rw [det_plane]
      simp [planeCoordVec, planeEquiv]
    · ext v
      simp

/-- **The plane of the atlas as an embedded plane of its oriented surface.** -/
def standardPlane : Surface.plane.{u} false ⟶ orientedSurface.{u} (ℝ × ℝ) :=
  (⟨⟨standardPlaneDiffeomorph.{u}, standardPlaneDiffeomorph.{u}.continuous⟩,
    ⟨standardPlaneDiffeomorph.{u}.injective, standardPlaneDiffeomorph.{u}.isLocalDiffeomorph⟩,
    preserves_standardPlane⟩ :
      Surface.OrientedEmbedding (Surface.plane.{u} false) (orientedSurface.{u} (ℝ × ℝ)))

/-- The standard plane, read on the plane of the atlas, is the identity. -/
theorem planeMap_standardPlane : planeMap standardPlane.{u} = id := by
  funext p
  show planeRect (ModelDisk.toPlane (ModelDisk.ofPlane.{u} (planePoint (planeCoord p)))) = p
  simp [planeRect]

end RibbonGraphB

end

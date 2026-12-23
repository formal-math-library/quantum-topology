/-
Maps from the plane into a surface étale over the plane.
-/
import Canon.Lemmas.FactorizationHomology.PlaneMap
import Canon.Lemmas.Manifold.EtaleAtlas

/-!
# Maps from the plane into a surface étale over the plane

Let `M` be a space all of whose charts are restrictions of one map `π` to the model space of
the plane, so that `M` is a surface spread over the plane.  A continuous map `f` from the plane
into `M` is a lift of the map `F` of `ℝ²` that `π ∘ f` is.  When `F` is smooth, so is `f`, with
the same differential (`mfderiv_of_proj_eq_planeMap`); when moreover the Jacobian determinant of
`F` does not vanish, `f` is a local diffeomorphism (`isLocalDiffeomorph_of_proj_eq_planeMap`),
and when it is positive, `f` preserves the constant orientations
(`preserves_of_proj_eq_planeMap`).
-/

universe u v

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace FactorizationHomology

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (Orthant ∅) M] {π : M → Orthant ∅}
  {f : ModelDisk.{u} (Orthant ∅) → M}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- A continuous lift to `M` of a smooth map of the plane is smooth. -/
theorem contMDiff_of_proj_eq_planeMap (h : ∀ e ∈ atlas (Orthant ∅) M, ⇑e = π)
    (hf : Continuous f) {n : WithTop ℕ∞} (hF : ContDiff ℝ n F)
    (hπf : ∀ x, (π (f x)).val = F (ModelDisk.toPlane x)) :
    ContMDiff (orthantCorners ∅) (orthantCorners ∅) n f := fun x => by
  rw [Manifold.contMDiffAt_iff_comp_of_atlas_eq h hf.continuousAt]
  have hcomp : π ∘ f = ModelDisk.down ∘ ModelDisk.planeMap.{u} F := by
    funext y
    exact Subtype.ext (hπf y)
  rw [hcomp]
  exact ((ModelDisk.contMDiff_down (orthantCorners ∅) n).comp (ModelDisk.contMDiff_planeMap hF)) x

/-- The differential of a continuous lift to `M` of a smooth map `F` of the plane is the
derivative of `F`. -/
theorem mfderiv_of_proj_eq_planeMap [IsManifold (orthantCorners ∅) 1 M]
    (h : ∀ e ∈ atlas (Orthant ∅) M, ⇑e = π) (hf : Continuous f) (hF : ContDiff ℝ 1 F)
    (hπf : ∀ x, (π (f x)).val = F (ModelDisk.toPlane x)) (x : ModelDisk.{u} (Orthant ∅)) :
    mfderiv (orthantCorners ∅) (orthantCorners ∅) f x = fderiv ℝ F (ModelDisk.toPlane x) := by
  have hd : MDifferentiableAt (orthantCorners ∅) (orthantCorners ∅) f x :=
    (contMDiff_of_proj_eq_planeMap h hf hF hπf x).mdifferentiableAt one_ne_zero
  have hcomp : π ∘ f = ModelDisk.down ∘ ModelDisk.planeMap.{u} F := by
    funext y
    exact Subtype.ext (hπf y)
  rw [← Manifold.mfderiv_comp_of_atlas_eq h hd, hcomp,
    mfderiv_comp x
      (((ModelDisk.contMDiff_down (orthantCorners ∅) 1) _).mdifferentiableAt one_ne_zero)
      (((ModelDisk.contMDiff_planeMap hF) x).mdifferentiableAt one_ne_zero),
    ModelDisk.mfderiv_down, ModelDisk.mfderiv_planeMap hF]
  exact ContinuousLinearMap.id_comp _

/-- A continuous lift to `M` of a smooth map of the plane with nowhere vanishing Jacobian
determinant is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_proj_eq_planeMap [IsManifold (orthantCorners ∅) ∞ M]
    (h : ∀ e ∈ atlas (Orthant ∅) M, ⇑e = π) (hf : Continuous f) (hF : ContDiff ℝ ∞ F)
    (hπf : ∀ x, (π (f x)).val = F (ModelDisk.toPlane x))
    (hdet : ∀ p, LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    IsLocalDiffeomorph (orthantCorners ∅) (orthantCorners ∅) ∞ f := fun x => by
  have : IsManifold (orthantCorners ∅) 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contMDiff_of_proj_eq_planeMap h hf hF hπf y) ?_
  rw [mfderiv_of_proj_eq_planeMap h hf (hF.of_le (by simp)) hπf]
  exact ModelDisk.bijective_of_det_ne_zero _ (hdet _)

/-- A continuous lift to `M` of a continuously differentiable map of the plane with positive
Jacobian determinant preserves the constant orientations. -/
theorem preserves_of_proj_eq_planeMap [IsManifold (orthantCorners ∅) 1 M]
    (h : ∀ e ∈ atlas (Orthant ∅) M, ⇑e = π) (hf : Continuous f) (hF : ContDiff ℝ 1 F)
    (hπf : ∀ x, (π (f x)).val = F (ModelDisk.toPlane x))
    (hdet : ∀ p, 0 < LinearMap.det
      (fderiv ℝ F p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (ModelDisk.orientation.{u} (orthantCorners ∅) o).Preserves
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) h o) f := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  have hb := ModelDisk.bijective_of_det_ne_zero (fderiv ℝ F (ModelDisk.toPlane x)) (hdet _).ne'
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective
      (fderiv ℝ F (ModelDisk.toPlane x) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hb
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_of_proj_eq_planeMap h hf hF hπf]
    rfl
  · exact (_root_.Orientation.map_eq_iff_det_pos o A (by simp)).2 (hdet _)

end FactorizationHomology

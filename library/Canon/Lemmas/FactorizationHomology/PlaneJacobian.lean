/-
The differential of a framed or oriented embedding of the plane has positive determinant.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.FactorizationHomology.PlaneCoordinates
import Canon.Lemmas.FactorizationHomology.PlaneMap

/-!
# The Jacobian determinant of a morphism of the plane

* `ModelDisk.det_mfderiv_pos_of_preserves`: a map of the copy of the plane that preserves a
  constant orientation has a differential of positive determinant at every point.
* `det_pos_of_units_path`: a path of invertible linear maps that ends at the identity starts
  at a linear map of positive determinant.
* `Surface.det_mfderiv_pos`: the differential of a morphism from the plane to itself, a framed
  or oriented embedding, has positive determinant at every point.
* `Surface.not_toContinuousMap_eq_reflection`: the reflection `(x, y) ↦ (x, -y)` is not the
  underlying map of a morphism from the plane to itself.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory

noncomputable section

namespace FactorizationHomology

/-- A path of invertible continuous linear maps of a real vector space of finite dimension
that ends at the identity starts at a linear map of positive determinant: the determinant does
not vanish along the path. -/
theorem det_pos_of_units_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (γ : C(unitInterval, (E →L[ℝ] E)ˣ)) (h₁ : γ 1 = 1) :
    0 < LinearMap.det (((γ 0 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  have hc : Continuous fun t : unitInterval =>
      (((γ t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)).det :=
    ContinuousLinearMap.continuous_det.comp (Units.continuous_val.comp γ.continuous)
  have hne : ∀ t : unitInterval,
      (((γ t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)).det ≠ 0 := fun t h => by
    have h2 : LinearMap.det ((((γ t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E) *
        ((((γ t)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E)) = 1 := by
      have h3 : (((γ t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E) *
          ((((γ t)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
        have h4 := congrArg (fun A : E →L[ℝ] E => (A : E →ₗ[ℝ] E)) (γ t).mul_inv
        exact h4
      rw [h3, map_one]
    rw [map_mul] at h2
    have h5 : LinearMap.det (((γ t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := h
    rw [h5, zero_mul] at h2
    exact zero_ne_one h2
  by_contra hneg
  have h0 : (((γ 0 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)).det < 0 :=
    lt_of_le_of_ne (not_lt.1 hneg) (hne 0)
  have h1 : (0 : ℝ) < (((γ 1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)).det := by
    rw [h₁]
    change (0 : ℝ) < LinearMap.det (1 : E →ₗ[ℝ] E)
    rw [map_one]
    exact one_pos
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
    (⟨h0.le, h1.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  exact hne t ht

namespace ModelDisk

/-- A map of the copy of the plane that preserves a constant orientation has a differential of
positive determinant at every point. -/
theorem det_mfderiv_pos_of_preserves
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {f : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅)}
    (hf : (orientation.{u} (orthantCorners ∅) o).Preserves (orientation.{u} (orthantCorners ∅) o)
      f) (x : ModelDisk.{u} (Orthant ∅)) :
    0 < (mfderiv (orthantCorners ∅) (orthantCorners ∅) f x).det := by
  rw [Manifold.Orientation.preserves_iff] at hf
  obtain ⟨A, hA, ho⟩ := hf x
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have h1 : (mfderiv (orthantCorners ∅) (orthantCorners ∅) f x).det = LinearMap.det
      (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    congrArg LinearMap.det (LinearMap.ext fun v => (hA v).symm)
  rw [h1]
  exact (_root_.Orientation.map_eq_iff_det_pos o A' (by simp)).1 ho

end ModelDisk

namespace Surface

/-- The differential of a morphism from the plane to itself, a framed or an oriented embedding,
has positive determinant at every point: an oriented embedding preserves the standard
orientation, and the homotopy of a framed embedding joins its differential to the identity
among the invertible linear maps. -/
theorem det_mfderiv_pos : (s : Bool) → (f : Surface.plane.{u} s ⟶ Surface.plane.{u} s) →
    (p : Surface.plane.{u} s) →
    0 < (mfderiv (Surface.plane.{u} s).corners (Surface.plane.{u} s).corners
      (Hom.toContinuousMap f) p).det
  | false, f, p =>
    ModelDisk.det_mfderiv_pos_of_preserves _
      (Subtype.property (p := fun e => IsEmbedding _ _ e ∧ _) f).2 p
  | true, f, p => by
    let γ : C(unitInterval,
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
      ⟨fun t => FramedEmbedding.homotopy f (p, t),
        (FramedEmbedding.homotopy f).continuous.comp (Continuous.prodMk_right p)⟩
    have h := det_pos_of_units_path γ (FramedEmbedding.homotopy_one f p)
    have h0 : ((γ 0 : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          mfderiv (Surface.plane.{u} true).corners (Surface.plane.{u} true).corners
            (FramedEmbedding.toContinuousMap f) p :=
      ContinuousLinearMap.ext fun v => FramedEmbedding.homotopy_zero f p v
    rw [h0] at h
    exact h

/-- The coordinates of the plane, as a surface, are those of its points of `ℝ²`. -/
theorem planeHomeo_apply (s : Bool) (x : Surface.plane.{u} s) :
    planeHomeo s x = (ModelDisk.toPlane x 0, ModelDisk.toPlane x 1) :=
  rfl

/-- The reflection `(x, y) ↦ (x, -y)` of the plane is not the underlying map of a morphism from
the plane to itself, framed or oriented: its Jacobian determinant is negative. -/
theorem not_toContinuousMap_eq_reflection (s : Bool)
    (f : Surface.plane.{u} s ⟶ Surface.plane.{u} s)
    (h : ∀ x, planeHomeo s (Hom.toContinuousMap f x) =
      ((planeHomeo s x).1, -(planeHomeo s x).2)) : False := by
  have hf : (⇑(Hom.toContinuousMap f) : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅)) =
      ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg) := by
    funext x
    have h1 := h x
    rw [planeHomeo_apply, planeHomeo_apply] at h1
    have h2 : ModelDisk.toPlane (Hom.toContinuousMap f x) =
        PlaneMap.prod id Neg.neg (ModelDisk.toPlane x) := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.snd h1
    exact congrArg ModelDisk.ofPlane h2
  have hpos : 0 < (mfderiv (orthantCorners ∅) (orthantCorners ∅)
      (ModelDisk.planeMap.{u} (PlaneMap.prod id Neg.neg)) (ModelDisk.ofPlane.{u} 0)).det :=
    (congrArg (fun g : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅) =>
      0 < (mfderiv (orthantCorners ∅) (orthantCorners ∅) g (ModelDisk.ofPlane.{u} 0)).det)
        hf).mp (det_mfderiv_pos s f (ModelDisk.ofPlane 0))
  rw [ModelDisk.mfderiv_planeMap PlaneMap.contDiff_reflection] at hpos
  have hneg := PlaneMap.det_fderiv_reflection (ModelDisk.toPlane (ModelDisk.ofPlane.{u} 0))
  exact absurd (hneg ▸ hpos : (0 : ℝ) < -1) (by norm_num)

end Surface

end FactorizationHomology

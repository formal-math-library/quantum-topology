import Canon.Geometry.Manifold.Instances.TorusAnnulus
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for the local models of the torus and the annulus

The torus model is read on the torus `S¹ × S¹` itself (`Circle × Circle`), and set against the
annulus model, whose range is a closed half-plane.
-/

namespace SmoothTorus.Sanity

open scoped Manifold ContDiff

/-- The torus model is the identity of `ℝ¹ × ℝ¹`: it sends the pair `(x, y)` to `(x, y)`, first
factor first. -/
theorem model_apply (x y : EuclideanSpace ℝ (Fin 1)) : SmoothTorus.model (x, y) = (x, y) :=
  rfl

/-- The torus model is the model of the normed space `ℝ¹ × ℝ¹` over itself. -/
theorem model_eq_self :
    SmoothTorus.model = 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  modelWithCornersSelf_prod.symm

/-- The torus model has no corners: its range is the whole plane `ℝ¹ × ℝ¹`. -/
theorem range_model : Set.range SmoothTorus.model = Set.univ :=
  SmoothTorus.model.range_eq_univ

/-- The local model of the torus has no boundary, which tells it from the models of the annulus and
of the square. -/
theorem boundaryless_model : SmoothTorus.model.Boundaryless :=
  inferInstance

/-- The local model of the torus identifies its model space with the plane `ℝ¹ × ℝ¹`. -/
theorem bijective_model : Function.Bijective SmoothTorus.model :=
  ⟨SmoothTorus.model.injective, Set.range_eq_univ.1 range_model⟩

/-- The annulus model differs from the torus model: its range is the closed half-plane
`{(x, y) | 0 ≤ y}`, which misses the point `(0, -1)` that the torus model reaches. -/
theorem mem_range_model_and_notMem_range_annulus :
    ((0, -EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈
        Set.range SmoothTorus.model ∧
      ((0, -EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∉
        Set.range SmoothAnnulus.model := by
  refine ⟨by rw [range_model]; trivial, ?_⟩
  rintro ⟨p, hp⟩
  have h1 : (SmoothAnnulus.model p).2 0 = -1 := by
    rw [hp]
    simp
  have h2 : 0 ≤ (SmoothAnnulus.model p).2 0 := p.2.2
  rw [h1] at h2
  norm_num at h2

/-- The torus `S¹ × S¹` is a smooth manifold over the torus model. -/
theorem isManifold_torus : IsManifold SmoothTorus.model ∞ (Circle × Circle) :=
  inferInstance

/-- The torus `S¹ × S¹` has no boundary over the torus model: every point is interior. -/
theorem boundary_torus : SmoothTorus.model.boundary (Circle × Circle) = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

/-- The tangent spaces of the torus over the torus model are planes: their dimension is `2`. -/
theorem finrank_tangentSpace_torus (x : Circle × Circle) :
    Module.finrank ℝ (TangentSpace SmoothTorus.model x) = 2 :=
  fact_finrank_circleSurface.out

/-- The projection of the torus onto its first circle has the first projection of `ℝ¹ × ℝ¹` as
its differential. -/
theorem mfderiv_fst (p : Circle × Circle) :
    mfderiv SmoothTorus.model (𝓡 1) Prod.fst p =
      ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  _root_.mfderiv_fst

/-- The projection of the torus onto its second circle has the second projection of `ℝ¹ × ℝ¹` as
its differential. -/
theorem mfderiv_snd (p : Circle × Circle) :
    mfderiv SmoothTorus.model (𝓡 1) Prod.snd p =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
  _root_.mfderiv_snd

end SmoothTorus.Sanity

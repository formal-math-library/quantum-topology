/-
The sphere as an extended surface, and its tangent vectors given in space.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.SingularHomology.SphereTopology

/-!
# The sphere as an extended surface, and its tangent vectors

The sphere `S²` is connected and its first real cohomology vanishes, so it is an extended surface
with the zero Lagrangian subspace.  A tangent vector of the sphere at a point `x` is given by its
image in space, which is any vector orthogonal to `x`.

## Main definitions and results

* `CGP.extendedSphere`: the sphere `S²` with the zero Lagrangian subspace.
* `CGP.spaceVector x`: the image in space of the tangent vectors of the sphere at `x`, a linear
  map, injective with range the orthogonal complement of `x`.
* `CGP.sphereTangent x w hw`: the tangent vector of the sphere at `x` whose image in space is the
  vector `w`, orthogonal to `x`; `CGP.spaceVector_sphereTangent` and `CGP.spaceVector_injective`
  characterise it, and `CGP.sphereTangent_ne_zero` says that it is not zero when `w` is not.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace CGP

/-- The sphere `S²` is connected. -/
instance connectedSpace_sphere : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  inferInstanceAs (ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The sphere `S²` as an extended surface: its first real cohomology vanishes, and its
Lagrangian subspace is the zero subspace. -/
abbrev extendedSphere : ExtendedSurface where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The image in space of the tangent vectors of the sphere `S²` at the point `x`: the
differential at `x` of the inclusion of the sphere in space. -/
def spaceVector (x : (ClosedOrientedManifold.sphere 2).carrier) :
    TangentSpace (𝓡 2) x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  show TangentSpace (𝓡 2) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) from
    mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 →
      EuclideanSpace ℝ (Fin (2 + 1))) x

/-- A tangent vector of the sphere is determined by its image in space. -/
theorem spaceVector_injective (x : (ClosedOrientedManifold.sphere 2).carrier) :
    Function.Injective (spaceVector x) :=
  injective_mvfderiv_subtypeVal_sphere
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)

/-- The images in space of the tangent vectors of the sphere at `x` are the vectors orthogonal
to `x`. -/
theorem range_spaceVector (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (spaceVector x).range = (Submodule.span ℝ {x.1})ᗮ :=
  range_mvfderiv_subtypeVal (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)

/-- The image in space of a tangent vector of the sphere at `x` is orthogonal to `x`. -/
theorem inner_spaceVector (x : (ClosedOrientedManifold.sphere 2).carrier)
    (v : TangentSpace (𝓡 2) x) : inner ℝ x.1 (spaceVector x v) = 0 := by
  have h : spaceVector x v ∈ (spaceVector x).range := ⟨v, rfl⟩
  rw [range_spaceVector, Submodule.mem_orthogonal_singleton_iff_inner_right] at h
  exact h

/-- A vector of space orthogonal to the point `x` of the sphere is the image of a tangent vector
of the sphere at `x`. -/
theorem exists_spaceVector_eq (x : (ClosedOrientedManifold.sphere 2).carrier)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : inner ℝ x.1 w = 0) :
    ∃ v : TangentSpace (𝓡 2) x, spaceVector x v = w := by
  have h : w ∈ (spaceVector x).range := by
    rw [range_spaceVector, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hw
  exact h

/-- The tangent vector of the sphere `S²` at the point `x` whose image in space is the vector
`w`, which is orthogonal to `x`. -/
def sphereTangent (x : (ClosedOrientedManifold.sphere 2).carrier) (w : EuclideanSpace ℝ (Fin 3))
    (hw : inner ℝ x.1 w = 0) : TangentSpace (𝓡 2) x :=
  Classical.choose (exists_spaceVector_eq x hw)

/-- The image in space of the tangent vector `sphereTangent x w hw` is `w`. -/
theorem spaceVector_sphereTangent (x : (ClosedOrientedManifold.sphere 2).carrier)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : inner ℝ x.1 w = 0) :
    spaceVector x (sphereTangent x w hw) = w :=
  Classical.choose_spec (exists_spaceVector_eq x hw)

/-- The tangent vector of the sphere with a non-zero image in space is not zero. -/
theorem sphereTangent_ne_zero (x : (ClosedOrientedManifold.sphere 2).carrier)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : inner ℝ x.1 w = 0) (hw0 : w ≠ 0) :
    sphereTangent x w hw ≠ 0 := by
  intro h
  apply hw0
  rw [← spaceVector_sphereTangent x w hw, h, map_zero]

end CGP

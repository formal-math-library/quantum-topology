/-
The reflection of the sphere as a diffeomorphism onto the sphere with the opposite orientation.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The reflection of the sphere

The reflection `z ↦ (-z₀, z₁, …, z_m)` of `ℝ^(m + 1)` in the hyperplane orthogonal to the first
basis vector restricts to a diffeomorphism of the unit sphere `S^m` which reverses the standard
orientation.  Read as a map from `S^m` to `S^m` with the opposite orientation, it preserves
orientation.

## Main definitions

* `BordismB.sphereReflection m`: the reflection, a diffeomorphism from the sphere `S^m` to the
  sphere with the opposite orientation.

## Main results

* `BordismB.preserves_sphereReflection`: the reflection carries the standard orientation of the
  sphere to the opposite one.
* `BordismB.firstReflection_apply_zero`, `BordismB.firstReflection_apply_of_ne`: the
  coordinates of the image of a point.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace BordismB

/-- The linear reflection of `ℝ^(m + 1)` in the hyperplane orthogonal to the first basis
vector. -/
def firstReflection (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))})ᗮ.reflection

/-- The reflection in the hyperplane orthogonal to the first basis vector subtracts twice the
first coordinate in the direction of that vector. -/
theorem firstReflection_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    firstReflection m x = x - (2 * x 0) • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin (m + 1))) := by
  unfold firstReflection
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [EuclideanSpace.inner_single_left, two_mul, sub_eq_add_neg, add_smul]
  abel

/-- The reflection changes the sign of the first coordinate. -/
theorem firstReflection_apply_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    firstReflection m x 0 = -x 0 := by
  rw [firstReflection_apply]
  simp
  ring

/-- The reflection keeps the other coordinates. -/
theorem firstReflection_apply_of_ne (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ≠ 0) : firstReflection m x i = x i := by
  rw [firstReflection_apply]
  simp [hi]

/-- The reflection has determinant `-1`. -/
theorem det_firstReflection (m : ℕ) :
    LinearMap.det ((firstReflection m).toLinearEquiv :
      EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = -1 := by
  have h1 := (Submodule.span ℝ
    {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  exact h1

/-- The reflection `z ↦ (-z₀, z₁, …, z_m)` of the unit sphere `S^m` of `ℝ^(m + 1)`, as a
diffeomorphism from the sphere to the sphere with the opposite orientation. -/
def sphereReflection (m : ℕ) :
    (ClosedOrientedManifold.sphere m).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      (ClosedOrientedManifold.sphere m).reverse.carrier :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ m
  { toEquiv := Manifold.sphereEquiv (firstReflection m)
    contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := m) (firstReflection m)).of_le le_top
    contMDiff_invFun :=
      (Manifold.contMDiff_sphereEquiv (n := m) (firstReflection m).symm).of_le le_top }

/-- The point of `ℝ^(m + 1)` under the image of a point of the sphere by the reflection. -/
theorem coe_sphereReflection (m : ℕ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    @Subtype.val (EuclideanSpace ℝ (Fin (m + 1))) _ (sphereReflection m z) =
      firstReflection m z :=
  rfl

/-- The reflection carries the standard orientation of the sphere to the opposite one. -/
theorem preserves_sphereReflection (m : ℕ) :
    (ClosedOrientedManifold.sphere m).orientation.Preserves
      (ClosedOrientedManifold.sphere m).reverse.orientation (sphereReflection m) := by
  have h : (Manifold.sphereOrientation m).Reverses (Manifold.sphereOrientation m)
      (Manifold.sphereEquiv (firstReflection m)) := by
    rw [Manifold.reverses_sphereEquiv_iff, det_firstReflection]
    norm_num
  exact h

end BordismB

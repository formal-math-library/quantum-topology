/-
The reflection of a sphere in an equator.
-/
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The reflection of a sphere in an equator

For a point `v` of the unit sphere of `ℝⁿ⁺¹`, the reflection in the hyperplane orthogonal to `v`
exchanges the two hemispheres around `v` and `-v`.

## Main definition

* `ComparisonTheorems.SkeinHermitianForm.equatorReflection v`: the reflection in the equator `⟪x, v⟫ = 0`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Function Metric

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {n : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The reflection of the sphere in its equator `⟪x, v⟫ = 0`. -/
def equatorReflection : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Manifold.sphereEquiv (Submodule.span ℝ {(v : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection

/-- The reflection in an equator is smooth. -/
theorem contMDiff_equatorReflection : ContMDiff (𝓡 n) (𝓡 n) ∞ (equatorReflection v) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (Manifold.contMDiff_sphereEquiv (n := n) _).of_le le_top

/-- The reflection in an equator is an involution. -/
theorem involutive_equatorReflection : Involutive (equatorReflection v) := fun _ =>
  Subtype.ext (Submodule.reflection_reflection _ _)

/-- The reflection in an equator reverses the orientation of the sphere. -/
theorem reverses_equatorReflection : (Manifold.sphereOrientation n).Reverses
    (Manifold.sphereOrientation n) (equatorReflection v) := by
  refine (Manifold.reverses_sphereEquiv_iff n _).2 ?_
  have h := (Submodule.span ℝ {(v : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (ne_zero_of_mem_unit_sphere v),
    pow_one] at h
  exact h.trans_lt (by norm_num)

/-- The reflection in an equator changes the sign of the height. -/
theorem inner_equatorReflection (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ⟪(equatorReflection v x : EuclideanSpace ℝ (Fin (n + 1))),
        (v : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      -⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫ := by
  have h1 : (Submodule.span ℝ {(v : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection
      (v : EuclideanSpace ℝ (Fin (n + 1))) = -(v : EuclideanSpace ℝ (Fin (n + 1))) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h2 := (Submodule.span ℝ {(v : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection.inner_map_map
    (x : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1)))
  rw [h1, inner_neg_right] at h2
  exact neg_eq_iff_eq_neg.1 h2

variable {v} in
/-- The reflection in an equator fixes it. -/
theorem equatorReflection_eq_self {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hx : ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), (v : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0) :
    equatorReflection v x = x :=
  Subtype.ext (Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx))

end ComparisonTheorems.SkeinHermitianForm

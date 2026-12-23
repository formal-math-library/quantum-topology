/-
The 2-sphere has no relative vector field.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Topology.SphereVectorField
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The 2-sphere has no relative vector field

A closed surface with Euler characteristic two: by the hairy ball theorem every continuous vector
field on it has a zero.

## Main result

* `ComplementaryLemmas.not_isRelativeVectorField_sphereTwo`
-/

open scoped Manifold ContDiff
open Metric SmoothEulerStructure

namespace ComplementaryLemmas

/-- **The 2-sphere has no relative vector field.** -/
theorem not_isRelativeVectorField_sphereTwo
    (u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, TangentSpace (𝓡 2) x) :
    ¬ IsRelativeVectorField (𝓡 2) u := by
  intro hu
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := Subtype.val
  have hj : Continuous (tangentMap (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j) :=
    ContMDiff.continuous_tangentMap (n := ∞) contMDiff_coe_sphere (by simp)
  obtain ⟨x, hx⟩ := EuclideanSpace.exists_eq_zero_of_tangent_sphere
    (w := fun x => mvfderiv (𝓡 2) j x (u x))
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous).comp (hj.comp hu.1)) fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1
      ((range_mvfderiv_subtypeVal (n := 2) x).le ⟨u x, rfl⟩)
  exact hu.2.1 x (injective_mvfderiv_subtypeVal_sphere x (hx.trans (map_zero _).symm))

end ComplementaryLemmas

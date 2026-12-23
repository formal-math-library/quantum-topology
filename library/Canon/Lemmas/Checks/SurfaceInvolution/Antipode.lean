/-
The antipodal map of the two-sphere reverses orientation, also as a homeomorphism.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The antipodal map of the two-sphere

The antipodal map has order two and no fixed point. It reverses every orientation of the two-sphere.

## Main results

* `Checks.SurfaceInvolution.not_homeomorphPreserves_neg`
-/

open Metric
open scoped Manifold ContDiff

namespace Checks.SurfaceInvolution

/-- The antipodal map of the two-sphere, as a homeomorphism, preserves no orientation. -/
theorem not_homeomorphPreserves_neg
    (o : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) :
    ¬ o.HomeomorphPreserves o (Homeomorph.neg (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) := by
  intro h
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  let f : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  have hf : o.Preserves o f :=
    (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves f).2 h
  have key : (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => -x) := by
    rcases Manifold.eq_sphereOrientation_or_eq_neg 2 one_le_two o with rfl | rfl
    · exact hf
    · exact Manifold.Orientation.preserves_neg_neg_iff.1 hf
  exact absurd ((Manifold.preserves_neg_sphereOrientation_iff 2).1 key) (by decide)

end Checks.SurfaceInvolution

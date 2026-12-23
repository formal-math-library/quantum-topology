import Canon.Bridge.Proofs.Manifold.OrientationLoop
import Canon.Manifold.Orientation.Sphere
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# No loop of embedded spaces reverses the orientation of the three-sphere

A continuous family `F t`, `t ∈ [0, 1]`, of injective maps from `ℝ³` to the three-sphere cannot
have `F 1 = F 0 ∘ R` for a linear map `R` of negative determinant: the three-sphere is
orientable.

## Main result

* `Manifold3.false_of_reflected_loop`
-/

open Metric Function
open scoped unitInterval Manifold

namespace Manifold3

/-- **The three-sphere has no orientation-reversing loop.**  A continuous family of injective
maps of `ℝ³` into the three-sphere over the interval does not end with its first map composed
with a linear map of negative determinant. -/
theorem false_of_reflected_loop (F : I × EuclideanSpace ℝ (Fin 3) → Canon.SphereThree)
    (hF : Continuous F) (hinj : ∀ t, Injective fun x => F (t, x))
    (R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hR : R.det < 0)
    (hloop : ∀ x, F (1, x) = F (0, R x)) : False :=
  (Manifold.sphereOrientation 3).false_of_reflected_loop F hF hinj R hR hloop

end Manifold3

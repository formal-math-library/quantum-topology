/-
The closed oriented 3-manifold `S² × S¹`, up to diffeomorphism.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# The product of the sphere and the circle

## Main definitions

* `BordismB.ClosedOrientedManifold.IsSphereTimesCircle P`: `P` is `S² × S¹`, up to an
  orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff

namespace BordismB.ClosedOrientedManifold

/-- A closed oriented 3-manifold is *`S² × S¹`* when an orientation-preserving diffeomorphism
carries it to the product of the unit sphere of `ℝ³` and the unit circle, with the product of
their standard orientations.

See more: standard textbooks
Convention: manifolds are taken up to orientation-preserving diffeomorphism; `S² × S¹` carries the product of the outward-normal-first orientation of the sphere and the anticlockwise orientation of the circle. -/
def IsSphereTimesCircle (P : ClosedOrientedManifold 3) : Prop :=
  ∃ ψ : P.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
    P.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) ψ

end BordismB.ClosedOrientedManifold

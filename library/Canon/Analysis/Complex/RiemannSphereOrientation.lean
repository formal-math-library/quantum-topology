/-
Orientation-preserving homeomorphisms of the Riemann sphere.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactification.OnePoint.Basic
import Canon.Topology.OrientationPreserving

/-!
# Orientation-preserving homeomorphisms of the Riemann sphere

The Riemann sphere is the one-point compactification `OnePoint ℂ`, oriented by the complex plane.
A homeomorphism of it need not be differentiable, so its behaviour on orientations is read off the
local degree (`IsOrientationPreservingAt`) in the affine coordinate.

## Main definitions

* `RiemannSphere.IsOrientationPreserving f`: the homeomorphism `f` of `OnePoint ℂ` preserves the
  orientation.
-/

open scoped OnePoint

namespace RiemannSphere

/-- A homeomorphism `f` of the Riemann sphere `ℂ ∪ {∞}` *preserves orientation* if, read in the
coordinate of `ℂ`, it has local degree one at every finite point with finite image. These points
form a connected dense open set (the sphere without at most two points), and near each of them the
value `0` given to the preimage of `∞` by `OnePoint.elim` is never used.

See more: standard textbooks
Convention: orientation is detected by the local degree in the affine coordinate at the finite points with finite image; no derivative is used. -/
def IsOrientationPreserving (f : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  ∀ x y : ℂ, f (x : OnePoint ℂ) = (y : OnePoint ℂ) →
    IsOrientationPreservingAt (fun u : ℂ => (f (u : OnePoint ℂ)).elim 0 id) x

end RiemannSphere

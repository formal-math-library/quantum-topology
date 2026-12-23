/-
Critical points of the time on a surface in a cylinder.
-/
import Canon.Manifold.OrientedManifold
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Critical points of the time

* `ComplementaryLemmas.IsTimeCriticalPoint S p`: the point `p` is a critical point of the time on `S`.
-/

open Filter Topology
open scoped Manifold

namespace ComplementaryLemmas

variable {M : Manifold.OrientedManifold.{0} (𝓡 3)}

/-- The point `p` is a critical point of the time on the set `S` in `ℝ × M`: it lies on `S`, and no
curve in `S` through `p` has a velocity with a component in the direction of the time.  For surfaces
over the 3-sphere of unit quaternions this is `SingularInstanton.IsTimeCritical`. -/
def IsTimeCriticalPoint (S : Set (ℝ × M.carrier)) (p : ℝ × M.carrier) : Prop :=
  p ∈ S ∧ ∀ γ : ℝ → ℝ × M.carrier, γ 0 = p →
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ 0 →
      (∀ᶠ r in 𝓝 0, γ r ∈ S) → deriv (fun r => (γ r).1) 0 = 0

end ComplementaryLemmas

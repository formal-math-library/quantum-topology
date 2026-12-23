/-
The poles of the two stereographic projections.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.SphereBridge

/-!
# The poles of the two stereographic projections

## Main results

* `Knot.spherePole_eq_northPole`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot

/-- The poles left out by the two inverse stereographic projections are one point. -/
theorem spherePole_eq_northPole : spherePole = Canon.SphereThree.northPole :=
  Subtype.ext coe_northPole.symm

end Knot

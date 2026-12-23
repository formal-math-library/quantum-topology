/-
Satellite knots are the knots with an essential torus in the exterior.
-/
import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.Satellite

/-!
# Satellite knots and essential tori

Purcell's book defines a satellite knot by an incompressible torus in the complement that is not
boundary parallel (Definition 8.6), and then describes it by a pattern and a companion.
`Knot.IsSatellite` is the second description.

## Main result

* `Checks.isSatellite_iff_exists_isEssentialTorus`: the two descriptions agree.
-/

namespace Checks

open Knot

/-- **Definition 8.6.** A knot of the `3`-sphere is a satellite knot exactly if its exterior
contains an incompressible torus that is not boundary parallel. -/
theorem isSatellite_iff_exists_isEssentialTorus
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : IsExterior K E) :
    IsSatellite K ↔ ∃ T : Set E, Manifold3.IsEssentialTorus T :=
  isSatellite_iff_isSatelliteKnot.trans hE.exists_isEssentialTorus_iff_other.symm

end Checks

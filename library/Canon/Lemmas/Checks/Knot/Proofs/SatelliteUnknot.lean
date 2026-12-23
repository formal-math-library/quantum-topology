/-
Trivial knots are not satellite knots.
-/
import Canon.Bridge.Proofs.Knot.SatelliteUnknot

/-!
# Trivial knots are not satellite knots

A satellite knot has a knotted companion and a pattern that lies in no ball of the solid torus and
is not isotopic to its core.  So its complement contains an incompressible torus, which that of a
trivial knot does not.

## Main result

* `Checks.not_isSatellite_of_coarseEquivalent`: a knot equivalent to the unknot is not a satellite
  knot.
-/

namespace Checks

open Knot

/-- **A trivial knot is not a satellite knot**: no homeomorphism of the sphere carries a satellite
knot onto the unknot. -/
theorem not_isSatellite_of_coarseEquivalent
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : CoarseEquivalent K sphereUnknot) : ¬ IsSatellite K :=
  fun hK => hK.isKnotted.2 h

end Checks

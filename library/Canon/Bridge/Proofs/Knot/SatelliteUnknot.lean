/-
The unknot of the 3-sphere is not a satellite knot.
-/
import Canon.Bridge.Proofs.Knot.Satellite
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.UnknotNotSatellite
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# The unknot is not a satellite knot

The boundary torus of a companion is incompressible in the complement of a satellite, so its
fundamental group would inject into the infinite cyclic group of the unknot.  The incompressibility
rests on the loop theorem, for topological tubes through a straightening of handles, both taken
from the other part of the library.

## Main results

* `Knot.not_isSatellite_sphereUnknot`: the great circle is not a satellite knot.
* `Knot.IsSatellite.isKnotted`: every satellite knot is a non-trivial knot.
-/

namespace Knot

/-- The great circle is not a satellite knot: there is no knotted companion with a pattern in a
tube of it whose image is the great circle. -/
theorem not_isSatellite_sphereUnknot : ¬ IsSatellite sphereUnknot := fun h =>
  Canon.IsUnknotInSphere.not_isSatelliteKnot Canon.Smoothing.handleStraightens
    (isUnknotInSphere_iff.2 (AmbientIsotopic.refl sphereUnknot))
    (isSatellite_iff_isSatelliteKnot.1 h)

/-- A satellite knot is knotted: it is tame and no homeomorphism of the sphere carries it onto
the great circle. -/
theorem IsSatellite.isKnotted {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : IsSatellite K) : IsKnotted K := by
  obtain ⟨e, P, he, hC, hP, hT, rfl⟩ := hK
  refine ⟨hT, fun hU => ?_⟩
  have hS : IsSatellite (e '' P) := ⟨e, P, he, hC, hP, hT, rfl⟩
  obtain ⟨f, hf⟩ := hU
  refine Canon.IsUnknotInSphere.not_isSatelliteKnot Canon.Smoothing.handleStraightens
    ?_ (isSatellite_iff_isSatelliteKnot.1 hS)
  exact Canon.AreHomeoEquivalent.isUnknotInSphere
    (coarseEquivalent_iff_areHomeoEquivalent.1 ⟨f, hf⟩)

end Knot

import Canon.Knot.Exterior
import Canon.Knot.FlatDiscBoundary
import Canon.Knot.Satellite
import Canon.Manifold3.EssentialTorus
import Mathlib.Analysis.Complex.Circle

/-!
# The unknot is not a satellite
-/

namespace Export

/-- An unknotted knot of the 3-sphere, one that bounds an embedded flat disc, is not a satellite,
no exterior of it contains an essential torus, and its complement is an open solid torus.

Catalogue: qt-thm-w-export-isunknotinsphere-not-issatelliteknot
Convention: an embedded disc is flat, as in the smooth category; the handle-straightening principle up to dimension three is a theorem and is not assumed, which only strengthens the statement; essential tori are looked for in a knot exterior. -/
theorem not_isSatellite_of_bounds_disc
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.BoundsFlatDisc K) :
    ¬ Knot.IsSatellite K ∧
      (∀ E, Knot.IsExterior K E → ∀ T : Set E, ¬ Manifold3.IsEssentialTorus T) ∧
      Nonempty ((Kᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ Circle × ℂ) := sorry

end Export

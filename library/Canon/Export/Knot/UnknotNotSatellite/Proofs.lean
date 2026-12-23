import Canon.Bridge.Proofs.Export.Knot.FlatDiscUnknot
import Canon.Export.Knot.UnknotNotSatellite.Statements

/-!
# The unknot is not a satellite: proof

## Main results

* `Export.not_isSatellite_of_bounds_disc_proved`
-/

namespace Export

-- the imports of the proof put another path to the norm of `ℂ` first; the statement's is kept
attribute [local instance 10000] NormedField.toNormedCommRing

/-- A knot bounding a flat disc is no satellite, its exteriors hold no essential torus and its
complement is an open solid torus.

Route: `Canon.IsUnknotInSphere.not_isSatelliteKnot` of the older part of the library, through
`not_isSatellite_flatRim`, `not_isEssentialTorus_flatRim` and
`nonempty_homeomorph_compl_flatRim`; handle straightening, assumed there, is supplied by
`Canon.Smoothing.handleStraightens`. -/
theorem not_isSatellite_of_bounds_disc_proved
    (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hK : Knot.BoundsFlatDisc K) :
    ¬ Knot.IsSatellite K ∧
      (∀ E, Knot.IsExterior K E → ∀ T : Set E, ¬ Manifold3.IsEssentialTorus T) ∧
      Nonempty ((Kᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ Circle × ℂ) := by
  obtain ⟨d, hd, hK⟩ := hK
  obtain rfl : (fun z => d (z, 0)) '' Metric.sphere 0 1 = K := by
    rw [← hK, ← flatRim_eq d]
    congr 1
    ext ⟨z, t⟩
    simp
  exact ⟨not_isSatellite_flatRim hd, fun E hE T => not_isEssentialTorus_flatRim hd hE T,
    nonempty_homeomorph_compl_flatRim hd⟩

end Export

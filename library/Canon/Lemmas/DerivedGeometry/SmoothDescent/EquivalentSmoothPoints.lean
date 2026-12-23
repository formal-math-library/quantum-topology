import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothMapsLift

/-!
# The points equivalent to the affines smooth over a prestack

The invertible arrows out of the affines smooth over `Y` with the smooth maps lift to these
affines, so the points equivalent to their images are again among them.

## Main results

* `DerivedGeometry.Prestack.range_equivalentPointsMap_le_smoothAffinesSmoothMaps`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- **The points equivalent to the affines smooth over `Y` with smooth maps are again such.** -/
theorem range_equivalentPointsMap_le_smoothAffinesSmoothMaps :
    Subcomplex.range (equivalentPoints.map (smoothAffinesSmoothMaps Y).ι) ≤
      (smoothAffinesSmoothMaps Y).unop := by
  obtain ⟨G, -, hG⟩ := exists_equivalentPoints_lift_smoothAffinesSmoothMaps Y
  rintro d _ ⟨z, rfl⟩
  rw [← ι₁_equivalentPointsArrows, ← hG]
  exact (G.app d (ι₁.app d z)).2

end DerivedGeometry.Prestack

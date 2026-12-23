import Canon.CobordismLow.Framed.DisjointUnion
import Canon.Lemmas.CobordismLow.Axis
import Canon.Lemmas.CobordismLow.FreshCoordinates

/-!
# The coordinates carrying tags

Tags of disjoint unions are put on the first coordinate of `ℓ²`, the other coordinates being moved
up by one. These are the first axis and the placing of the coordinates along the successor.

## Main results

* `CobordismLow.tagAxis_eq_axis`, `CobordismLow.firstCoord_eq_axisCoord`,
  `CobordismLow.shiftCoords_eq_placeCoords`: tags in terms of axes and placed coordinates.
-/

noncomputable section

namespace CobordismLow

/-- Tags lie on the first axis. -/
theorem tagAxis_eq_axis : tagAxis = axis 0 :=
  rfl

/-- The tag of a point is its first coordinate. -/
theorem firstCoord_eq_axisCoord : firstCoord = axisCoord 0 := by
  ext u
  simp [firstCoord, tagAxis, axisCoord, lp.evalCLM, lp.inner_single_left]

/-- The shift of coordinates is the placing along the successor. -/
theorem shiftCoords_eq_placeCoords : shiftCoords = placeCoords Nat.succ Nat.succ_injective :=
  rfl

end CobordismLow

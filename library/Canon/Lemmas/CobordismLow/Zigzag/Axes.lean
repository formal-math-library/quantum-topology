import Canon.CobordismLow.Framed.DisjointUnion
import Canon.Lemmas.CobordismLow.Axis

/-!
# Tags in coordinates

A tag writes the number before the coordinates. An exchange of the first two coordinates, made
invertible, rebrackets the positions of three tagged points.

## Main definitions

* `CobordismLow.bracketAxes`, `CobordismLow.bracketAxesInv`: the linear change of the first two
  coordinates and its inverse.

## Main results

* `CobordismLow.axisCoord_zero_pointTag`, `CobordismLow.axisCoord_succ_pointTag`: tags in
  coordinates.
-/

open scoped InnerProductSpace

noncomputable section

namespace CobordismLow

/-- A coordinate is the inner product with the unit vector. -/
theorem inner_axis (i : ℕ) (x : Ambient) : ⟪axis i, x⟫_ℝ = axisCoord i x := by
  rw [axis, lp.inner_single_left]
  simp [axisCoord, lp.evalCLM]

/-- The shift carries each unit vector to the next one. -/
@[simp]
theorem shiftCoords_axis (i : ℕ) : shiftCoords (axis i) = axis (i + 1) := by
  rw [shiftCoords, axis, OrthogonalFamily.linearIsometry_apply_single]
  simp [axis]

/-- The first coordinate of a tagged point is the tag. -/
@[simp]
theorem axisCoord_zero_pointTag (b : ℝ) (u : Ambient) : axisCoord 0 (pointTag b u) = b := by
  rw [← inner_axis]
  exact firstCoord_pointTag b u

/-- The other coordinates of a tagged point are those of the point. -/
@[simp]
theorem axisCoord_succ_pointTag (i : ℕ) (b : ℝ) (u : Ambient) :
    axisCoord (i + 1) (pointTag b u) = axisCoord i u := by
  have h : axisCoord (i + 1) tagAxis = 0 := by
    rw [show tagAxis = axis 0 from rfl, axisCoord_axis, if_neg (Nat.succ_ne_zero i)]
  rw [pointTag, map_add, map_smul, h, smul_zero, zero_add, ← inner_axis, ← shiftCoords_axis,
    shiftCoords.inner_map_map, inner_axis]

/-- The first tag at the origin is the origin. -/
theorem pointTag_zero_zero : pointTag 0 (0 : Ambient) = 0 := by
  simp [pointTag]

/-- The second tag at the origin is the first unit vector. -/
theorem pointTag_one_zero : pointTag 1 (0 : Ambient) = axis 0 := by
  simp [pointTag, show tagAxis = axis 0 from rfl]

/-- The first tag moves the first unit vector to the second. -/
theorem pointTag_zero_axis (i : ℕ) : pointTag 0 (axis i) = axis (i + 1) := by
  simp [pointTag]

/-- The second tag at the first unit vector is the sum of the first two. -/
theorem pointTag_one_axis (i : ℕ) : pointTag 1 (axis i) = axis 0 + axis (i + 1) := by
  simp [pointTag, show tagAxis = axis 0 from rfl]

/-- The first two coordinates `(y₀, y₁)` become `(y₁, y₀ - y₁)`, the others stay. -/
def bracketAxes : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient + (axisCoord 1 - axisCoord 0).smulRight (axis 0) +
    (axisCoord 0 - (2 : ℝ) • axisCoord 1).smulRight (axis 1)

/-- The first two coordinates `(x₀, x₁)` become `(x₀ + x₁, x₀)`, the others stay. -/
def bracketAxesInv : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient + (axisCoord 1).smulRight (axis 0) +
    (axisCoord 0 - axisCoord 1).smulRight (axis 1)

/-- The values of the change of coordinates. -/
theorem bracketAxes_apply (y : Ambient) :
    bracketAxes y = y + (axisCoord 1 y - axisCoord 0 y) • axis 0 +
      (axisCoord 0 y - 2 * axisCoord 1 y) • axis 1 := by
  simp [bracketAxes]

/-- The values of the inverse change of coordinates. -/
theorem bracketAxesInv_apply (x : Ambient) :
    bracketAxesInv x = x + axisCoord 1 x • axis 0 + (axisCoord 0 x - axisCoord 1 x) • axis 1 := by
  simp [bracketAxesInv]

/-- The inverse change undoes the change. -/
@[simp]
theorem bracketAxesInv_bracketAxes (y : Ambient) : bracketAxesInv (bracketAxes y) = y := by
  simp [bracketAxesInv_apply, bracketAxes_apply]
  module

/-- The change undoes its inverse. -/
@[simp]
theorem bracketAxes_bracketAxesInv (x : Ambient) : bracketAxes (bracketAxesInv x) = x := by
  simp [bracketAxesInv_apply, bracketAxes_apply]
  module

end CobordismLow

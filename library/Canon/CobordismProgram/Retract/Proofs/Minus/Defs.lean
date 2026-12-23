import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.CobordismProgram.Retract.Proofs.Double.Steps

/-!
# The point on the negative side

The source of the crossing interval is a point on the negative side of the wall.

## Main definitions

* `CobordismProgram.Retract.minusPoint n`: this point.
* `CobordismProgram.Retract.minusPointMap n`: its map out of the point.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable (n : ℕ)

/-- The source of the crossing interval is on the negative side. -/
theorem mem_minusSub_crossing_source :
    (minusSub n).Mem (((wallDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋0⦌)
      (PBordFrWallGamma.crossing n)) := by
  rw [mem_minusSub_iff, wallDiagram_map_rowEdge]
  rintro β z ⟨⟨q, rfl⟩, hbox⟩
  have h : q.1.1.2.1 0 < 1 / 4 := (hbox 0).2
  have hy : q.1.1.1 0 = q.1.1.2.1 0 - 1 / 2 := q.2.1.2
  show extendZero 1 q.1.1.1 0 < 0
  rw [extendZero_one_zero]
  linarith

/-- The source of the crossing interval, as a bordism on the negative side. -/
def minusPoint : ((minusSub n).toDiagram.obj (rowIndex n 1 ⦋0⦌)) _⦋0⦌ :=
  ⟨_, mem_minusSub_crossing_source n⟩

/-- The map out of the point given by it. -/
def minusPointMap : row n 1 ⦋0⦌ ⟶ (minusSub n).toDiagram :=
  CobordismLow.Slices.elementMap (F := (minusSub n).toDiagram) (minusPoint n)

end CobordismProgram.Retract

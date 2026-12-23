/-
Faces of grids of points.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares

/-!
# Faces of grids

The points of a bisimplicial space at two levels are grids; a map of the second level takes a
face of a grid.

* `FusionFieldTheory.CircleValue.gridFace`: the face.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A face of a grid in the second direction. -/
abbrev gridFace {W : SimplicialObject (SimplicialObject SSet.{0})} {a b c : ℕ} (θ : ⦋c⦌ ⟶ ⦋b⦌)
    (U : ((W _⦋a⦌) _⦋b⦌) _⦋0⦌) : ((W _⦋a⦌) _⦋c⦌) _⦋0⦌ :=
  ((W _⦋a⦌).map θ.op).app (op ⦋0⦌) U

end FusionFieldTheory.CircleValue

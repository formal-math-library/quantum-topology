import Canon.CobordismGeneral.Values.Proofs.Targets.Truncation

/-!
# Edges over an edge as squares in the plane

In three directions the edges of the last two directions over an edge of the first are the squares
of the first two directions at last index zero.  So the short edges on the top of a cap lie in the
plane in which the caps of one dimension less are read.

## Main definitions

* `CobordismGeneral.Values.planeEdge`: such an edge as a square.

## Main results

* `CobordismGeneral.Values.isSymmetricMonoidalComplete_curry_appendLast`: the plane is complete.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismGeneral.Values

/-- The index of an edge of the last two directions at an edge of the first is that of a square of
the first two at last index zero. -/
theorem planeEdgeIndex :
    (fixIndex (.mk 1) 2).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) =
      (Slices.appendLast 2).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 1)) :=
  Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))

variable {Z : Local.Diagram 3}

/-- An edge over an edge of the first direction, as a square in the first two. -/
def planeEdge (e : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1) :
    ((diagramCells (Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  (Z.map (eqToHom planeEdgeIndex)).app (op ⦋0⦌) e

/-- A diagram read with last index zero is complete. -/
theorem isSymmetricMonoidalComplete_curry_appendLast {m : ℕ} {Z : Local.Diagram (m + 1)}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) :
    IsSymmetricMonoidalComplete (Functor.curry.obj (Slices.appendLast m ⋙ Z)) :=
  (curry_appendLast Z).symm ▸ Slices.isSymmetricMonoidalComplete_truncation hZ

end CobordismGeneral.Values

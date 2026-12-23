import Canon.CobordismGeneral.Values.Proofs.Exchange.FibreComplete
import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo

/-!
# The last two of three directions as the edge level of the first

The cells of a diagram on three directions read at an edge of the first direction are those of the
diagram read in its last two.

## Main definitions and results

* `CobordismGeneral.Exchange.sliceIso`: the identification.
* `CobordismGeneral.Exchange.isCompleteSegalSpace_diagramTriple`: complete rows.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Values (fixIndex consIndex cellIndexFunctor_comp_consIndex)

noncomputable section

namespace CobordismGeneral.Exchange

/-- The trisimplicial space of a diagram on three directions at one label. -/
abbrev diagramTriple (Z : Local.Diagram 3) :
    SimplicialObject (SimplicialObject (SimplicialObject SSet.{0})) :=
  tripleCells ((Functor.curry.obj Z).obj (1 : ℕ))

/-- At an edge the indices of the cells are those of the last two directions. -/
theorem cellIndexFunctor_sectR_replace :
    cellIndexFunctor 2 3 ⋙ Prod.sectR ⦋1⦌ _ ⋙ DualPart.replaceFunctor 0 3 =
      cellIndexFunctor 1 2 ⋙ consIndex (.mk 1) 2 :=
  (DualPart.cellIndexFunctor_replaceOne (N := 3) (i := 0) (j := 2) (by omega)).trans
    (cellIndexFunctor_comp_consIndex (i := 1) (by omega)).symm

variable {Z : Local.Diagram 3} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hZ in
/-- The rows of a complete diagram are complete in the last of three directions. -/
theorem isCompleteSegalSpace_diagramTriple (k a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (((diagramTriple Z).obj k).obj a) :=
  DualPart.isCompleteSegalSpace_cellsAt_row (by omega) (by omega) ((hZ.2 (1 : ℕ)).2.2 _) k a

variable (Z) in
/-- The level over an edge is the cells of the last two directions. -/
def sliceIso : (diagramTriple Z).obj (op ⦋1⦌) ≅ diagramCells (fixIndex (.mk 1) 2 ⋙ Z) :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight (NatIso.op (eqToIso cellIndexFunctor_sectR_replace).symm)
      ((Functor.curry.obj Z).obj (1 : ℕ))))

end CobordismGeneral.Exchange

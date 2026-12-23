import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Lifting
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Slice
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts

/-!
# Fibres over two objects, read in the last two directions

Forgetting the paths, the fibre over two objects of the first of three directions maps to the
cells of the last two.

## Main definitions and results

* `CobordismGeneral.Exchange.forgetEdge`: the map to the cells of the last two directions.
* `CobordismGeneral.Exchange.isTripleSegal_diagramTriple`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open CobordismLow.DimensionTwo.DualPart
open SSet.modelCategoryQuillen
open CobordismGeneral.Values (fixIndex)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {Z : Local.Diagram 3}

/-- The fibre over two objects, without the paths, read in the last two directions. -/
def forgetEdge (x y : Objects (diagramTriple Z)) :
    (chainFibre (diagramTriple Z)).obj (edgeShape x y) ⟶
      diagramCells (fixIndex (.mk 1) 2 ⋙ Z) :=
  chainForget (edgeShape x y) ≫ (sliceIso Z).hom

variable (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hZ in
/-- The trisimplicial space of a complete diagram is Segal in its three directions. -/
theorem isTripleSegal_diagramTriple : IsTripleSegal (diagramTriple Z) :=
  isTripleSegal_tripleCells (hZ.2 (1 : ℕ)).1.1

end CobordismGeneral.Exchange

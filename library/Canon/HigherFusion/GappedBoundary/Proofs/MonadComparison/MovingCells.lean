import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CellWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerEdges
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading

/-!
# Moving cells

Cells that exhibit, at a witness and a step of the right module, the values of one module as
those of another followed by an arrow, and the action of a module read in the homotopy
bicategory.

## Main definitions

* `HigherFusion.MovingCells`: the cells.
* `HigherFusion.readAct`: the action read in the homotopy bicategory.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading
open HigherFusion.SplitColimits (readIso₃)
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Cells that move the values of `μ` at a witness `W` and a step `w` to those of `ν` along an
arrow from `z` to `s`: a cell of first index `3` on the witness and a cell of index `(2, 1, 0)`
on the step, whose last sides are the arrow. -/
structure MovingCells (μ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (W : rightModuleCells₂.obj (op (biIndex 2 0))) (w : rightModuleCells₂.obj (op (biIndex 1 1)))
    (z s : X.Obj) where
  /-- The cell on the witness. -/
  triple : ((X.curry _⦋3⦌).obj (op (arrowIndex 0))) _⦋0⦌
  /-- The cell on the step. -/
  square : ((X.curry _⦋2⦌).obj (oneIndex 1)) _⦋0⦌
  /-- The arrow along which the values move. -/
  arrow : (X.curry _⦋1⦌).Obj
  cellEnd_arrow : ∀ j, cellEnd X (a := 1) (K := op (zeroIndex 2)) j arrow =
    objVertex X (![z, s] j) (op (zeroIndex 2))
  triple₃ : ((X.curry.δ (3 : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌) triple = cubeValue μ W
  triple₂ : ((X.curry.δ (2 : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌) triple = cubeValue ν W
  square₂ : ((X.curry.δ (2 : Fin 3)).app (oneIndex 1)).app (op ⦋0⦌) square = cubeValue μ w
  square₁ : ((X.curry.δ (1 : Fin 3)).app (oneIndex 1)).app (op ⦋0⦌) square = cubeValue ν w
  square₀ : ((X.curry.δ (0 : Fin 3)).app (oneIndex 1)).app (op ⦋0⦌) square =
    ((X.curry _⦋1⦌).map (toZero (oneIndex 1).unop).op).app (op ⦋0⦌) arrow
  /-- The rows of the step are the faces `1` and `0` of the cell on the witness. -/
  row : ∀ r : Fin 2, rowEnd (X.curry _⦋2⦌) r square =
    ((X.curry _⦋2⦌).map (fromZero (arrowIndex 0)).op).app (op ⦋0⦌)
      (((X.curry.δ (r.rev.castLE (by decide) : Fin 4)).app (op (arrowIndex 0))).app (op ⦋0⦌)
        triple)

/-- The action at a witness, read in the homotopy bicategory. -/
abbrev readAct (hX : IsCompleteNFoldSegal X) {u z : X.Obj} {p : (X.compSpace u u z).Obj}
    {t : (X.homSpace u u).Obj} {l tl : (X.homSpace u z).Obj}
    (pa : objMap (X.compFirst u u z) p = t) (pb : objMap (X.compSecond u u z) p = l)
    (pd : objMap (X.compComposite u u z) p = tl) (θ : hoCat.mk tl ⟶ hoCat.mk l) :
    (readHom hX (𝟙 X) u u).obj (hoCat.mk t) ≫ (readHom hX (𝟙 X) u z).obj (hoCat.mk l) ⟶
      (readHom hX (𝟙 X) u z).obj (hoCat.mk l) :=
  (readIso₃ hX p pa pb pd).inv ≫ (readHom hX (𝟙 X) u z).map θ

end HigherFusion

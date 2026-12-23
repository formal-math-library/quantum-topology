/-
The arrows and witnesses of a strict adjunction in the target, with constant paths.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictPoints

/-!
# The points of a strict adjunction

A map out of the walking adjunction `l ⊣ g` gives the arrows `l`, `g`, their letter `T = g l` and
the word `W = T g` as points with constant paths between any named ends equal to its objects,
together with the witnesses of the two composites.

## Main definitions

* `HigherFusion.SplitColimits.leftArrow`, `rightArrow`, `letterArrow`, `wordArrow`.
* `HigherFusion.SplitColimits.letterWitness`, `HigherFusion.SplitColimits.wordWitness`.

## Main results

* `HigherFusion.SplitColimits.compComposite_triWitness` and the other two sides.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell triCell)

variable {X : NUpleSimplicialSpace.{0} 3} (a : adjunctionShape ⟶ X) {u z : X.Obj}

/-- The ends of a segment of the string of letters. -/
theorem cellEnd_segCell (i j : Fin 5) (h : i ≤ j) (e : Fin 2) :
    cellEnd adjunctionShape e (segCell i j h) =
      objVertex adjunctionShape (![one, two, one, two, one] (![i, j] e)) (op (zeroIndex 2)) := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  revert h
  fin_cases i <;> fin_cases j <;> intro h <;>
    first
      | exact absurd h (by decide)
      | (fin_cases e <;>
          exact FreeAdjunctionCell.ext_of_forall (by decide +revert) (by decide +revert)
            (by decide +revert))

/-- The vertices of a triangle of the string of letters. -/
theorem cellEnd_triCell (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) (e : Fin 3) :
    cellEnd adjunctionShape e (triCell i j k h h') =
      objVertex adjunctionShape (![one, two, one, two, one] (![i, j, k] e))
        (op (zeroIndex 2)) := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  revert h h'
  fin_cases i <;> fin_cases j <;> fin_cases k <;> intro h h' <;>
    first
      | exact absurd h (by decide)
      | exact absurd h' (by decide)
      | (fin_cases e <;>
          exact FreeAdjunctionCell.ext_of_forall (by decide +revert) (by decide +revert)
            (by decide +revert))

/-- A segment between named ends. -/
def segArrow (i j : Fin 5) (h : i ≤ j) {p q : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q) : (X.homSpace p q).Obj :=
  arrowAt (imageCell a (segCell i j h)) fun e =>
    (cellEnd_imageCell a e (cellEnd_segCell i j h e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))

/-- A triangle between named vertices. -/
def triWitness (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) {p q r : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q)
    (hr : objMap a (![one, two, one, two, one] k) = r) : (X.compSpace p q r).Obj :=
  witnessAt (imageCell a (triCell i j k h h')) fun e =>
    (cellEnd_imageCell a e (cellEnd_triCell i j k h h' e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))

/-- The first side of a triangle. -/
theorem compFirst_triWitness (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) {p q r : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q)
    (hr : objMap a (![one, two, one, two, one] k) = r) :
    objMap (X.compFirst p q r) (triWitness a i j k h h' hp hq hr) = segArrow a i j h hp hq :=
  (compFirst_witnessAt _ _).trans (arrowAt_congr ((map_imageCell a _ _).trans
    (congrArg (imageCell a) (by fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact FreeAdjunctionCell.ext_of_forall (by decide +revert) (by decide +revert)
            (by decide +revert)))) _ _)

/-- The second side of a triangle. -/
theorem compSecond_triWitness (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) {p q r : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q)
    (hr : objMap a (![one, two, one, two, one] k) = r) :
    objMap (X.compSecond p q r) (triWitness a i j k h h' hp hq hr) = segArrow a j k h' hq hr :=
  (compSecond_witnessAt _ _).trans (arrowAt_congr ((map_imageCell a _ _).trans
    (congrArg (imageCell a) (by fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact FreeAdjunctionCell.ext_of_forall (by decide +revert) (by decide +revert)
            (by decide +revert)))) _ _)

/-- The long side of a triangle. -/
theorem compComposite_triWitness (i j k : Fin 5) (h : i ≤ j) (h' : j ≤ k) {p q r : X.Obj}
    (hp : objMap a (![one, two, one, two, one] i) = p)
    (hq : objMap a (![one, two, one, two, one] j) = q)
    (hr : objMap a (![one, two, one, two, one] k) = r) :
    objMap (X.compComposite p q r) (triWitness a i j k h h' hp hq hr) =
      segArrow a i k (h.trans h') hp hr :=
  (compComposite_witnessAt _ _).trans (arrowAt_congr ((map_imageCell a _ _).trans
    (congrArg (imageCell a) (by fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact FreeAdjunctionCell.ext_of_forall (by decide +revert) (by decide +revert)
            (by decide +revert)))) _ _)

variable (hu : objMap a one = u) (hz : objMap a two = z)

/-- The left adjoint. -/
abbrev leftArrow : (X.homSpace u z).Obj :=
  segArrow a 0 1 (by decide) hu hz

/-- The right adjoint. -/
abbrev rightArrow : (X.homSpace z u).Obj :=
  segArrow a 1 2 (by decide) hz hu

/-- The letter of the monad. -/
abbrev letterArrow : (X.homSpace u u).Obj :=
  segArrow a 0 2 (by decide) hu hu

/-- The right adjoint followed by the letter. -/
abbrev wordArrow : (X.homSpace z u).Obj :=
  segArrow a 1 4 (by decide) hz hu

/-- The witness of the letter. -/
abbrev letterWitness : (X.compSpace u z u).Obj :=
  triWitness a 0 1 2 (by decide) (by decide) hu hz hu

/-- The witness of the word. -/
abbrev wordWitness : (X.compSpace z u u).Obj :=
  triWitness a 1 2 4 (by decide) (by decide) hz hu hu

end HigherFusion.SplitColimits

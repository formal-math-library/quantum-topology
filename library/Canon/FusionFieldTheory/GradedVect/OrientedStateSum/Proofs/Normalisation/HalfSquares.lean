/-
The squares of lines over the values of a theory at cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelArrowLines

/-!
# The squares of the lines of a theory

A line in the target over the image of the line of a cell under a strictified theory has, up to
paths, the value of the theory at the cell as its cell, because the resolution of the target is an
equivalence on every level.  So the square of such a line of length one is that value.

## Main results

* `FusionFieldTheory.Normalisation.π₀_mk_unitLineCell_of_strictify`: **its cell.**
* `FusionFieldTheory.Normalisation.π₀_mk_lineSquare_of_strictify`: **its square.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.CosliceTwo (lineLevel lengthCells lineCell gammaUnit gammaLinesMap)
open FusionFieldTheory.Handles (unitLineCell lineSquare)

noncomputable section

namespace FusionFieldTheory.Normalisation

variable {P A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (T : (symmMonoidalFun P A).Obj)

/-- A map of lines keeps the cells. -/
theorem unitLineCell_gammaLinesMap {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (φ : A ⟶ A') {a : SimplexCategory}
    (y : ((relHom (gammaUnit A)).obj (op (lineLevel a))) _⦋0⦌) :
    unitLineCell (C := A') (m := 1) ((gammaLinesMap φ (op (lineLevel a))).app (op ⦋0⦌) y) =
      ((φ.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel a)))).app (op ⦋0⦌)
        (unitLineCell (C := A) (m := 1) y) := by
  have h : gammaLinesMap φ (op (lineLevel a)) ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ (φ.app ((1 : ℕ) : SegalGamma)).app
        (op (loopIndex 1 (n := 1) (lineLevel a))) := by
    dsimp only [gammaLinesMap, relHomMap, hoPullbackFunctor.map]
    exact hoPullback.map_fst _ _ _ _ _
  exact congrArg (fun t : (relHom (gammaUnit A)).obj (op (lineLevel a)) ⟶
    (A'.obj (1 : ℕ)).obj (op (loopIndex 1 (n := 1) (lineLevel a))) => t.app (op ⦋0⦌) y) h

/-- **The cell of a line over a value.** -/
theorem π₀_mk_unitLineCell_of_strictify {a : SimplexCategory} (q : (lengthCells P a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel a) q)
    (y : ((relHom (gammaUnit A)).obj (op (lineLevel a))) _⦋0⦌)
    (hy : SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.resolutionUnit A)
        (op (lineLevel a))).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))).app (op ⦋0⦌)
        (lineCell P q h))) :
    SSet.π₀.mk (unitLineCell (C := A) (m := 1) y) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt A (op (loopIndex 1 (n := 1) (lineLevel a))) q).app
        (op ⦋0⦌) T) := by
  let K : (Fin (0 + 2) → SimplexCategory)ᵒᵖ := op (loopIndex 1 (n := 1) (lineLevel a))
  refine (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A
    (1 : ℕ) K).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine Eq.trans ?_ (symmMonoidalFun.π₀_mk_strictify T (1 : ℕ) K q)
  refine Eq.trans (congrArg SSet.π₀.mk (unitLineCell_gammaLinesMap _ y).symm) ?_
  refine (Bridge.π₀_mk_app_eq (hoPullback.fst _ _) hy).trans (congrArg SSet.π₀.mk ?_)
  refine (unitLineCell_gammaLinesMap (symmMonoidalFun.strictify T) _).trans ?_
  exact congrArg
    (((((symmMonoidalFun.strictify T).app (1 : ℕ)).app K).app (op ⦋0⦌)) :)
    (hoPullback.fst_app_vertex _ _ (h.ends_app_eq_tensorHom _))

/-- **The square of a line over a value.** A line of length one in the target over the image of
the line of a cell has the value of the theory at the cell as its square. -/
theorem π₀_mk_lineSquare_of_strictify (q : (lengthCells P ⦋1⦌) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) P (lineLevel ⦋1⦌) q)
    (y : ((relHom (gammaUnit A)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
    (hy : SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.resolutionUnit A)
        (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel ⦋1⦌))).app (op ⦋0⦌)
        (lineCell P q h))) :
    SSet.π₀.mk (lineSquare (C := A) (m := 1) y) =
      SSet.π₀.mk (((Dualizable.placeInv (A.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌))) q).app
          (op ⦋0⦌) T)) :=
  Bridge.π₀_mk_app_eq _ (π₀_mk_unitLineCell_of_strictify T q h y hy)

end FusionFieldTheory.Normalisation

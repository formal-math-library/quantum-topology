import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Parts
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Tensor

/-!
# Horizontal edges of the undercategory and of the strict line

An edge of the undercategory is horizontal when its vertical side is invertible. An edge of the
strict line of the two-level lax coslice is horizontal when its part in the undercategory over
the grid is: the cell of its triangle is then invertible.

## Main definitions

* `FusionFieldTheory.CosliceTwo.chainProj`, `IsHorizontalEdge`: in an undercategory.
* `FusionFieldTheory.CosliceTwo.IsHorizontalLine`: in the strict line of the levels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : ℕ)

/-- The projection of the undercategory to the base, along the chains. -/
abbrev chainProj : Codiagonal.total (Codiagonal.decalage C) r ⟶
    Codiagonal.total (Codiagonal.constantColumns (Codiagonal.rowCells C)) r :=
  Functor.whiskerLeft Codiagonal.lineFunctor.op ((Codiagonal.proj C).app (r : SegalGamma))

/-- An edge of the undercategory whose vertical side is invertible. -/
def IsHorizontalEdge (e : ((Codiagonal.total (Codiagonal.decalage C) r) _⦋1⦌) _⦋0⦌) : Prop :=
  IsInvertible (Codiagonal.vertical (Codiagonal.decalage C) r)
    ((Codiagonal.verEdge (Codiagonal.decalage C) r).app (op ⦋0⦌) e)

variable {C} {r}

/-- The projection commutes with the faces. -/
theorem δ_chainProj {n : ℕ} (i : Fin (n + 2)) :
    (Codiagonal.total (Codiagonal.decalage C) r).δ i ≫ (chainProj C r).app (op ⦋n⦌) =
      (chainProj C r).app (op ⦋n + 1⦌) ≫
        (Codiagonal.total (Codiagonal.constantColumns (Codiagonal.rowCells C)) r).δ i :=
  (chainProj C r).naturality (SimplexCategory.δ i).op

variable (Z : Canon.GammaSpace.{0} 3) (r : ℕ)

/-- The undercategory part of a level, at a grid. -/
def underAt (n : SimplexCategory) (q : Fin 2 → SimplexCategory) :
    (((levels Z).obj (op n)).obj (r : SegalGamma)).obj (op q) ⟶
      (Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj (op q))) r).obj (op n) :=
  (((toUnder Z).app (op n)).app (r : SegalGamma)).app (op q) ≫
    𝟙 ((Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj (op q))) r).obj (op n))

/-- A level of a line, as a level of the family. -/
def lineAt (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : SegalGamma)
    (i : Fin 2) (n m : SimplexCategory) : ((lineCells T r i).obj (op n)).obj (op m) ⟶
      ((T.obj (op n)).obj r).obj (op ((sliceFunctor i (zeroIndex 2)).obj m)) :=
  𝟙 (((T.obj (op n)).obj r).obj (op ((sliceFunctor i (zeroIndex 2)).obj m)))

/-- An edge of a line, as a point of the family. -/
def lineEdge (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : SegalGamma)
    (i : Fin 2) (e : levelPoint (lineCells T r i) 1) :
    (((T.obj (op ⦋1⦌)).obj r).obj (op ((sliceFunctor i (zeroIndex 2)).obj ⦋0⦌))) _⦋0⦌ :=
  (lineAt T r i ⦋1⦌ ⦋0⦌).app (op ⦋0⦌) e

/-- The undercategory part of an edge at a grid. -/
def underEdge (q : Fin 2 → SimplexCategory)
    (x : ((((levels Z).obj (op ⦋1⦌)).obj (r : SegalGamma)).obj (op q)) _⦋0⦌) :
    ((Codiagonal.total (Codiagonal.decalage ((gridPower Z).obj (op q))) r) _⦋1⦌) _⦋0⦌ :=
  (underAt Z r ⦋1⦌ q).app (op ⦋0⦌) x

/-- An edge of the strict line with invertible vertical side in the undercategory. -/
def IsHorizontalLine (e : levelPoint (lineCells (levels Z) (r : SegalGamma) 1) 1) : Prop :=
  IsHorizontalEdge ((gridPower Z).obj (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj ⦋0⦌))) r
    (underEdge Z r _ (lineEdge (levels Z) (r : SegalGamma) 1 e))

end FusionFieldTheory.CosliceTwo

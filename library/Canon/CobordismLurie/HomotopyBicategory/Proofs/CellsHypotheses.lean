import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreRows
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints

/-!
# The cells of 1- and 2-morphisms: hypotheses and relabellings

The points of the bisimplicial space of 1-morphisms and 2-morphisms of an (n+2)-uple simplicial
space are those of the levels `(a, 0, …, 0)`. For an n-fold Segal space its rows and columns are
Segal spaces, and its rows are complete when the space is.

## Main definitions and results

* `CobordismLurie.HomotopyBicategory.cellsPointIso`: the points of a row of the cells as the
  points of the first direction.
* `CobordismLurie.HomotopyBicategory.cellMark_bijective`: every mark is that of exactly one object.
* `CobordismLurie.HomotopyBicategory.arrowPoint`, `arrowPoint_point`: the point of the cells under
  an object of a space of arrows.
* `CobordismLurie.HomotopyBicategory.isSegalSpace_cellsOne_row`, `isSegalSpace_cellsOne_column`,
  `isCompleteSegalSpace_cellsOne_row`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismLurie.HomotopyBicategory

variable {n : ℕ}

/-- The index of the cells at a pair of points, as the index of an object. -/
def cellIndexPointIso (n : ℕ) (a : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, ⦋0⦌) ≅ (consFunctor (n + 1)).obj (a, zeroIndex (n + 1)) :=
  Pi.isoMk fun i =>
    Fin.cases (Iso.refl a) (fun j => Fin.cases (Iso.refl ⦋0⦌) (fun _ => Iso.refl ⦋0⦌) j) i

variable (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The points of a row of the cells as the points of the first direction. -/
def cellsPointIso (a : SimplexCategory) :
    ((X.cells 1).obj (op a)).obj (op ⦋0⦌) ≅ X.zeroSlice.obj (op a) :=
  X.mapIso (cellIndexPointIso n a).symm.op

/-- Every mark is the mark of exactly one object. -/
theorem cellMark_bijective : Function.Bijective (cellMark X) := by
  have : ∀ i, IsIso (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) i) := fun i => by
    induction i using Fin.cases with
    | zero => exact ⟨𝟙 ⦋0⦌, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
        Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
    | succ j =>
      induction j using Fin.cases <;>
      exact ⟨𝟙 ⦋0⦌, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
        Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
  have : IsIso (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))) :=
    (Pi.isoMk fun i =>
      asIso (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) i)).isIso_hom
  exact ((X.mapIso (asIso (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)))).op).app
    (op ⦋0⦌)).toEquiv.bijective

variable {X}

/-- The 1-morphism of the cells under an object of a space of arrows. -/
def arrowPoint {x y : X.Obj} (f : (X.homSpace x y).Obj) : levelPoint (X.cells 1) 1 :=
  (cellsPointIso X ⦋1⦌).inv.app (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) f)

/-- The 1-morphism under the arrow of an edge with constant paths is the edge. -/
theorem arrowPoint_point {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    arrowPoint (x := x) (y := y) (mapSpace.point X.zeroSlice e hs ht) =
      (cellsPointIso X ⦋1⦌).inv.app (op ⦋0⦌) e :=
  congrArg _ ((SSet.yonedaEquiv_comp _ (hoPullback.fst _ _)).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)))

section Segal

variable (hX : IsNFoldSegal X)
include hX

/-- The rows of the cells of 1-morphisms are Segal spaces. -/
theorem isSegalSpace_cellsOne_row (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((X.cells 1).obj a) :=
  hX.1.isSegalSpace_cells_row (by omega) a

/-- The columns of the cells of 1-morphisms are Segal spaces. -/
theorem isSegalSpace_cellsOne_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (X.cells 1 ⋙ (evaluation _ _).obj b) :=
  hX.1.isSegalSpace_cells_column one_pos (by omega) b

end Segal

section Complete

variable (hX : IsCompleteNFoldSegal X)
include hX

/-- The rows of the cells of 1-morphisms of a complete space are complete. -/
theorem isCompleteSegalSpace_cellsOne_row (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((X.cells 1).obj a) :=
  CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) a

end Complete

end CobordismLurie.HomotopyBicategory

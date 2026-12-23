/-
The 1-cells of arrows along maps and pair spans.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairAdjointCells

/-!
# The 1-cells of arrows along maps and pair spans

The 1-cell of the image of an arrow is the image of its 1-cell. So in a span of witnesses an
arrow between two witnesses has a composite image with adjoints as soon as its two side images
have: composition along a lower cell keeps adjoints of arrows.

* `BraidedDualizability.Reading.mapPoint_cellOfArrow`: naturality.
* `BraidedDualizability.Reading.IsPairSpan.hasAdjointCells_arrow`: adjoints along a third leg.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.Reading

variable {n : ℕ} {X X' : NUpleSimplicialSpace.{v} (n + 2)}

/-- The arrow under the image of an arrow is the image of the arrow under it. -/
theorem homSpaceMap_comp_homSpaceArrow (φ : X ⟶ X') (x y : X.Obj) :
    homSpaceMap φ x y ≫ homSpaceArrow X' (objMap φ x) (objMap φ y) =
      homSpaceArrow X x y ≫ (curryMap φ).app (op ⦋1⦌) := by
  ext1
  ext1 K
  exact homSpaceMap_app_comp_fst φ x y K

/-- The 1-cell of the image of an arrow is the image of its 1-cell. -/
theorem mapPoint_cellOfArrow (φ : X ⟶ X') {x y : X.Obj} (g : (X.homSpace x y).Obj) :
    mapPoint (cellsMap 1 φ) (cellOfArrow g) =
      cellOfArrow (objMap (homSpaceMap φ x y) g) := by
  have h : objMap (homSpaceArrow X' (objMap φ x) (objMap φ y)) (objMap (homSpaceMap φ x y) g) =
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) g) :=
    congrArg (fun t : X.homSpace x y ⟶ X'.curry _⦋1⦌ => objMap t g)
      (homSpaceMap_comp_homSpaceArrow φ x y)
  refine Eq.trans ?_ (congrArg ((X'.map (simplexIndexIso n ⦋1⦌).hom.op).app (op ⦋0⦌)) h).symm
  exact congrArg (fun t : X.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)))) ⟶
      X'.obj (op ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌))) =>
        t.app (op ⦋0⦌) (objMap (homSpaceArrow X x y) g))
    (φ.naturality (simplexIndexIso n ⦋1⦌).hom.op)

variable {P A B C : NUpleSimplicialSpace.{v} (n + 2)} {α : P ⟶ A} {β : P ⟶ B}

/-- If the two side images of an arrow between two witnesses have adjoints, so has its image
under a third leg. -/
theorem IsPairSpan.hasAdjointCells_arrow (h : IsPairSpan α β) (γ : P ⟶ C) {t t' : P.Obj}
    (u : (P.homSpace t t').Obj)
    (hα : HasAdjointCells (A.cells 1) (cellOfArrow (objMap (homSpaceMap α t t') u)))
    (hβ : HasAdjointCells (B.cells 1) (cellOfArrow (objMap (homSpaceMap β t t') u))) :
    HasAdjointCells (C.cells 1) (cellOfArrow (objMap (homSpaceMap γ t t') u)) := by
  rw [← mapPoint_cellOfArrow] at hα hβ ⊢
  exact h.hasAdjointCells_third γ _ hα hβ

end BraidedDualizability.Reading

end

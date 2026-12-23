/-
The cells under strict higher morphisms of a 3-uple simplicial space.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.HigherCat.UnderlyingSegal
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.TensorCat.TC.Presentation

/-!
# Cells of iterated strict morphisms

The comparison `HigherCat.homTo₂` sends strict 2-morphisms to arrows in iterated spaces of
arrows. Forgetting the paths recovers the cells of bidegree `(1, 1)` in which the other part of the library
reads higher morphisms.

* `HigherCat.cellTo₂`: the cells in the two iterated slices, compared;
* `HigherCat.homTo_comp_fst`, `HigherCat.homTo₂_comp_fst`: the comparisons followed by the
  projections that forget the paths.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom sliceMap homι mapHom)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Forgetting the paths of a strict morphism gives its underlying arrow. -/
theorem homTo_comp_fst (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    homTo X x y ≫ homSpaceArrow X x y = homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌) := by
  refine NatTrans.ext (funext fun k => ?_)
  exact hoPullback.lift_fst (homι_sliceIso_ends_app x y k)

/-- A map of strict morphisms is the restriction of the map of all arrows. -/
theorem mapHom_comp_homι {X Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) (x y : X.Obj) :
    mapHom F x y ≫ homι (objMap F x) (objMap F y) = homι x y ≫ sliceMap F (op ⦋1⦌) :=
  rfl

/-- Passing to the spaces of arrows respects composition of maps. -/
theorem curryMap_comp_app {X Y Z : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y) (G : Y ⟶ Z)
    (a : SimplexCategoryᵒᵖ) :
    (curryMap (F ≫ G)).app a = (curryMap F).app a ≫ (curryMap G).app a :=
  rfl

/-- A strict morphism, carried by a map, with the paths forgotten and carried by a second map,
is its underlying arrow carried by the composite. -/
theorem homToMap_comp_fst {X Y V : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y)
    (G : Y ⟶ V) {K : X ⟶ V} (h : F ≫ G = K) (x y : X.Obj) :
    homToMap F x y ≫
        homSpaceArrow Y (objMap F x) (objMap F y) ≫ (curryMap G).app (op ⦋1⦌) =
      homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌) ≫ (curryMap K).app (op ⦋1⦌) := by
  subst h
  refine (congrArg (· ≫ _) (mapHom_comp_homTo F x y).symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).trans ((congrArg (mapHom F x y ≫ ·) (homTo_comp_fst Y _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (mapHom_comp_homι F x y))))))).trans ?_
  refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (congrArg (homι x y ≫ ·) ?_)
  rw [curryMap_comp_app, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (sliceMap_comp_sliceIso F _)

/-- The comparison of slices moves the first of two composed maps to the slices. -/
theorem sliceIso_comp_curryMap {X Y Z : NUpleSimplicialSpace.{u} (n + 1)} (P : X ⟶ Y)
    (R : Y ⟶ Z) (a : SimplexCategoryᵒᵖ) :
    (sliceIso X).hom.app a ≫ (curryMap (P ≫ R)).app a =
      sliceMap P a ≫ (sliceIso Y).hom.app a ≫ (curryMap R).app a := by
  rw [curryMap_comp_app, ← Category.assoc, ← sliceMap_comp_sliceIso, Category.assoc]

variable (X : NUpleSimplicialSpace.{u} 3)

/-- The spaces of cells of bidegree `(1, 1)` in the other part of the library's slices. -/
abbrev cells₂ : NUpleSimplicialSpace.{u} 1 :=
  (Canon.MultiSimplicialSpace.slice ((Canon.MultiSimplicialSpace.slice X).obj (op ⦋1⦌))).obj
    (op ⦋1⦌)

/-- Cells of bidegree `(1, 1)` in the two iterated slices correspond. -/
noncomputable def cellTo₂ : cells₂ X ⟶ (X.curry.obj (op ⦋1⦌)).curry.obj (op ⦋1⦌) :=
  (sliceIso _).hom.app (op ⦋1⦌) ≫ (curryMap ((sliceIso X).hom.app (op ⦋1⦌))).app (op ⦋1⦌)

variable {X}

/-- The correspondence of cells of bidegree `(1, 1)` is natural. -/
theorem sliceMap_comp_cellTo₂ {Y : NUpleSimplicialSpace.{u} 3} (F : X ⟶ Y) :
    sliceMap (sliceMap F (op ⦋1⦌)) (op ⦋1⦌) ≫ cellTo₂ Y =
      cellTo₂ X ≫ (curryMap ((curryMap F).app (op ⦋1⦌))).app (op ⦋1⦌) := by
  rw [cellTo₂, cellTo₂, ← Category.assoc, sliceMap_comp_sliceIso, Category.assoc,
    ← curryMap_comp_app, sliceMap_comp_sliceIso, curryMap_comp_app, Category.assoc]

variable (X)

/-- Forgetting all paths of a strict 2-morphism gives its cell of bidegree `(1, 1)`. -/
theorem homTo₂_comp_fst {a b : X.Obj} (f g : (Hom a b).Object) :
    homTo₂ X f g ≫ doubleArrowMap X (objMap (homTo X a b) f) (objMap (homTo X a b) g) =
      homι f g ≫ sliceMap (homι a b) (op ⦋1⦌) ≫ cellTo₂ X :=
  (homToMap_comp_fst (homTo X a b) (homSpaceArrow X a b) (homTo_comp_fst X a b) f g).trans
    (congrArg (homι f g ≫ ·)
      (sliceIso_comp_curryMap (homι a b) ((sliceIso X).hom.app (op ⦋1⦌)) _))

end HigherCat

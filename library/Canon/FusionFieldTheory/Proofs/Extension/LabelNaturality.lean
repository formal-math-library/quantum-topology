/-
Edges and arrows of labels under maps of targets.
-/
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Extension.PartArrows

/-!
# Edges and arrows of labels under maps of targets

A map of spaces commutes with fixing the last index, so with the edges of 1-morphisms and the
arrows of 2-morphisms read there. Under a map of targets marks, edges and arrows of labels in the
truncation go to those of the images.

## Main results

* `FusionFieldTheory.Extension.whiskerLeft_homSpaceMap_comp_homSpaceAppend`: arrows with the last
  index fixed.
* `FusionFieldTheory.Extension.mapPoint_labelMark_map`, `mapPoint_labelEdge_map`: marks and edges.
* `FusionFieldTheory.Extension.labelArrow_appendObj_map`: **arrows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Extension

/-- A map carries an object read at a last index to its image read there. -/
theorem objMap_appendObj_map (q : SimplexCategory) {n : ℕ}
    {A B : NUpleSimplicialSpace.{0} (n + 1)} (G : A ⟶ B) (a : A.Obj) :
    objMap (Functor.whiskerLeft (appendIndex (n := n) q).op G) (appendObj q A a) =
      appendObj q B (objMap G a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (G.naturality (toZero ((appendIndex q).obj (zeroIndex n))).op) (op ⦋0⦌)) a

section Spaces

variable {n : ℕ} {M M' : NUpleSimplicialSpace.{0} (n + 2)} (F : M ⟶ M') (q : SimplexCategory)
  (x y : M.Obj)

/-- Maps of targets commute with reading spaces of arrows at a last index. -/
theorem whiskerLeft_homSpaceMap_comp_homSpaceAppend :
    Functor.whiskerLeft (appendIndex (n := n) q).op (homSpaceMap F x y) ≫
        homSpaceAppend q M' (objMap F x) (objMap F y) =
      homSpaceAppend q M x y ≫
        homSpaceMapOfEq (Functor.whiskerLeft (appendIndex (n := n + 1) q).op F)
          (objMap_appendObj_map q F x) (objMap_appendObj_map q F y) := by
  have key : ∀ (a : SimplexCategoryᵒᵖ) k,
      ((curryMap F).app a).app ((appendIndex (n := n) q).op.obj k) ≫ (appendCurry q M' a).app k =
        (appendCurry q M a).app k ≫
          ((curryMap (Functor.whiskerLeft (appendIndex (n := n + 1) q).op F)).app a).app k :=
    fun a k ↦ (F.naturality _).symm
  refine NatTrans.ext (funext fun k => ?_)
  show (homSpaceMap F x y).app _ ≫ (homSpaceAppend q M' _ _).app k =
    (homSpaceAppend q M x y).app k ≫ (homSpaceMapOfEq _ _ _).app k
  dsimp only [homSpaceAppend, homSpaceMap, homSpaceMapOfEq, homSpace, hoPullbackFunctor,
    hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ (key _ k) ?_ ?_
  · rfl
  · refine (MonoidalCategory.tensorHom_comp_tensorHom ..).trans
      (Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom ..).symm)
    exact congrArg (fun t => t ⊗ₘ t) (key _ k)

/-- The point of an arrow with the last index fixed goes to that of its image. -/
theorem objMap_homSpaceAppend_map (P : (M.homSpace x y).Obj) :
    objMap (homSpaceAppend q M' (objMap F x) (objMap F y))
        (appendObj q _ (objMap (homSpaceMap F x y) P)) =
      objMap (homSpaceMapOfEq (Functor.whiskerLeft (appendIndex (n := n + 1) q).op F)
          (objMap_appendObj_map q F x) (objMap_appendObj_map q F y))
        (objMap (homSpaceAppend q M x y) (appendObj q _ P)) := by
  rw [← objMap_appendObj_map q (homSpaceMap F x y) P]
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
    ((congrArg (fun t => objMap t (appendObj q _ P))
      (whiskerLeft_homSpaceMap_comp_homSpaceAppend F q x y)).trans
        (NatTrans.comp_app_apply _ _ _ _))

end Spaces

/-- The arrow of a point with the last index fixed, carried into any target, is natural in the
space and the target. -/
theorem map_zeroArrow_homSpaceAppend_map {Y Y' : NUpleSimplicialSpace.{0} 2} (F : Y ⟶ Y')
    (q : SimplexCategory) (a b : Y.Obj) (P : (Y.homSpace a b).Obj)
    {C C' : SimplicialObject SSet.{0}}
    (p : zeroSlice (n := 0) ((appendIndex (n := 1) q).op ⋙ Y : NUpleSimplicialSpace.{0} 1) ⟶ C)
    (p' :
      zeroSlice (n := 0) ((appendIndex (n := 1) q).op ⋙ Y' : NUpleSimplicialSpace.{0} 1) ⟶ C')
    (g : C ⟶ C')
    (w : levelsMap (Functor.whiskerLeft (appendIndex (n := 1) q).op F) ≫ p' = p ≫ g) :
    ((zeroArrow (objMap (homSpaceAppend (n := 0) q Y a b) (appendObj q _ P))).map p).map g =
      (zeroArrow (objMap (homSpaceAppend (n := 0) q Y' (objMap F a) (objMap F b))
        (appendObj q _ (objMap (homSpaceMap F a b) P)))).map p' :=
  ((HoArrow.map_map _ _ _).trans
    ((congrArg (fun t => HoArrow.map t _) w.symm).trans (HoArrow.map_map _ _ _).symm)).trans
      (congrArg (HoArrow.map p') ((congrArg zeroArrow
        (objMap_homSpaceAppend_map (n := 0) F q a b P)).trans (zeroArrow_objMap_ofEq _ _ _ _)).symm)

/-- A composite of maps of bisimplicial sets is applied factor by factor. -/
theorem app_app_comp_apply {P Q R : SimplicialObject SSet.{0}} (f : P ⟶ Q) (g : Q ⟶ R)
    (z : (P.obj (op ⦋0⦌)).obj (op ⦋0⦌)) :
    ((f ≫ g).app (op ⦋0⦌)).app (op ⦋0⦌) z =
      (g.app (op ⦋0⦌)).app (op ⦋0⦌) ((f.app (op ⦋0⦌)).app (op ⦋0⦌) z) :=
  rfl

section Cells

/-- A square of spaces followed by a square of their levels is a square of levels. -/
theorem levelsMap_comp_square {A A' B B' : NUpleSimplicialSpace.{0} 1} {W : A ⟶ A'} {i : A ⟶ B}
    {i' : A' ⟶ B'} {V : B ⟶ B'} (e : W ≫ i' = i ≫ V) {C C' : SimplicialObject SSet.{0}}
    {p : zeroSlice (n := 0) B ⟶ C} {p' : zeroSlice (n := 0) B' ⟶ C'} {g : C ⟶ C'}
    (h : ∀ l, (levelsMap V).app l ≫ p'.app l = p.app l ≫ g.app l) :
    levelsMap W ≫ levelsMap i' ≫ p' = (levelsMap i ≫ p) ≫ g := by
  refine NatTrans.ext (funext fun l ↦ ?_)
  simp only [NatTrans.comp_app, Category.assoc]
  rw [← h l, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (congrArg (fun t => (levelsMap t).app l) e)

variable {M M' : NUpleSimplicialSpace.{0} 3} (F : M ⟶ M') (q : SimplexCategory) (x y : M.Obj)

/-- Maps of targets commute with the pins of cells. -/
theorem levelsMap_comp_cellPins :
    levelsMap (Functor.whiskerLeft (appendIndex (n := 1) q).op (homSpaceMap F x y)) ≫
        cellPins q (objMap F x) (objMap F y) =
      cellPins q x y ≫ (Bridge.pinnedMap (Bridge.cellsMap 1
        (Functor.whiskerLeft (appendIndex (n := 2) q).op F))).app (op ⦋1⦌) :=
  levelsMap_comp_square (whiskerLeft_homSpaceMap_comp_homSpaceAppend F q x y)
    (fun l => levelsMap_app_comp_pairPins (Functor.whiskerLeft (appendIndex (n := 2) q).op F)
      (objMap_appendObj_map q F x) (objMap_appendObj_map q F y) l)

/-- The edge of a 1-morphism goes to that of its image. -/
theorem mapPoint_cellEnd_map (a : (M.homSpace x y).Obj) :
    mapPoint (Bridge.pinnedMap (Bridge.cellsMap 1
        (Functor.whiskerLeft (appendIndex (n := 2) q).op F))) (cellEnd q x y a) =
      cellEnd q (objMap F x) (objMap F y) (objMap (homSpaceMap F x y) a) := by
  refine (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
    (NUpleSimplicialSpace.objZero (n := 0)
      ((appendIndex (n := 1) q).op ⋙ M.homSpace x y : NUpleSimplicialSpace.{0} 1)
      (appendObj q (M.homSpace x y) a))) (levelsMap_comp_cellPins F q x y)).symm.trans ?_
  refine (app_app_comp_apply _ _ _).trans ?_
  exact congrArg (((cellPins q (objMap F x) (objMap F y)).app (op ⦋0⦌)).app (op ⦋0⦌))
    ((zeroSlice_objZero_map _ _).trans
      (congrArg _ (objMap_appendObj_map q (homSpaceMap F x y) a)))

/-- The arrow of a 2-morphism goes to that of its image. -/
theorem cellArrow_appendObj_map {a b : (M.homSpace x y).Obj}
    (P : ((M.homSpace x y).homSpace a b).Obj) :
    (cellArrow q a b (appendObj q _ P)).map ((Bridge.pinnedMap (Bridge.cellsMap 1
        (Functor.whiskerLeft (appendIndex (n := 2) q).op F))).app (op ⦋1⦌)) =
      cellArrow q (objMap (homSpaceMap F x y) a) (objMap (homSpaceMap F x y) b)
        (appendObj q _ (objMap (homSpaceMap (homSpaceMap F x y) a b) P)) := by
  exact map_zeroArrow_homSpaceAppend_map (homSpaceMap F x y) q a b P
    (cellPins q x y) (cellPins q (objMap F x) (objMap F y)) _ (levelsMap_comp_cellPins F q x y)

end Cells

section Labels

variable {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (φ : D ⟶ D')

/-- The identification with the truncation is natural. -/
theorem truncMap_naturality :
    Functor.whiskerLeft (appendIndex (n := 2) ⦋0⦌).op (φ.app oneLabel) ≫ truncMap D' =
      truncMap D ≫ (Functor.whiskerRight φ (truncation 2 1)).app oneLabel :=
  congrArg (fun t => t.app oneLabel) (Dualizable.fixLast_map_zero (ι := φ))

variable {x y : (D.obj oneLabel).Obj} {x' y' : (D'.obj oneLabel).Obj}
  (hx : objMap (φ.app oneLabel) x = x') (hy : objMap (φ.app oneLabel) y = y')

include hx in
/-- **The mark of an object goes to that of its image.** -/
theorem mapPoint_labelMark_map :
    mapPoint (Bridge.cellsMap 1 ((Functor.whiskerRight φ (truncation 2 1)).app oneLabel))
        (labelMark x) = labelMark x' := by
  subst hx
  have h : ∀ {A B C : NUpleSimplicialSpace.{0} 2} (f : A ⟶ B) (g : B ⟶ C)
      (e : levelPoint (A.cells 1) 0), mapPoint (Bridge.cellsMap 1 g)
        (mapPoint (Bridge.cellsMap 1 f) e) = mapPoint (Bridge.cellsMap 1 (f ≫ g)) e :=
    fun f g e => (mapPoint_comp _ _ e).symm
  rw [labelMark, labelMark, ← objMap_appendObj_map, ← mapPoint_objMark, h, h, truncMap_naturality]

/-- **Edges of labels go to those of their images.** -/
theorem mapPoint_labelEdge_map {a : ((D.obj oneLabel).homSpace x y).Obj}
    {a' : ((D'.obj oneLabel).homSpace x' y').Obj}
    (ha : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) a = a') :
    mapPoint (targetCellsMap (Functor.whiskerRight φ (truncation 2 1))) (labelEdge D a) =
      labelEdge D' a' := by
  subst hx hy ha
  rw [homSpaceMapOfEq_rfl, labelEdge, labelEdge, ← mapPoint_cellEnd_map,
    ← mapPoint_pinnedMap_cellsMap_comp, ← mapPoint_pinnedMap_cellsMap_comp, truncMap_naturality]

/-- **Arrows of labels go to those of their images.** -/
theorem labelArrow_appendObj_map {a b : ((D.obj oneLabel).homSpace x y).Obj}
    {a' b' : ((D'.obj oneLabel).homSpace x' y').Obj}
    (ha : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) a = a')
    (hb : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) b = b')
    (P : (((D.obj oneLabel).homSpace x y).homSpace a b).Obj) :
    (labelArrow D (appendObj ⦋0⦌ _ P)).map
        ((targetCellsMap (Functor.whiskerRight φ (truncation 2 1))).app (op ⦋1⦌)) =
      labelArrow D' (appendObj ⦋0⦌ _
        (objMap (homSpaceMapOfEq (homSpaceMapOfEq (φ.app oneLabel) hx hy) ha hb) P)) := by
  subst hx hy ha hb
  refine ((HoArrow.map_map _ _ _).trans ?_).trans (congrArg (HoArrow.map _)
    (cellArrow_appendObj_map (φ.app oneLabel) ⦋0⦌ x y P))
  refine (congrArg (fun t => HoArrow.map t _) ?_).trans (HoArrow.map_map _ _ _).symm
  rw [← pinnedMap_cellsMap_comp_app, ← pinnedMap_cellsMap_comp_app, truncMap_naturality]

end Labels

end FusionFieldTheory.Extension

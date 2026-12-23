/-
Cells of arrows of the fibrant model as pinned squares of the model of the truncation.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeArrows
import Canon.FusionFieldTheory.Proofs.Extension.LabelNaturality

/-!
# Cells of arrows of the model as squares of the truncation

The edges of the cells of the space of arrows between two objects of the fibrant model of a 3-fold
target are pinned squares of the fibrant model of the truncation, without a choice of pins. They
lie over the squares of the plane of the edges, and on images of the target they are the squares
of the cells of the target. So an edge which is conjugate to the image of an arrow along
equivalences of its ends gives the conjugate of the label of the arrow.

## Main definitions

* `FusionFieldTheory.Extension.columnPins`: edges of spaces of arrows as pinned edges at last
  index zero.
* `FusionFieldTheory.Extension.modelSquares`: edges of spaces of arrows of the model as pinned
  squares of the model of the truncation.

## Main results

* `FusionFieldTheory.Extension.cellsMap_homSpaceMap_comp_modelSquares`: **on images they are the
  squares of cells.**
* `FusionFieldTheory.Extension.imageAt_modelSquares`: **they lie over the squares of the plane.**
* `FusionFieldTheory.Extension.arrow_edgeClass_image_arr`,
  `FusionFieldTheory.Extension.zeroArrow_map_modelSquares`: **arrows go to labels.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Pins

variable {M M' : NUpleSimplicialSpace.{0} 3} (F : M ⟶ M') (x y : M.Obj)

/-- Maps commute with reading levels at last index zero. -/
theorem levelsMap_comp_lastLevels {Y Y' : NUpleSimplicialSpace.{0} 2} (G : Y ⟶ Y') :
    levelsMap G ≫ lastLevels Y' =
      lastLevels Y ≫ levelsMap (Functor.whiskerLeft (appendIndex (n := 1) ⦋0⦌).op G) := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  show G.app _ ≫ Y'.map _ ≫ Y'.map _ = (Y.map _ ≫ Y.map _) ≫ G.app _
  rw [← Y'.map_comp, ← Y.map_comp]
  exact (G.naturality _).symm

/-- Maps commute with the comparison of levels with edges of cells. -/
theorem levelsMap_comp_zeroToColumn {Y Y' : NUpleSimplicialSpace.{0} 2} (G : Y ⟶ Y') :
    levelsMap G ≫ zeroToColumn Y' =
      zeroToColumn Y ≫ Functor.whiskerRight (Bridge.cellsMap 1 G)
        ((evaluation _ _).obj (op ⦋0⦌)) :=
  NatTrans.ext (funext fun m ↦ (G.naturality (zeroColumnIndexHom m.unop).op).symm)

/-- The edges of the cells of a space of arrows, as pinned edges at last index zero. -/
def columnPins : zeroColumn ((M.homSpace x y).cells 1) ⟶
    (Bridge.pinned ((atLast ⦋0⦌ M).cells 1)).obj (op ⦋1⦌) :=
  inv (zeroToColumn (M.homSpace x y)) ≫ lastLevels (M.homSpace x y) ≫ cellPins ⦋0⦌ x y

/-- **Maps of targets commute with the pinned edges.** -/
theorem cellsMap_homSpaceMap_comp_columnPins :
    Functor.whiskerRight (Bridge.cellsMap 1 (homSpaceMap F x y))
        ((evaluation _ _).obj (op ⦋0⦌)) ≫ columnPins (objMap F x) (objMap F y) =
      columnPins x y ≫ (Bridge.pinnedMap (Bridge.cellsMap 1
        (Functor.whiskerLeft (appendIndex (n := 2) ⦋0⦌).op F))).app (op ⦋1⦌) := by
  rw [← cancel_epi (zeroToColumn (M.homSpace x y)),
    ← reassoc_of% (levelsMap_comp_zeroToColumn (homSpaceMap F x y))]
  simp only [columnPins, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [reassoc_of% (levelsMap_comp_lastLevels (homSpaceMap F x y)), levelsMap_comp_cellPins]

/-- The pinned edge of an edge lies over it. -/
theorem zeroToColumn_columnPins_pinnedι (m : SimplexCategoryᵒᵖ) :
    (zeroToColumn (M.homSpace x y)).app m ≫ (columnPins x y).app m ≫
        ((Bridge.pinnedι ((atLast ⦋0⦌ M).cells 1)).app (op ⦋1⦌)).app m =
      (hoPullbackFunctor.fst (lift (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (M.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (lift (M.objPoint x) (M.objPoint y))).app
          (op ((consFunctor 1).obj (m.unop, zeroIndex 1))) ≫
        M.map (eqToHom (labelLevelIndex m.unop)).op := by
  have h := congrArg (fun t ↦ NatTrans.app t m) (IsIso.hom_inv_id_assoc
    (zeroToColumn (M.homSpace x y)) (lastLevels (M.homSpace x y) ≫ cellPins ⦋0⦌ x y))
  simp only [NatTrans.comp_app] at h
  rw [← lastLevels_cellPins x y m, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h

/-- A point over last index zero gives the arrow of the point, read at that index. -/
theorem cellArrow_appendObj_zero {u v : (M.homSpace x y).Obj}
    (d : ((M.homSpace x y).homSpace u v).Obj) :
    cellArrow ⦋0⦌ u v (appendObj ⦋0⦌ ((M.homSpace x y).homSpace u v) d) =
      ((zeroArrow d).map (lastLevels (M.homSpace x y))).map (cellPins ⦋0⦌ x y) :=
  congrArg (fun t : HoArrow _ ↦ t.map (cellPins ⦋0⦌ x y)) (zeroArrow_homSpaceAppend d)

end Pins

section Image
variable {X X' : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  {hr : ∀ a, IsSegalSpace ((X'.cells 1).obj a)}
  {hc : ∀ b, IsSegalSpace (X'.cells 1 ⋙ (evaluation _ _).obj b)}
  (ψ : X.cells 1 ⟶ X'.cells 1) {u v : X.Obj} (d : (X.homSpace u v).Obj)
  {a b : MarkedBicat (isMarked_pinned hr hc)} {g : a ⟶ b}

/-- **The class of the image of an arrow is the image of its point.** -/
theorem arrow_edgeClass_image_arr (ha : mapPoint ψ (pt (n := 0) hX u).mark = a.mark)
    (hb : mapPoint ψ (pt (n := 0) hX v).mark = b.mark)
    (hg : mapPoint (Bridge.pinnedMap ψ) (arr (n := 0) hX d).edge = g.edge) :
    HoPoint.arrow (edgeClass hr hc g) = ((zeroArrow d).map (zeroToColumn X)).map
      (Functor.whiskerRight ψ ((evaluation _ _).obj (op ⦋0⦌))) := by
  rw [← arrow_edgeClass_arr hX d]
  exact (arrow_map_edgeClass _ _ hr hc ψ ha hb (arr (n := 0) hX d) g hg).symm
end Image

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The model at last index zero, read in the model of the truncation. -/
def readLast : atLast ⦋0⦌ (threeFold D) ⟶
    (Functor.curry.obj (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))).obj oneLabel :=
  truncMap (Functor.curry.obj (lastThree 0 ⋙ Local.model D)) ≫
    (Functor.curry.map (Canon.InjectiveReplacement.reindex
      (CobordismGeneral.Slices.appendLast 2) (Functor.uncurry.obj D))).app oneLabel

/-- The comparison with the levels at last index zero is a restriction. -/
theorem truncMap_app_map (T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (truncMap T).app k = (T.obj oneLabel).map (eqToHom (congrArg
      (fun J : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) ↦ J.obj k.unop)
        (appendIndex_zero (n := 2)).symm)).op := by
  have key : ∀ {J : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)}
      (e : appendIndex (n := 2) ⦋0⦌ = J)
      (h : (fixLast ⦋0⦌).obj T = T ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj J.op),
      ((eqToHom h).app oneLabel).app k = (T.obj oneLabel).map
        (eqToHom (congrArg (fun J ↦ J.obj k.unop) e.symm)).op := by
    rintro J rfl h
    rw [eqToHom_refl, eqToHom_refl]
    exact ((T.obj oneLabel).map_id _).symm
  exact key appendIndex_zero _

/-- The comparison with the levels at last index zero is a change along equal indices. -/
theorem exists_truncMap_app_eq_eqToHom (T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) : ∃ e, (truncMap T).app k = eqToHom e :=
  ⟨_, (truncMap_app_map T k).trans
    ((congrArg (T.obj oneLabel).map (eqToHom_op _)).trans (eqToHom_map _ _))⟩

/-- A target on indices of one label. -/
theorem uncurry_map_index {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    (Functor.uncurry.obj D).map (Prod.mkHom (𝟙 oneLabel) f :
      ((oneLabel, k) : Local.Index 3) ⟶ (oneLabel, k')) = (D.obj oneLabel).map f := by
  rw [Functor.uncurry_obj_map]
  simp

/-- Reading the model at last index zero reads images in the model of the truncation. -/
theorem whiskerLeft_spaceUnit_readLast :
    Functor.whiskerLeft (appendIndex (n := 2) ⦋0⦌).op ((spaceUnit D).app oneLabel) ≫ readLast D =
      truncMap D ≫ (toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  let f := (eqToHom (congrArg
      (fun J : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) ↦ J.obj k.unop)
        (appendIndex_zero (n := 2)).symm)).op
  have hu := (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).naturality
    (Prod.mkHom (𝟙 oneLabel) f :
      ((oneLabel, op ((appendIndex (n := 2) ⦋0⦌).obj k.unop)) : Local.Index 3) ⟶ (oneLabel, _))
  have hr := congrArg (fun t ↦ t.app ((oneLabel, k) : Local.Index 2))
    (Canon.InjectiveReplacement.whiskerLeft_unit_reindex (CobordismGeneral.Slices.appendLast 2)
      (Functor.uncurry.obj D))
  show ((spaceUnit D).app oneLabel).app _ ≫
    (truncMap (Functor.curry.obj (lastThree 0 ⋙ Local.model D))).app k ≫ _ =
    (truncMap D).app k ≫ ((toModel _).app oneLabel).app k
  rw [spaceUnit_app, toModel_app, truncMap_app_map, truncMap_app_map]
  have key' : ∀ {A B B' C E : SSet.{0}} {a : A ⟶ B} {b : B ⟶ C} {e e' : A ⟶ B'} {g : B' ⟶ C}
      {c : C ⟶ E} {r : B' ⟶ E}, a ≫ b = e ≫ g → e = e' → g ≫ c = r → a ≫ b ≫ c = e' ≫ r :=
    fun h h₀ h' ↦ by rw [reassoc_of% h, h', h₀]
  exact key' hu.symm (uncurry_map_index D f) hr

/-- The edges of the cells of the space of arrows between two objects of the model, as pinned
squares of the model of the truncation. -/
def modelSquares (x y : (threeFold D).Obj) :
    zeroColumn (((threeFold D).homSpace x y).cells 1) ⟶
      (Bridge.pinned (diagramCells
        (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))).obj (op ⦋1⦌) :=
  columnPins x y ≫ (Bridge.pinnedMap (Bridge.cellsMap 1 (readLast D))).app (op ⦋1⦌)

/-- **On images they are the squares of cells.** -/
theorem cellsMap_homSpaceMap_comp_modelSquares (x y : (D.obj oneLabel).Obj) :
    Functor.whiskerRight (Bridge.cellsMap 1
          (homSpaceMap (Y := threeFold D) ((spaceUnit D).app oneLabel) x y))
        ((evaluation _ _).obj (op ⦋0⦌)) ≫
      modelSquares D (objMap ((spaceUnit D).app oneLabel) x)
        (objMap ((spaceUnit D).app oneLabel) y) = cellSquares D x y := by
  refine (reassoc_of% (cellsMap_homSpaceMap_comp_columnPins (M' := threeFold D)
    ((spaceUnit D).app oneLabel) x y)) _ |>.trans ?_
  simp only [cellSquares, columnPins, Category.assoc]
  congr 3
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, Bridge.pinnedMap_comp, Bridge.pinnedMap_comp]
  have hc : ∀ {A B C : NUpleSimplicialSpace.{0} 2} (φ : A ⟶ B) (ψ : B ⟶ C),
      Bridge.cellsMap 1 φ ≫ Bridge.cellsMap 1 ψ = Bridge.cellsMap 1 (φ ≫ ψ) :=
    fun φ ψ ↦ (Functor.map_comp _ _ _).symm
  exact congrArg (fun t ↦ (Bridge.pinnedMap t).app (op ⦋1⦌)) ((hc _ _).trans
    ((congrArg (Bridge.cellsMap 1) (whiskerLeft_spaceUnit_readLast D)).trans (hc _ _).symm))

/-- **Forgetting pins gives the squares of the edges over an edge.** -/
theorem modelSquares_pinnedι (x y : (threeFold D).Obj) :
    modelSquares D x y ≫ (Bridge.pinnedι _).app (op ⦋1⦌) =
      Functor.whiskerRight (forgetCells (Z := lastThree 0 ⋙ Local.model D)
          (𝟙 (Functor.curry.obj (lastThree 0 ⋙ Local.model D))) x y)
        ((evaluation _ _).obj (op ⦋0⦌)) ≫ edgeSquares D := by
  rw [← cancel_epi (zeroToColumn ((threeFold D).homSpace x y))]
  refine NatTrans.ext (funext fun m ↦ ?_)
  simp only [modelSquares, NatTrans.comp_app, Category.assoc]
  have h1 : ∀ {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y'),
      ((Bridge.pinnedMap φ).app (op ⦋1⦌)).app m ≫ ((Bridge.pinnedι Y').app (op ⦋1⦌)).app m =
        ((Bridge.pinnedι Y).app (op ⦋1⦌)).app m ≫ (φ.app (op ⦋1⦌)).app m := fun φ ↦
    congrArg (fun t => (t.app (op ⦋1⦌)).app m) (Bridge.pinnedMap_comp_pinnedι φ)
  rw [h1, reassoc_of% (zeroToColumn_columnPins_pinnedι x y m)]
  let k := op ((cellIndexFunctor 1 2).obj (⦋1⦌, m.unop))
  let fst₁ := hoPullbackFunctor.fst
      (lift ((threeFold D).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((threeFold D).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift ((threeFold D).objPoint x) ((threeFold D).objPoint y))
  let r := (Canon.InjectiveReplacement.reindex (CobordismGeneral.Slices.appendLast 2)
    (Functor.uncurry.obj D)).app (Local.Index.mk 1 k.unop)
  have hN := fst₁.naturality (zeroColumnIndexHom m.unop).op
  have key : ∀ {A B B' C C' E G : SSet.{0}} {a : A ⟶ B} {t : B ⟶ C} {p : C ⟶ E} {r : E ⟶ G}
      {z : A ⟶ B'} {b : B' ⟶ C'} {c : B ⟶ C'} {q : C' ⟶ E},
      z ≫ b = a ≫ c → t ≫ p = c ≫ q → (a ≫ t) ≫ p ≫ r = z ≫ (b ≫ 𝟙 _) ≫ q ≫ r :=
    fun h h' ↦ by rw [Category.assoc, reassoc_of% h', Category.comp_id, reassoc_of% h]
  refine key (r := r) hN ?_
  have hc : ∀ {A B B' C : SSet.{0}} {p : A ⟶ B} {q : B ⟶ C} {p' : A ⟶ B'} {q' : B' ⟶ C}
      (hp : ∃ e, p = eqToHom e) (hq : ∃ e, q = eqToHom e) (hp' : ∃ e, p' = eqToHom e)
      (hq' : ∃ e, q' = eqToHom e), p ≫ q = p' ≫ q' := by
    rintro A B B' C p q p' q' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨e, rfl⟩
    simp
  refine hc ?_ ?_ ?_ ⟨_, eqToHom_map (Local.model D) (planeLevelIndex m.unop)⟩
  · exact ⟨_, (congrArg (threeFold D).map (eqToHom_op _)).trans (eqToHom_map _ _)⟩
  · exact exists_truncMap_app_eq_eqToHom (Functor.curry.obj (lastThree 0 ⋙ Local.model D))
      ((cellIndexFunctor 1 2).op.obj ((prodOpEquiv SimplexCategory).inverse.obj (op ⦋1⦌, m)))
  · exact ⟨_, (congrArg (fun t ↦ ((threeFold D).curry.obj (op ⦋1⦌)).map (Quiver.Hom.op t))
      (zeroColumnIndexHom_eq _)).trans
      ((congrArg ((threeFold D).curry.obj (op ⦋1⦌)).map (eqToHom_op _)).trans (eqToHom_map _ _))⟩

/-- **The pinned square of an edge lies over the square of the plane of its image.** -/
theorem imageAt_modelSquares (x y : (threeFold D).Obj)
    (e : levelPoint (((threeFold D).homSpace x y).cells 1) 1) :
    imageAt (Bridge.pinnedι _) (((modelSquares D x y).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      (squareReading D).app (op ⦋0⦌) (planeEdge (mapPoint
        (forgetCells (Z := lastThree 0 ⋙ Local.model D)
          (𝟙 (Functor.curry.obj (lastThree 0 ⋙ Local.model D))) x y) e)) :=
  congrArg (fun t : zeroColumn (((threeFold D).homSpace x y).cells 1) ⟶ _ ↦
    (NatTrans.app t (op ⦋1⦌)).app (op ⦋0⦌) e) (modelSquares_pinnedι D x y)

variable {D}

/-- **The arrow of a label, through the model, is the label read in the model.** -/
theorem zeroArrow_map_modelSquares {x y : (D.obj oneLabel).Obj}
    {u v : ((D.obj oneLabel).homSpace x y).Obj}
    (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj) :
    (((zeroArrow d).map (zeroToColumn ((D.obj oneLabel).homSpace x y))).map
        (Functor.whiskerRight (Bridge.cellsMap 1
            (homSpaceMap (Y := threeFold D) ((spaceUnit D).app oneLabel) x y))
          ((evaluation _ _).obj (op ⦋0⦌)))).map
        (modelSquares D (objMap ((spaceUnit D).app oneLabel) x)
          (objMap ((spaceUnit D).app oneLabel) y)) =
      (labelArrow D (appendObj ⦋0⦌ (((D.obj oneLabel).homSpace x y).homSpace u v) d)).map
        ((Bridge.pinnedMap (Bridge.cellsMap 1
          ((toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel))).app (op ⦋1⦌)) := by
  rw [HoArrow.map_map _ (modelSquares D _ _), cellsMap_homSpaceMap_comp_modelSquares, labelArrow,
    cellArrow_appendObj_zero]
  simp only [HoArrow.map_map, cellSquares, IsIso.hom_inv_id_assoc, Category.assoc]

end FusionFieldTheory.Extension

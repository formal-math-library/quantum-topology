/-
Cells of the arrows between two objects as pinned squares of the truncation.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RaisedReading
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedAdjoint
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.FusionFieldTheory.Proofs.Extension.ModelTransfer

/-!
# Cells of arrows as squares of the truncation

In a 3-fold target the edges of the cells of the space of arrows between two objects, read in the
fibrant model, lie over an edge of the first direction; so they are squares in the first two
directions, hence squares of the fibrant model of the truncation. They are pinned squares without
any choice of pins.

## Main definitions

* `FusionFieldTheory.Extension.edgeSquares`: edges over an edge as squares of the truncation.
* `FusionFieldTheory.Extension.cellSquares`: edges of spaces of arrows as pinned squares.

## Main results

* `FusionFieldTheory.Extension.lastLevels_cellPins`: **the pinned edge of a level of arrows lies
  over the level.**
* `FusionFieldTheory.Extension.arrow_edgeClass_arr`: **the class of an arrow is its point.**
* `FusionFieldTheory.Extension.edgeClass_eq_comp_of_iso`: 1-morphisms conjugate along equivalences
  have conjugate classes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section ZeroColumn

variable (X : NUpleSimplicialSpace.{0} 2)

/-- The components of an identification of multi-indices are identifications. -/
theorem eqToHom_index_apply {N : ℕ} {a b : Fin N → SimplexCategory} (h : a = b) (i : Fin N) :
    (eqToHom h) i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- The index of the levels `(m, 0)` of the cells is that of the levels of the arrows. -/
theorem zeroColumnIndex (m : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (m, ⦋0⦌) = (consFunctor 1).obj (m, zeroIndex 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The identification of the indices of the levels `(m, 0)`. -/
def zeroColumnIndexHom (m : SimplexCategory) :
    (cellIndexFunctor 1 2).obj (m, ⦋0⦌) ⟶ (consFunctor 1).obj (m, zeroIndex 1) :=
  fun i ↦ match i with
    | (0 : Fin 2) => 𝟙 m
    | (1 : Fin 2) => 𝟙 ⦋0⦌

/-- It is an identification of equal indices. -/
theorem zeroColumnIndexHom_eq (m : SimplexCategory) :
    zeroColumnIndexHom m = eqToHom (zeroColumnIndex m) := by
  funext i
  match i with
  | (0 : Fin 2) => exact ((eqToHom_index_apply (zeroColumnIndex m) 0).trans rfl).symm
  | (1 : Fin 2) => exact ((eqToHom_index_apply (zeroColumnIndex m) 1).trans rfl).symm

/-- The levels with all but the first index zero, as the cells at second index zero. -/
def zeroToColumn : X.zeroSlice ⟶ zeroColumn (X.cells 1) where
  app m := X.map (zeroColumnIndexHom m.unop).op
  naturality m m' θ := by
    show X.map _ ≫ X.map _ = X.map _ ≫ X.map _
    rw [← X.map_comp, ← X.map_comp]
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    match i with
    | (0 : Fin 2) => exact (Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm
    | (1 : Fin 2) => rfl

variable {X} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

/-- The point of an object goes to its mark. -/
theorem zeroToColumn_objZero (x : X.Obj) :
    ((zeroToColumn X).app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = objMark (n := 0) X x := by
  show (X.map _).app (op ⦋0⦌) ((X.map _).app (op ⦋0⦌) x) = (X.map _).app (op ⦋0⦌) x
  rw [← NatTrans.comp_app_apply, ← X.map_comp]
  exact congrArg (fun t ↦ (X.map t).app (op ⦋0⦌) x) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

set_option maxHeartbeats 1600000 in
/-- **The class of the 1-morphism of an arrow is its arrow.** -/
theorem arrow_edgeClass_arr (d : (X.homSpace x y).Obj) :
    HoPoint.arrow (edgeClass (fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) (arr (n := 0) hX d)) =
      (zeroArrow d).map (zeroToColumn X) := by
  let ζ := zeroToColumn X
  have key : ∀ {p q p' q' : levelPoint (X.cells 1) 0} (hp : p = p') (hq : q = q')
      (γ : X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌ ⟶
        (zeroColumn (X.cells 1)) _⦋0⦌ ⊗ (zeroColumn (X.cells 1)) _⦋0⦌)
      (h₁ : lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ γ =
        ζ.app (op ⦋1⦌) ≫ lift ((zeroColumn (X.cells 1)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((zeroColumn (X.cells 1)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₂ : lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) ≫ γ =
        𝟙 (Δ[0] : SSet.{0}) ≫ lift (SSet.const p) (SSet.const q))
      (h₂' : lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) ≫ γ =
        𝟙 (Δ[0] : SSet.{0}) ≫ lift (SSet.const p') (SSet.const q')),
      (⟨p, q, SSet.π₀.mk ((hoPullback.map (ζ.app (op ⦋1⦌)) (𝟙 _) γ h₁ h₂).app (op ⦋0⦌) d)⟩ :
        HoArrow (zeroColumn (X.cells 1))) =
      ⟨p', q', SSet.π₀.mk ((hoPullback.map (ζ.app (op ⦋1⦌)) (𝟙 _) γ h₁ h₂').app (op ⦋0⦌) d)⟩ := by
    rintro p q p' q' rfl rfl γ h₁ h₂ h₂'
    rfl
  have hs := fun x ↦ zeroToColumn_objZero (X := X) x
  have h₁ : lift (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        (ζ.app (op ⦋0⦌) ⊗ₘ ζ.app (op ⦋0⦌)) =
      ζ.app (op ⦋1⦌) ≫ lift ((zeroColumn (X.cells 1)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((zeroColumn (X.cells 1)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    rw [lift_map, comp_lift, ζ.naturality, ζ.naturality]
  have h₂ : ∀ p q, (ζ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero x) = p →
      (ζ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero y) = q →
      lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)) ≫
          (ζ.app (op ⦋0⦌) ⊗ₘ ζ.app (op ⦋0⦌)) =
        𝟙 (Δ[0] : SSet.{0}) ≫ lift (SSet.const p) (SSet.const q) := by
    rintro p q rfl rfl
    rw [lift_map, SSet.const_comp, SSet.const_comp, Category.id_comp]
  refine Eq.trans (b := (⟨objMark (n := 0) X x, objMark (n := 0) X y, SSet.π₀.mk ((hoPullback.map
    (ζ.app (op ⦋1⦌)) (𝟙 _) _ h₁ (h₂ _ _ (hs x) (hs y))).app (op ⦋0⦌) d)⟩ :
      HoArrow (zeroColumn (X.cells 1)))) (congrArg HoPoint.arrow ?_)
    (key (hs x).symm (hs y).symm _ h₁ (h₂ _ _ (hs x) (hs y)) (h₂ _ _ rfl rfl))
  refine edgeClass_eq_mk _ _ ?_
  change _ = ((pairPins (n := 0) X x y).app (op ⦋0⦌)).app (op ⦋0⦌)
    (((X.homSpace x y).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) d)
  refine Eq.trans ?_ (NatTrans.comp_app_apply
    ((X.homSpace x y).map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
    ((pairPins (n := 0) X x y).app (op ⦋0⦌)) (op ⦋0⦌) d)
  refine (NatTrans.comp_app_apply (hoPullback.map (ζ.app (op ⦋1⦌)) (𝟙 _) _ h₁
    (h₂ _ _ (hs x) (hs y))) (arrowPins (pt hX x).mark (pt hX y).mark) (op ⦋0⦌) d).symm.trans ?_
  refine congrArg (fun t : (X.homSpace x y).obj (op (zeroIndex 1)) ⟶ _ ↦ t.app (op ⦋0⦌) d) ?_
  dsimp only [arrowPins, pairPins, homSpace, hoPullbackFunctor, hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  have aux : ∀ (m : SimplexCategory),
      X.map (zeroColumnIndexHom m).op =
        X.map ((consFunctor 1).map ((𝟙 m, toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) :
          ((m, (consFunctor 0).obj (⦋0⦌, zeroIndex 0)) :
            SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
            (m, zeroIndex 1))).op ≫ X.map (cellPlaceIso (n := 0) m ⦋0⦌).inv.op := by
    intro m
    refine Eq.trans ?_ (X.map_comp _ _)
    refine congrArg X.map (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    match i with
    | (0 : Fin 2) => exact (Category.comp_id (𝟙 m)).symm
    | (1 : Fin 2) => exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _
  refine hoPullback.map_congr _ _ ((Category.comp_id _).trans (aux _)) ?_ ?_
  · refine vertexPower.hom_ext (a := op ⦋1⦌) fun v => ?_
    match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  · refine vertexPower.hom_ext (a := op ⦋1⦌) fun v => ?_
    match v with
    | (0 : Fin 2) => exact congrArg (fst _ _ ≫ ·) (aux _)
    | (1 : Fin 2) => exact congrArg (snd _ _ ≫ ·) (aux _)

/-- The comparison is invertible. -/
instance : IsIso (zeroToColumn X) := by
  have : ∀ m, IsIso ((zeroToColumn X).app m) := fun m ↦ by
    change IsIso (X.map (zeroColumnIndexHom m.unop).op)
    rw [zeroColumnIndexHom_eq]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end ZeroColumn

/-- The index of a cell of the last two directions at last index zero over an edge of the first. -/
theorem planeLevelIndex (m : SimplexCategory) :
    (fixIndex (.mk 1) 2).obj (Local.Index.mk 1 ((cellIndexFunctor 1 2).obj (m, ⦋0⦌))) =
      (CobordismGeneral.Slices.appendLast 2).obj
        (Local.Index.mk 1 ((cellIndexFunctor 1 2).obj (⦋1⦌, m))) :=
  Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))

variable (Z : Local.Diagram 3)

/-- The cells at last index zero over an edge, as squares in the first two directions. -/
def planeColumn : zeroColumn (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) ⟶
    (diagramCells (CobordismGeneral.Slices.appendLast 2 ⋙ Z)).obj (op ⦋1⦌) where
  app m := Z.map (eqToHom (planeLevelIndex m.unop))
  naturality m m' θ := by
    refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
    refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    · simp
    · fin_cases i <;> simp <;> rfl

variable (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The edges over an edge, as squares of the truncation. -/
def edgeSquares : zeroColumn (diagramCells (fixIndex (.mk 1) 2 ⋙ Local.model D)) ⟶
    (diagramCells (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1))).obj (op ⦋1⦌) :=
  planeColumn (Local.model D) ≫
    (diagramCellsMap (Canon.InjectiveReplacement.reindex (CobordismGeneral.Slices.appendLast 2)
      (Functor.uncurry.obj D))).app (op ⦋1⦌)

/-- A target in its fibrant model. -/
abbrev spaceUnit : D ⟶ Functor.curry.obj (Local.model D) :=
  Functor.currying.unitIso.hom.app D ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D))

section Generic

variable {X : NUpleSimplicialSpace.{0} 3} (x y : X.Obj)

/-- A level of the arrows between two objects, as a level at last index zero. -/
theorem labelLevelIndex (m : SimplexCategory) :
    (appendIndex (n := 2) ⦋0⦌).obj ((cellIndexFunctor 1 2).obj (⦋1⦌, m)) =
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (m, zeroIndex 1)) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The identifications of these indices compose to one of equal indices. -/
theorem labelLevelHom_eq (m : SimplexCategory) :
    ((appendIndex (n := 2) ⦋0⦌).map (cellPlaceIso (n := 0) ⦋1⦌ m).inv ≫
        (appendConsHom (n := 1) ⦋0⦌).app (⦋1⦌, (onePlace 0).obj m)) ≫
      (consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌)
        ((appendConsHom (n := 0) ⦋0⦌).app (m, zeroIndex 0) ≫
          (consFunctor 1).map ((𝟙 m, toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) :
            ((m, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0)) :
              SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (m, zeroIndex 1)))) =
      eqToHom (labelLevelIndex m) := by
  funext i
  simp only [appendConsHom, eqToHom_app]
  match i with
  | (0 : Fin 3) =>
    simp [cellPlaceIso, consFunctor, appendIndex]
    erw [eqToHom_index_apply, eqToHom_index_apply]
    show (𝟙 _ ≫ eqToHom _) ≫ 𝟙 _ = eqToHom _
    simp
  | (1 : Fin 3) =>
    simp [cellPlaceIso, consFunctor, appendIndex]
    erw [eqToHom_index_apply, eqToHom_index_apply]
    show (𝟙 _ ≫ eqToHom _) ≫ ((eqToHom _ : (_ : Fin 2 → SimplexCategory) ⟶ _) 0) ≫ 𝟙 _ =
      eqToHom _
    erw [eqToHom_index_apply, Category.id_comp, Category.comp_id]
    rfl
  | (2 : Fin 3) => exact @Subsingleton.elim (⦋0⦌ ⟶ ⦋0⦌) _ _ _

set_option maxHeartbeats 800000 in
/-- The pinned edge of a level of arrows lies over the level. -/
theorem lastLevels_cellPins (m : SimplexCategoryᵒᵖ) :
    (lastLevels (X.homSpace x y)).app m ≫ (cellPins ⦋0⦌ x y).app m ≫
        ((Bridge.pinnedι ((atLast ⦋0⦌ X).cells 1)).app (op ⦋1⦌)).app m =
      (hoPullbackFunctor.fst (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (lift (X.objPoint x) (X.objPoint y))).app
          (op ((consFunctor 1).obj (m.unop, zeroIndex 1))) ≫
        X.map (eqToHom (labelLevelIndex m.unop)).op := by
  let F := hoPullbackFunctor.fst (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (lift (X.objPoint x) (X.objPoint y))
  let k := (onePlace 0).op.obj m
  have h₁ : (lastLevels (X.homSpace x y)).app m ≫ F.app ((appendIndex (n := 1) ⦋0⦌).op.obj k) =
      F.app (op ((consFunctor 1).obj (m.unop, zeroIndex 1))) ≫ (X.curry.obj (op ⦋1⦌)).map
        (((appendConsHom (n := 0) ⦋0⦌).app (m.unop, zeroIndex 0)) ≫
          (consFunctor 1).map ((𝟙 m.unop, toZero ((appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0))) :
            ((m.unop, (appendIndex (n := 0) ⦋0⦌).obj (zeroIndex 0)) :
              SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (m.unop, zeroIndex 1))).op := by
    refine (congrArg (· ≫ _) ((X.homSpace x y).map_comp _ _).symm).trans ?_
    exact F.naturality _
  have h₂ : (levelsMap (homSpaceAppend ⦋0⦌ X x y)).app m ≫
      (hoPullbackFunctor.fst _ _).app k =
      F.app ((appendIndex (n := 1) ⦋0⦌).op.obj k) ≫
        (appendCurry ⦋0⦌ X (op ⦋1⦌)).app k := by
    rw [levelsMap_app]
    dsimp only [homSpaceAppend, hoPullbackFunctor.map]
    refine hoPullback.map_fst _ _ _ ?_ ?_
  have h₃ := pinnedι_pairPins (n := 0) (atLast ⦋0⦌ X) (appendObj ⦋0⦌ X x) (appendObj ⦋0⦌ X y) m
  simp only [cellPins, NatTrans.comp_app, Category.assoc]
  refine (congrArg (fun t ↦ _ ≫ _ ≫ t) h₃).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t) (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) h₂)).trans (Category.assoc _ _ _))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  show X.map _ ≫ X.map _ ≫ X.map _ = X.map _
  exact (congrArg (_ ≫ ·) (X.map_comp _ _).symm).trans ((X.map_comp _ _).symm.trans
    (congrArg X.map (congrArg Quiver.Hom.op (labelLevelHom_eq m.unop))))

end Generic

/-- At a level over one label it is the unit of the replacement. -/
theorem spaceUnit_app (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    ((spaceUnit D).app oneLabel).app k =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app (oneLabel, k) := by
  simp [spaceUnit, Functor.currying]

/-- At a level over one label the comparison is the unit of the replacement. -/
theorem toModel_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((toModel C).app oneLabel).app k =
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app (oneLabel, k) := by
  simp [toModel, Functor.currying]

/-- The edges of the cells of the space of arrows between two objects, as pinned squares of the
model of the truncation. -/
def cellSquares (x y : (D.obj oneLabel).Obj) :
    zeroColumn (((D.obj oneLabel).homSpace x y).cells 1) ⟶
      (Bridge.pinned (diagramCells
        (Local.model (D ⋙ NUpleSimplicialSpace.truncation 2 1)))).obj (op ⦋1⦌) :=
  inv (zeroToColumn ((D.obj oneLabel).homSpace x y)) ≫
    lastLevels ((D.obj oneLabel).homSpace x y) ≫ cellPins ⦋0⦌ x y ≫
      (Bridge.pinnedMap (Bridge.cellsMap 1 (truncMap D))).app (op ⦋1⦌) ≫
      (Bridge.pinnedMap (Bridge.cellsMap 1
          ((toModel (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel))).app (op ⦋1⦌)

section Equivalences

variable {H : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (H.obj a)} {hc : ∀ b, IsSegalSpace (H ⋙ (evaluation _ _).obj b)}
  (hcomp : ∀ m, IsCompleteSegalSpace (H.obj m)) {a b a' b' : MarkedBicat (isMarked_pinned hr hc)}

include hcomp in
/-- The classes of the two directions of an equivalence are inverse. -/
theorem edgeClass_hom_comp_inv (E : a ≌ b) :
    edgeClass hr hc E.hom ≫ edgeClass hr hc E.inv = 𝟙 _ := by
  rw [← edgeClass_comp hr hc hcomp, (edgeClass_eq_iff hr hc hcomp).2 ⟨E.unit.symm⟩,
    edgeClass_id hr hc hcomp]

include hcomp in
/-- The classes of the two directions of an equivalence are inverse, the other way. -/
theorem edgeClass_inv_comp_hom (E : a ≌ b) :
    edgeClass hr hc E.inv ≫ edgeClass hr hc E.hom = 𝟙 _ := by
  rw [← edgeClass_comp hr hc hcomp, (edgeClass_eq_iff hr hc hcomp).2 ⟨E.counit⟩,
    edgeClass_id hr hc hcomp]

include hcomp in
/-- **1-morphisms conjugate along equivalences have conjugate classes.** -/
theorem edgeClass_eq_comp_of_iso (E : a ≌ a') (E' : b ≌ b') {f : a ⟶ b} {g : a' ⟶ b'}
    (i : f ≅ E.hom ≫ g ≫ E'.inv) :
    edgeClass hr hc f =
      edgeClass hr hc E.hom ≫ edgeClass hr hc g ≫ edgeClass hr hc E'.inv := by
  rw [(edgeClass_eq_iff hr hc hcomp).2 ⟨i⟩, edgeClass_comp hr hc hcomp,
    edgeClass_comp hr hc hcomp]

end Equivalences

end FusionFieldTheory.Extension

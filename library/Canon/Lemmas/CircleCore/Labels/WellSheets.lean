/-
States in the wells of a fixed sheet.
-/
import Canon.Lemmas.CircleCore.Fillings.Lifts
import Canon.Lemmas.CircleCore.Fillings.TwoHomMap
import Canon.Lemmas.CircleCore.Labels.StrictMaps

/-!
# States in the wells of a fixed sheet

Let a sheet with wells be given, with a chain `s` of surfaces in the wells. The states on `s` map to
the sheets with wells and states, naturally in strict symmetric monoidal functors.

## Main definitions

* `AdditionalLemmas.CircleCore.WellSheet x s`: a sheet with wells above a chain `s` of surfaces.
* `AdditionalLemmas.CircleCore.WellSheet.label`: the states in its wells.
* `AdditionalLemmas.CircleCore.WellSheet.push`: its image under a strict functor.

## Main result

* `AdditionalLemmas.CircleCore.WellSheet.label_comp_push`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Lines

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)

/-- A degeneracy of `x`, put into the place `r`. -/
def lineObj {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (a b : SimplexCategoryᵒᵖ) :
    ((grids R).obj (m, a, b)).Obj :=
  objMap (ColumnSystem.gridPoint x ≫ (grids R).map
    (r ×ₘ (SimplexCategory.const a.unop _ 0).op ×ₘ (SimplexCategory.const b.unop _ 0).op))
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- Maps from the point are constant. -/
theorem eq_constHom_of_point {Z : NUpleSimplicialSpace.{u} n}
    (p : (Functor.const _).obj (Δ[0] : SSet.{u}) ⟶ Z) :
    p = constHom (objMap p (SSet.stdSimplex.objEquiv.symm (𝟙 _))) _ := by
  refine (Category.id_comp p).symm.trans ?_
  rw [← constHom_comp]
  exact congrArg (· ≫ p) (toPoint_unique _ _)

/-- Constant cells are constant. -/
theorem constAt_eq {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n) :
    constAt x r a b W = constHom (lineObj x r a b) W := by
  refine (congrArg (AdditionalLemmas.toPoint W ≫ ·) (eq_constHom_of_point (ColumnSystem.gridPoint x ≫
    (grids R).map (r ×ₘ (SimplexCategory.const a.unop _ 0).op ×ₘ
      (SimplexCategory.const b.unop _ 0).op)))).trans (comp_constHom _ _)

theorem objMap_constAt {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) {W : NUpleSimplicialSpace.{u} n} (w : W.Obj) :
    objMap (constAt x r a b W) w = lineObj x r a b :=
  (congrArg (objMap · w) (constAt_eq x r a b W)).trans (objMap_constHom _ w)

/-- Constant cells without a place for the object are the unit. -/
theorem constAt_collapse_eq (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (a b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n) :
    constAt x SegalGamma.collapse a b W = constHom (unitObj h₀ _) W :=
  comp_map_eq_constHom h₀ (AdditionalLemmas.toPoint W ≫ ColumnSystem.gridPoint x) SegalGamma.collapse
    (fun _ => rfl) ((SimplexCategory.const a.unop _ 0).op ×ₘ (SimplexCategory.const b.unop _ 0).op)

/-- Equations between structure maps of constant maps are equations between objects. -/
theorem constHom_comp_eq {Y Z Z' : NUpleSimplicialSpace.{u} n} {y : Y.Obj} {y' : Z.Obj}
    {p : Y ⟶ Z'} {p' : Z ⟶ Z'} (h : objMap p y = objMap p' y') (W : NUpleSimplicialSpace.{u} n) :
    constHom y W ≫ p = constHom y' W ≫ p' := by
  rw [constHom_comp, constHom_comp, h]

theorem constHom_comp_eq_constAt {Y : NUpleSimplicialSpace.{u} n} {y : Y.Obj} {m : SegalGamma}
    {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {a b : SimplexCategoryᵒᵖ}
    {p : Y ⟶ (grids R).obj (m, a, b)} (h : objMap p y = lineObj x r a b)
    (W : NUpleSimplicialSpace.{u} n) : constHom y W ≫ p = constAt x r a b W := by
  rw [constHom_comp, h, constAt_eq]

end Lines

section Sheets

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {b : ℕ}

open SegalGamma in
/-- A sheet with wells above a chain `s` of surfaces. -/
structure WellSheet (x : (R.obj (1 : ℕ)).Obj) (s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj)
    where
  /-- The line beside the chain of surfaces. -/
  floor : ((grids R).obj ((2 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj
  /-- The sheet. -/
  sheet : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b + 1⦌)).Obj
  part : objMap ((grids R).map (segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _)) floor = s
  fold : objMap ((grids R).map (fold ×ₘ 𝟙 _ ×ₘ 𝟙 _)) floor =
    objMap ((grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ (Fin.last _)).op)) sheet
  line : objMap ((grids R).map (segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _)) floor = lineObj x (𝟙 _) _ _
  top : objMap ((grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) (Fin.last _))) sheet =
    lineObj x (𝟙 _) _ _
  floorWall (v : ⦋0⦌ ⟶ ⦋1⦌) : objMap ((grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _)) floor =
    lineObj x (insertion 0) _ _
  sheetWall (v : ⦋0⦌ ⟶ ⦋1⦌) : objMap ((grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _)) sheet =
    lineObj x (𝟙 _) _ _

namespace WellSheet

variable {x : (R.obj (1 : ℕ)).Obj} {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) (D : WellSheet x s)

/-- The states in the wells of the sheet. -/
def label : Fillings s ⟶ (labelledWells b).space x ⦋1⦌ :=
  labelledWells.lift (fillingsι s) (constHom D.floor _) (constHom D.sheet _)
    ((fillingsι_face s).trans ((constHom_comp _ _).trans (congrArg (constHom · _) D.part)).symm)
    (constHom_comp_eq D.fold _) ((fillingsι_row h₀ s).trans (constAt_collapse_eq x h₀ _ _ _).symm)
    (constHom_comp_eq_constAt x D.line _) (constHom_comp_eq_constAt x D.top _)
    (fun v => by
      rw [SimplexCategory.eq_const_of_zero v]
      exact (fillingsι_side h₀ s _).trans (constAt_collapse_eq x h₀ _ _ _).symm)
    (fun v => constHom_comp_eq_constAt x (D.floorWall v) _)
    (fun v => constHom_comp_eq_constAt x (D.sheetWall v) _)

theorem label_comp_state : D.label h₀ ≫ labelledWells.state x _ b = fillingsι s :=
  rfl

theorem label_comp_floor : D.label h₀ ≫ labelledWells.floor x _ b = constHom D.floor _ :=
  rfl

theorem label_comp_sheet : D.label h₀ ≫ labelledWells.sheet x _ b = constHom D.sheet _ :=
  rfl

section Push

variable {R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (q : R ⟶ R')
  {x' : (R'.obj (1 : ℕ)).Obj} (hx : objMap (q.app (1 : ℕ)) x = x')
  {s' : ((grids R').obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)).Obj} (hs : objMap ((gridsHom q).app _) s = s')

include hx in
/-- Degeneracies under a strict functor. -/
theorem objMap_lineObj {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) :
    objMap ((gridsHom q).app _) (lineObj x r a b) = lineObj x' r a b := by
  unfold lineObj
  rw [← gridPoint_comp_gridsHom q hx, Category.assoc, ← (gridsHom q).naturality]
  rfl

/-- Structure maps of objects under a strict functor. -/
theorem objMap_gridsHom {i j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (φ : i ⟶ j)
    (y : ((grids R).obj i).Obj) : objMap ((grids R').map φ) (objMap ((gridsHom q).app i) y) =
      objMap ((gridsHom q).app j) (objMap ((grids R).map φ) y) :=
  (congrArg (fun t => objMap t y) ((gridsHom q).naturality φ)).symm

/-- A strict functor on sheets with wells. -/
def push : WellSheet x' s' where
  floor := objMap ((gridsHom q).app _) D.floor
  sheet := objMap ((gridsHom q).app _) D.sheet
  part := (objMap_gridsHom q _ _).trans ((congrArg _ D.part).trans hs)
  fold := (objMap_gridsHom q _ _).trans ((congrArg _ D.fold).trans (objMap_gridsHom q _ _).symm)
  line := (objMap_gridsHom q _ _).trans ((congrArg _ D.line).trans (objMap_lineObj q hx _ _ _))
  top := (objMap_gridsHom q _ _).trans ((congrArg _ D.top).trans (objMap_lineObj q hx _ _ _))
  floorWall v := (objMap_gridsHom q _ _).trans
    ((congrArg _ (D.floorWall v)).trans (objMap_lineObj q hx _ _ _))
  sheetWall v := (objMap_gridsHom q _ _).trans
    ((congrArg _ (D.sheetWall v)).trans (objMap_lineObj q hx _ _ _))

/-- States in wells under a strict functor. -/
theorem label_comp_push (h₀' : ∀ K L, Nonempty (Unique (((R'.obj (0 : ℕ)).obj K).obj L))) :
    D.label h₀ ≫ ColumnSystem.push q hx = fillingsMap q hs ≫ (D.push q hx hs).label h₀' :=
  labelledWells.hom_ext rfl ((constHom_comp _ _).trans (comp_constHom (fillingsMap q hs) _).symm)
    ((constHom_comp _ _).trans (comp_constHom (fillingsMap q hs) _).symm)

end Push

end WellSheet

end Sheets

end AdditionalLemmas.CircleCore

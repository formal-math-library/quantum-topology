/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.ColouredLines
import Canon.Lemmas.CircleCore.States.SheetValue
import Canon.Lemmas.CircleCore.States.SimplexFamilies
import Canon.Lemmas.CircleCore.Rows.Labels

/-!
# Labels of sheets with states in their wells

A state on a planar surface and a sheet over this surface give a sheet with filled wells. The sheets
form a convex set, and so their labels are joined by paths.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b l : ℕ} {W : NUpleSimplicialSpace.{0} 1}

/-- The cells over `⟨0⟩`, if there is at most one. -/
theorem exists_unique_of_subsingleton (x : (R.obj (1 : ℕ)).Obj)
    (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (K L) :
    Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)) := by
  have := h₀ K L
  exact ⟨⟨⟨((R.map (SegalGamma.zeroHom _)).app K).app L (((R.obj (1 : ℕ)).obj K).map
    (SimplexCategory.const L.unop ⦋0⦌ 0).op (((R.obj (1 : ℕ)).map (toZero K.unop).op).app _ x))⟩,
      fun _ => Subsingleton.elim _ _⟩⟩

variable (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

include h₀ in
/-- A constant cell without a member. -/
theorem constAt_collapse (a b : SimplexCategoryᵒᵖ) : constHom
    (unitObj (exists_unique_of_subsingleton x h₀) _) W = constAt x SegalGamma.collapse a b W :=
  (comp_map_eq_constHom (exists_unique_of_subsingleton x h₀) (toPoint W ≫ ColumnSystem.gridPoint x)
    SegalGamma.collapse (fun _ => rfl) _).symm

/-- **States on surfaces as states in a sheet.** -/
def fillStates {s : (Discs.Bord 1 b).Obj} (q : W ⟶ Fill f s)
    {t : W ⟶ (grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)}
    (ht : constHom (objMap ((gridsHom f).app _) s) W = t) : States x 1 b t where
  cell := q ≫ fillingsι _
  upper := (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_face _)).trans
    ((comp_constHom _ _).trans ht))
  low := (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_row _ _)).trans
    ((comp_constHom _ _).trans (constAt_collapse h₀ _ _)))
  wall v := by
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i := ⟨v.toOrderHom 0, by
      ext j : 3
      obtain rfl := Fin.fin_one_eq_zero j
      rfl⟩
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (fillingsι_side _ _ i)).trans
      ((comp_constHom _ _).trans (constAt_collapse h₀ _ _)))

theorem fillStates_cell {s : (Discs.Bord 1 b).Obj} (q : W ⟶ Fill f s)
    {t : W ⟶ (grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋b⦌)}
    (ht : constHom (objMap ((gridsHom f).app _) s) W = t) :
    (fillStates (x := x) h₀ q ht).cell = q ≫ fillingsι _ := rfl

variable (W) in
/-- The projection of a cylinder over a simplex to the simplex. -/
def cylinderParameter (l : ℕ) : W ⋙ tensorLeft (Δ[l] : SSet.{0}) ⟶ (Functor.const _).obj Δ[l] where
  app _ := fst _ _
  naturality _ _ _ := (whiskerLeft_fst _ _).trans (Category.comp_id _).symm

variable (W) in
/-- The projection of a cylinder over a simplex. -/
def cylinderPoint (l : ℕ) : W ⋙ tensorLeft (Δ[l] : SSet.{0}) ⟶ W where
  app _ := snd _ _
  naturality _ _ _ := whiskerLeft_snd _ _

theorem simplexAct_parameter {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) : simplexAct W θ ≫ cylinderParameter W l =
    cylinderParameter W l' ≫ (Functor.const _).map (SSet.stdSimplex.map θ) := by
  ext K : 2
  exact whiskerRight_fst _ _

/-- The value of a face of a family of bordisms. -/
theorem simplexAct_cellMap {m a b l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) (T : BordFamily m a b l) :
    simplexAct W θ ≫ cylinderParameter W l ≫ cellMap f T =
      cylinderParameter W l' ≫ cellMap f (j := (m, op ⦋a⦌, op ⦋b⦌))
        (StableStrTuple.spatial θ.toOrderHom T) := by
  rw [← map_comp_cellMap, ← Category.assoc, simplexAct_parameter, Category.assoc]

theorem simplexAct_point {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) :
    simplexAct W θ ≫ cylinderPoint W l = cylinderPoint W l' := by
  ext K : 2
  exact whiskerRight_snd _ _

variable {Z : Stack b} (Y : Colouring Z 1)

/-- The sheets over a surface. -/
abbrev Colouring.Sheets (P : Y.Ground := Y.wholePlate) : Type :=
  (Z.over (Y.site (fun _ => 𝟙 ⦋1⦌) P)).space.carrier

variable {M : ℕ} (hf : IsConstantOnSheets f x) (hc : IsConstantOnClusters f M) (hM : 1 ≤ M)

include hc hM in
/-- The value of the surface in a sheet does not depend on the lines of the sheet. -/
theorem Colouring.cellMap_base {P : Y.Ground} (u : Fin (l + 1) → Y.Sheets P) :
    cellMap f (Stack.cell Y.isInside_iUnion u).base =
      constHom (objMap ((gridsHom f).app _) (Y.bordism 0)) _ := by
  have h := Y.gamma_members u (f := id) fun β => congrArg Fin.succ (Fin.fin_one_eq_zero β)
  rw [StableStrTuple.gamma_id] at h
  rw [← h, ← Colouring.cellMap_bordism]
  exact (Colouring.isGroupedRow_members (γ := id) (s := fun _ => 𝟙 ⦋1⦌) u hc hM
    fun _ => ⟨rfl, rfl⟩).eq

/-- **The labels of the sheets over a surface with a state.** -/
def Colouring.labels {s : (Discs.Bord 1 b).Obj} (hs : Y.bordism 0 = s)
    (P : Y.Ground := Y.wholePlate) :
    SimplexFamily (Y.Sheets P) (Fill f s) ((labelledWells b).space x ⦋1⦌) where
  map {l} u := (Stack.cell Y.isInside_iUnion u).label hf (cylinderParameter _ l)
    (fillStates h₀ (cylinderPoint _ l) (by
      rw [Y.cellMap_base hc hM u, comp_constHom, hs]))
  face u i := by
    refine labelledWells.hom_ext ?_ ?_ ?_
    · exact congrArg (· ≫ fillingsι _) (simplexAct_point (SimplexCategory.δ i))
    · exact (simplexAct_cellMap _ _).trans (congrArg (cylinderParameter _ _ ≫ cellMap f ·)
        (Pits.spatial_floor _ _ _ Fin.succAbove_right_injective))
    · exact (simplexAct_cellMap _ _).trans (congrArg (cylinderParameter _ _ ≫ cellMap f ·)
        (Pits.spatial_sheet _ _ _ Fin.succAbove_right_injective))

variable {Y} in
/-- The labels depend on the sheets alone. -/
theorem Colouring.labels_congr {Z' : Stack b} {Y' : Colouring Z' 1} {s : (Discs.Bord 1 b).Obj}
    (hs : Y.bordism 0 = s) (hs' : Y'.bordism 0 = s) {P : Y.Ground} {P' : Y'.Ground}
    {u : Fin (l + 1) → Y.Sheets P} {v : Fin (l + 1) → Y'.Sheets P'}
    (hfloor : (Stack.cell Y.isInside_iUnion u).floor = (Stack.cell Y'.isInside_iUnion v).floor)
    (hsheet : (Stack.cell Y.isInside_iUnion u).sheet = (Stack.cell Y'.isInside_iUnion v).sheet) :
    (Y.labels h₀ hf hc hM hs P).map u = (Y'.labels h₀ hf hc hM hs' P').map v :=
  WellCell.label_ext hf ((fillStates_cell h₀ _ _).trans (fillStates_cell h₀ _ _).symm)
    (congrArg (cylinderParameter _ _ ≫ cellMap f ·) hfloor)
    (congrArg (cylinderParameter _ _ ≫ cellMap f ·) hsheet)

end AdditionalLemmas.CircleCore

end

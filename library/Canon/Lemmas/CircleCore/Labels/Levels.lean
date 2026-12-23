/-
Forgetting a level of a sheet with filled wells.
-/
import Canon.Lemmas.CircleCore.Labels.LongEdges

/-!
# Levels of sheets with filled wells

In a sheet whose wells are filled by states one of the levels between the bottom of the wells and
the top may be forgotten: the lowest surface is then counted with the state, the highest one with
the upper part of the sheet. The endomorphism of the plain sheet stays the same.

## Main results

* `AdditionalLemmas.CircleCore.face_comp_toLabelledWells`, `AdditionalLemmas.CircleCore.face_comp_long`
* `AdditionalLemmas.CircleCore.labelledWells.face_comp_face`: levels may be forgotten in any order.
* `AdditionalLemmas.CircleCore.restrict_comp_toLabelledWells`,
  `AdditionalLemmas.CircleCore.restrict_comp_long`: the same for a change of columns.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Indices

variable {b : ℕ} (i : Fin (b + 2))

theorem δ_succ_comp_first : (SimplexCategory.δ i.succ).op ≫ (SimplexCategory.δ 0).op =
    (SimplexCategory.δ (0 : Fin (b + 3))).op ≫ (SimplexCategory.δ i).op :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.zero_le i))

theorem δ_castSucc_comp_last :
    (SimplexCategory.δ i.castSucc).op ≫ (SimplexCategory.δ (Fin.last (b + 1))).op =
      (SimplexCategory.δ (Fin.last (b + 2))).op ≫ (SimplexCategory.δ i).op :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (Fin.le_last i)).symm

theorem δ_succ_comp_vertex : (SimplexCategory.δ i.succ).op ≫ vertices (b + 1) 0 =
    vertices (b + 2) 0 :=
  congrArg Quiver.Hom.op ((SimplexCategory.const_comp _ _ _).trans
    (congrArg (SimplexCategory.const _ _) (Fin.succAbove_ne_zero_zero i.succ_ne_zero)))

theorem δ_castSucc_comp_vertex : (SimplexCategory.δ i.castSucc).op ≫ vertices (b + 1) (Fin.last _) =
    vertices (b + 2) (Fin.last _) :=
  congrArg Quiver.Hom.op ((SimplexCategory.const_comp _ _ _).trans
    (congrArg (SimplexCategory.const _ _) (Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne)))

end Indices

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} (i : Fin (b + 2))

/-- A step in the second direction of a step there. -/
theorem map_comp_map_step {W : NUpleSimplicialSpace.{u} n} {m : SegalGamma}
    {a b c d : SimplexCategoryᵒᵖ} (y : W ⟶ (grids R).obj (m, a, b)) {s : b ⟶ c} {t : c ⟶ d}
    {r : b ⟶ d} (h : s ≫ t = r) :
    (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ s)) ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ t) =
      y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ r) := by
  rw [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => y ≫ (grids R).map g)
    (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) h))

/-- Forget a level of a sheet with wells and states in them. -/
def labelledWells.face : (labelledWells (b + 1)).space x a ⟶ (labelledWells b).space x a :=
  labelledWells.lift
    (labelledWells.state x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ).op))
    (labelledWells.floor x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i).op))
    (labelledWells.sheet x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.castSucc).op))
    ((map_comp_map_step _ (δ_succ_comp_first i)).trans ((map_comp_map_step _ rfl).symm.trans
      ((congrArg (· ≫ (grids R).map _) (labelledWells.state_upper x a _)).trans
        (map_comp_map_eq (label_comp_step _ _)))))
    ((map_comp_map_eq (label_comp_step _ _).symm).trans
      ((congrArg (· ≫ (grids R).map _) (labelledWells.floor_fold x a _)).trans
        ((map_comp_map_step _ (δ_castSucc_comp_last i).symm).trans (map_comp_map_step _ rfl).symm)))
    ((map_comp_map_step _ (δ_succ_comp_vertex i)).trans (labelledWells.state_low x a _))
    (map_comp_map_eq_constAt (label_comp_step _ _).symm (labelledWells.floor_line x a _)
      (Category.comp_id _))
    ((map_comp_map_step _ (δ_castSucc_comp_vertex i)).trans (labelledWells.sheet_top x a _))
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (labelledWells.state_wall x a _ v)
      (Category.comp_id _))
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (labelledWells.floor_wall x a _ v)
      (Category.comp_id _))
    fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (labelledWells.sheet_wall x a _ v)
      (Category.comp_id _)

@[reassoc]
theorem labelledWells.face_state : labelledWells.face i ≫ labelledWells.state x a b =
    labelledWells.state x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ).op) :=
  rfl

@[reassoc]
theorem labelledWells.face_floor : labelledWells.face i ≫ labelledWells.floor x a b =
    labelledWells.floor x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i).op) :=
  rfl

@[reassoc]
theorem labelledWells.face_sheet : labelledWells.face i ≫ labelledWells.sheet x a b =
    labelledWells.sheet x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.castSucc).op) :=
  rfl

/-- Forget a level of a sheet with filled wells. -/
def filledWells.face : (filledWells (b + 1)).space x a ⟶ (filledWells b).space x a :=
  filledWells.lift
    (filledWells.beside x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ).op))
    (filledWells.whole x a _ ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ.castSucc).op))
    ((map_comp_map_eq (label_comp_step _ _).symm).trans
      ((congrArg (· ≫ (grids R).map _) (filledWells.beside_fold x a _)).trans
        ((map_comp_map_step _ (δ_castSucc_comp_last i.succ).symm).trans
          (map_comp_map_step _ rfl).symm)))
    ((map_comp_map_step _ (δ_succ_comp_vertex i)).trans (filledWells.beside_low x a _))
    (map_comp_map_eq_constAt (label_comp_step _ _).symm (filledWells.beside_line x a _)
      (Category.comp_id _))
    ((map_comp_map_step _ (δ_castSucc_comp_vertex i.succ)).trans (filledWells.whole_top x a _))
    (fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (filledWells.beside_wall x a _ v)
      (Category.comp_id _))
    fun v => map_comp_map_eq_constAt (face_comp_line _ _ _) (filledWells.whole_wall x a _ v)
      (Category.comp_id _)

@[reassoc]
theorem filledWells.face_beside : filledWells.face i ≫ filledWells.beside x a b =
    filledWells.beside x a _ ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ).op) :=
  rfl

@[reassoc]
theorem filledWells.face_whole : filledWells.face i ≫ filledWells.whole x a b =
    filledWells.whole x a _ ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i.succ.castSucc).op) :=
  rfl

/-- The labels after a level is forgotten. -/
theorem face_comp_toLabelledWells : filledWells.face i ≫ toLabelledWells =
    toLabelledWells (R := R) (x := x) (a := a) ≫ labelledWells.face i := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, toLabelledWells_comp_state, filledWells.face_beside_assoc, Category.assoc,
      labelledWells.face_state, toLabelledWells_comp_state_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (label_comp_step _ _).symm
  · rw [Category.assoc, toLabelledWells_comp_floor, filledWells.face_beside_assoc, Category.assoc,
      labelledWells.face_floor, toLabelledWells_comp_floor_assoc]
    simpa only [Category.assoc] using
      (map_comp_map_step _ (δ_succ_comp_first i)).trans (map_comp_map_step _ rfl).symm
  · rw [Category.assoc, toLabelledWells_comp_sheet, filledWells.face_whole_assoc, Category.assoc,
      labelledWells.face_sheet, toLabelledWells_comp_sheet_assoc, ← Fin.succ_castSucc]
    simpa only [Category.assoc] using
      (map_comp_map_step _ (δ_succ_comp_first i.castSucc)).trans (map_comp_map_step _ rfl).symm

/-- The labels after a change of columns. -/
theorem restrict_comp_toLabelledWells {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ toLabelledWells (b := b) =
      toLabelledWells (R := R) (x := x) ≫ ColumnSystem.restrict φ := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, toLabelledWells_comp_state, filledWells.restrict_beside_assoc,
      Category.assoc, labelledWells.restrict_state, toLabelledWells_comp_state_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm
  · rw [Category.assoc, toLabelledWells_comp_floor, filledWells.restrict_beside_assoc,
      Category.assoc, labelledWells.restrict_floor, toLabelledWells_comp_floor_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm
  · rw [Category.assoc, toLabelledWells_comp_sheet, filledWells.restrict_whole_assoc,
      Category.assoc, labelledWells.restrict_sheet, toLabelledWells_comp_sheet_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm

section Columns

variable {a' : SimplexCategory} (φ : a' ⟶ a)

/-- Levels may be forgotten before or after a change of columns. -/
theorem labelledWells.restrict_comp_face :
    ColumnSystem.restrict φ ≫ labelledWells.face (R := R) (x := x) i =
      labelledWells.face i ≫ ColumnSystem.restrict φ := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, face_state, restrict_state_assoc, Category.assoc, restrict_state,
      face_state_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm
  · rw [Category.assoc, face_floor, restrict_floor_assoc, Category.assoc, restrict_floor,
      face_floor_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm
  · rw [Category.assoc, face_sheet, restrict_sheet_assoc, Category.assoc, restrict_sheet,
      face_sheet_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm

theorem filledWells.restrict_comp_face :
    ColumnSystem.restrict φ ≫ filledWells.face (R := R) (x := x) i =
      filledWells.face i ≫ ColumnSystem.restrict φ := by
  refine filledWells.hom_ext ?_ ?_
  · rw [Category.assoc, face_beside, restrict_beside_assoc, Category.assoc, restrict_beside,
      face_beside_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm
  · rw [Category.assoc, face_whole, restrict_whole_assoc, Category.assoc, restrict_whole,
      face_whole_assoc]
    simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm

end Columns

section Order

/-- Two steps of a cell may be forgotten in any order. -/
theorem map_comp_map_δ {W : NUpleSimplicialSpace.{u} n} {m : SegalGamma} {a : SimplexCategoryᵒᵖ}
    {c : ℕ} (y : W ⟶ (grids R).obj (m, a, op ⦋c + 2⦌)) {i j : Fin (c + 2)} (h : i ≤ j)
    {j' i' : Fin (c + 3)} (hj : j' = j.succ) (hi : i' = i.castSucc) :
    (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ j').op)) ≫
      (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i).op) =
        (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ i').op)) ≫
          (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ j).op) := by
  subst hj hi
  exact (map_comp_map_step y (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ h))).trans
    (map_comp_map_step y rfl).symm

variable {i} {j : Fin (b + 2)} (h : i ≤ j)

include h

/-- Two levels may be forgotten in any order. -/
theorem labelledWells.face_comp_face : labelledWells.face j.succ ≫ labelledWells.face i =
    labelledWells.face (R := R) (x := x) (a := a) i.castSucc ≫ labelledWells.face j := by
  refine labelledWells.hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, face_state, face_state_assoc]
    simpa only [Category.assoc] using map_comp_map_δ (labelledWells.state x a _)
      (Fin.succ_le_succ_iff.2 h) rfl (Fin.succ_castSucc i)
  · simp only [Category.assoc, face_floor, face_floor_assoc]
    simpa only [Category.assoc] using map_comp_map_δ (labelledWells.floor x a _) h rfl rfl
  · simp only [Category.assoc, face_sheet, face_sheet_assoc]
    simpa only [Category.assoc] using map_comp_map_δ (labelledWells.sheet x a _)
      (i := i.castSucc) (j := j.castSucc) h (Fin.succ_castSucc j).symm rfl

theorem filledWells.face_comp_face : filledWells.face j.succ ≫ filledWells.face i =
    filledWells.face (R := R) (x := x) (a := a) i.castSucc ≫ filledWells.face j := by
  refine filledWells.hom_ext ?_ ?_
  · simp only [Category.assoc, face_beside, face_beside_assoc]
    simpa only [Category.assoc] using map_comp_map_δ (filledWells.beside x a _)
      (Fin.succ_le_succ_iff.2 h) rfl (Fin.succ_castSucc i)
  · simp only [Category.assoc, face_whole, face_whole_assoc]
    simpa only [Category.assoc] using map_comp_map_δ (filledWells.whole x a _)
      (i := i.succ.castSucc) (j := j.succ.castSucc) (Fin.succ_le_succ_iff.2 h)
        (Fin.succ_castSucc j.succ).symm (congrArg Fin.castSucc (Fin.succ_castSucc i))

end Order

section Long

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} (i : Fin (b + 2))

/-- The long edge of a simplex is that of each of its inner faces. -/
theorem diag_comp_δ : (SimplexCategory.δ i.succ.castSucc).op ≫ (SimplexCategory.diag (b + 2)).op =
    (SimplexCategory.diag (b + 3)).op := by
  refine congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i.castSucc)
  · exact Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i.succ).ne

/-- The endomorphism of the plain sheet stays the same if a level is forgotten. -/
theorem face_comp_long : filledWells.face i ≫ filledWells.long =
    filledWells.long (R := R) (x := x) (a := a) := by
  rw [← cancel_mono (gridCells x a ⦋1⦌), Category.assoc, filledWells.long_comp,
    filledWells.long_comp, filledWells.face_whole_assoc]
  exact (Category.assoc _ _ _).symm.trans (map_comp_map_step _ (diag_comp_δ i))

theorem restrict_comp_long {a' : SimplexCategory} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ filledWells.long (b := b) =
      filledWells.long (R := R) (x := x) ≫ strictGrids.map φ (𝟙 _) := by
  rw [← cancel_mono (gridCells x a' ⦋1⦌), Category.assoc, Category.assoc, filledWells.long_comp,
    map_comp_gridCells, filledWells.long_comp_assoc, filledWells.restrict_whole_assoc, op_id]
  simpa only [Category.assoc] using map_comp_map_eq (face_comp_line _ _ _).symm

end Long

end AdditionalLemmas.CircleCore

end

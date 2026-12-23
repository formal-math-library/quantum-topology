/-
Forgetting a level of a sheet over two families of wells.
-/
import Canon.Lemmas.CircleCore.Columns.PairGrids

/-!
# Levels of sheets over two families of wells

In a sheet over two families of wells one of the levels between the surfaces may be forgotten: the
lowest surface is then counted with the state, the highest one with the upper part of the sheet. The
endomorphisms of the plain sheet stay the same.

## Main definitions

* `AdditionalLemmas.CircleCore.labelledPairs.face i`, `AdditionalLemmas.CircleCore.filledPairs.face i`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The last edge of a face. -/
theorem δ_op_comp_lastEdge {b : ℕ} (i : Fin (b + 2)) :
    (δ i.castSucc.castSucc).op ≫ (lastEdge (b + 1)).op = (lastEdge (b + 2)).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.lt_succ_iff.1 i.2))
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 i.2.le)

theorem δ_op_comp_lastTriangle {b : ℕ} (i : Fin (b + 2)) :
    (δ i.succ.castSucc.castSucc).op ≫ (lastTriangle (b + 1)).op = (lastTriangle (b + 2)).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i.castSucc.castSucc)
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 i.2)
  · exact Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.le_succ_of_le i.2))

/-- A level and the one below the last can be forgotten in any order. -/
theorem δ_comp_last_castSucc {b : ℕ} (i : Fin (b + 2)) :
    (δ i.castSucc.castSucc).op ≫ (δ (Fin.last (b + 1)).castSucc).op =
      (δ (Fin.last (b + 2)).castSucc).op ≫ (δ i.castSucc).op :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ (i := i.castSucc)
    (j := (Fin.last (b + 1)).castSucc)
    (Fin.le_last i)).symm

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} (i : Fin (b + 2))

/-- Forget a level of a sheet over two families of wells. -/
def labelledPairs.face : (labelledPairs (b + 1)).space x a ⟶ (labelledPairs b).space x a :=
  lift (v := state x a _ ≫ stepMap (𝟙 _) (δ i.succ).op) (l := floor x a _ ≫ stepMap (𝟙 _) (δ i).op)
    (q := lower x a _ ≫ stepMap (𝟙 _) (δ i.castSucc).op)
    (z := sheet x a _ ≫ stepMap (𝟙 _) (δ i.castSucc.castSucc).op)
    (r := rim x a _ ≫ stepMap (𝟙 _) (δ i.castSucc).op)
    (s := side x a _ ≫ stepMap (𝟙 _) (δ i.castSucc.castSucc).op)
    ((state_wall x a _).map rfl) ((floor_wall x a _).map rfl) ((lower_wall x a _).map rfl)
    ((sheet_wall x a _).map rfl) ((rim_wall x a _).map rfl) ((side_wall x a _).map rfl)
    (faces_eq (comp_stepMap_eq (state_upper x a _) (𝟙 _) (δ i).op rfl rfl rfl rfl) rfl
      (δ_succ_comp_first i) rfl rfl)
    (faces_eq (comp_stepMap_eq (lower_floor x a _) (𝟙 _) (δ i).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i) rfl rfl)
    (faces_eq (comp_stepMap_eq (sheet_lower x a _) (𝟙 _) (δ i.castSucc).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i.castSucc) rfl rfl)
    (faces_eq (comp_stepMap_eq (rim_lower x a _) (𝟙 _) (δ i.castSucc).op rfl rfl rfl rfl)
      (id_comm _).symm (id_comm _) (id_comm _).symm (id_comm _))
    (faces_eq (rim_last x a _) rfl (δ_castSucc_comp_vertex i) rfl (δ_castSucc_comp_vertex i))
    (faces_eq (comp_stepMap_eq (side_rim x a _) (𝟙 _) (δ i.castSucc).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i.castSucc) rfl rfl)
    (faces_eq (side_last x a _) rfl (δ_op_comp_lastEdge i) rfl (δ_op_comp_lastEdge i))
    (faces_eq_constAt (state_low x a _) rfl (δ_succ_comp_vertex i))
    (faces_eq_constAt (comp_stepMap_eq_constAt (floor_line x a _) (𝟙 _) (δ i).op rfl rfl
      (Category.comp_id _)) (id_comm _).symm (id_comm _))
    (faces_eq_constAt (lower_top x a _) (Category.id_comp _) (δ_castSucc_comp_vertex i))
    (faces_eq_constAt (sheet_top x a _) rfl (δ_castSucc_comp_vertex i.castSucc))
    (faces_eq_constAt (comp_stepMap_eq_constAt (rim_line x a _) (𝟙 _) (δ i.castSucc).op rfl rfl
      (Category.comp_id _)) (id_comm _).symm (id_comm _))

/-- Forget a level of a filled sheet over two families of wells. -/
def filledPairs.face : (filledPairs (b + 1)).space x a ⟶ (filledPairs b).space x a :=
  lift (l := floor x a _ ≫ stepMap (𝟙 _) (δ i.succ).op)
    (q := lower x a _ ≫ stepMap (𝟙 _) (δ i.succ.castSucc).op)
    (z := sheet x a _ ≫ stepMap (𝟙 _) (δ i.succ.castSucc.castSucc).op)
    (r := rim x a _ ≫ stepMap (𝟙 _) (δ i.succ.castSucc).op)
    (s := side x a _ ≫ stepMap (𝟙 _) (δ i.succ.castSucc.castSucc).op)
    (t := turn x a _) (c := column x a _)
    ((floor_wall x a _).map rfl) ((lower_wall x a _).map rfl) ((sheet_wall x a _).map rfl)
    ((rim_wall x a _).map rfl) ((side_wall x a _).map rfl) (turn_wall x a _) (column_wall x a _)
    (faces_eq (comp_stepMap_eq (lower_floor x a _) (𝟙 _) (δ i.succ).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i.succ) rfl rfl)
    (faces_eq (comp_stepMap_eq (sheet_lower x a _) (𝟙 _) (δ i.succ.castSucc).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i.succ.castSucc) rfl rfl)
    (faces_eq (comp_stepMap_eq (rim_lower x a _) (𝟙 _) (δ i.succ.castSucc).op rfl rfl rfl rfl)
      (id_comm _).symm (id_comm _) (id_comm _).symm (id_comm _))
    (faces_eq (rim_last x a _) rfl (δ_castSucc_comp_vertex i.succ) rfl
      (δ_castSucc_comp_vertex i.succ))
    (faces_eq (comp_stepMap_eq (side_rim x a _) (𝟙 _) (δ i.succ.castSucc).op rfl rfl rfl rfl) rfl
      (δ_castSucc_comp_last i.succ.castSucc) rfl rfl)
    (faces_eq (side_last x a _) rfl (δ_op_comp_lastEdge i.succ) rfl (δ_op_comp_lastEdge i.succ))
    ((turn_right x a _).trans (comp_stepMap_of_eq rfl (ofFun ![1, 0]) _ (Category.id_comp _)
      (congrArg (· ≫ (σ 1).op) (diag_comp_δ i))))
    ((turn_left x a _).trans (comp_stepMap_of_eq rfl (ofFun ![0, 1]) _ (Category.id_comp _)
      (congrArg (· ≫ (σ 0).op) (diag_comp_δ i))))
    ((turn_two x a _).trans (comp_stepMap_of_eq rfl (ofFun ![1, 0]) _ (Category.id_comp _)
      (diag_comp_δ i)))
    ((turn_one x a _).trans (comp_stepMap_of_eq rfl (𝟙 _) _ rfl (diag_comp_δ i)))
    ((turn_zero x a _).trans (comp_stepMap_of_eq rfl (𝟙 _) _ rfl (diag_comp_δ i)))
    (column_three x a _)
    ((column_one x a _).trans (comp_stepMap_of_eq rfl (𝟙 _) _ rfl (δ_op_comp_lastTriangle i)))
    ((column_zero x a _).trans (comp_stepMap_of_eq rfl (𝟙 _) _ rfl (δ_op_comp_lastTriangle i)))
    (faces_eq_constAt (floor_low x a _) rfl (δ_succ_comp_vertex i))
    (faces_eq_constAt (comp_stepMap_eq_constAt (floor_line x a _) (𝟙 _) (δ i.succ).op rfl rfl
      (Category.comp_id _)) (id_comm _).symm (id_comm _))
    (faces_eq_constAt (lower_top x a _) (Category.id_comp _) (δ_castSucc_comp_vertex i.succ))
    (faces_eq_constAt (sheet_top x a _) rfl (δ_castSucc_comp_vertex i.succ.castSucc))
    (faces_eq_constAt (rim_low x a _) rfl (δ_succ_comp_vertex i.castSucc))
    (faces_eq_constAt (comp_stepMap_eq_constAt (rim_line x a _) (𝟙 _) (δ i.succ.castSucc).op rfl rfl
      (Category.comp_id _)) (id_comm _).symm (id_comm _))

theorem face_comp_toLabelledPairs : filledPairs.face i ≫ toLabelledPairs =
    toLabelledPairs (R := R) (x := x) (a := a) ≫ labelledPairs.face i :=
  labelledPairs.hom_ext
    (faces_eq (y := filledPairs.floor x a _) rfl (id_comm _).symm (id_comm _) rfl rfl)
    (faces_eq (y := filledPairs.floor x a _) rfl rfl (δ_succ_comp_first i) rfl rfl)
    (faces_eq (y := filledPairs.lower x a _) rfl rfl (δ_succ_comp_first i.castSucc) rfl rfl)
    (faces_eq (y := filledPairs.sheet x a _) rfl rfl (δ_succ_comp_first i.castSucc.castSucc) rfl
      rfl)
    (faces_eq (y := filledPairs.rim x a _) rfl rfl (δ_succ_comp_first i.castSucc) rfl rfl)
    (faces_eq (y := filledPairs.side x a _) rfl rfl (δ_succ_comp_first i.castSucc.castSucc) rfl rfl)

namespace labelledPairs

theorem face_comp_left : face i ≫ left = left (R := R) (x := x) (a := a) ≫ labelledWells.face i :=
  labelledWells.hom_ext (faces_eq (y := state x a _) rfl (id_comm _).symm (id_comm _) rfl rfl)
    (faces_eq (y := rim x a _) rfl rfl (δ_castSucc_comp_last i) rfl rfl)
    (faces_eq (y := side x a _) rfl rfl (δ_comp_last_castSucc i) rfl rfl)

end labelledPairs

namespace filledPairs

theorem face_comp_right : face i ≫ right = right (R := R) (x := x) (a := a) ≫ filledWells.face i :=
  filledWells.hom_ext (faces_eq (y := floor x a _) rfl (id_comm _).symm (id_comm _) rfl rfl)
    (faces_eq (y := lower x a _) rfl (id_comm _).symm (id_comm _) rfl rfl)

theorem face_comp_left : face i ≫ left = left (R := R) (x := x) (a := a) ≫ filledWells.face i :=
  filledWells.hom_ext (faces_eq (y := rim x a _) rfl rfl (δ_castSucc_comp_last i.succ) rfl rfl)
    (faces_eq (y := side x a _) rfl rfl (δ_comp_last_castSucc i.succ) rfl rfl)

theorem face_comp_both : face i ≫ both = both (R := R) (x := x) (a := a) ≫ filledWells.face i :=
  filledWells.hom_ext (faces_eq (y := floor x a _) rfl (id_comm _).symm (id_comm _) rfl rfl)
    (faces_eq (y := sheet x a _) rfl rfl (δ_comp_last_castSucc i.succ) rfl rfl)

/-- The endomorphisms of the plain sheet stay the same if a level is forgotten. -/
theorem face_comp_grid {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
    :
    face i ≫ grid = grid (R := R) (x := x) (a := a) :=
  rfl

end filledPairs

end AdditionalLemmas.CircleCore

end

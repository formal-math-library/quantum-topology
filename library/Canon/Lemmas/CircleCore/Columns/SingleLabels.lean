/-
Sheets over two families of wells one of which is empty.
-/
import Canon.Lemmas.CircleCore.Columns.Families

/-!
# One empty family of wells

A sheet over one family of wells is a sheet over two families one of which is empty. If the right
family is empty, the sheet has passed it at the highest level of the surfaces; if the left one is
empty, it has passed the right one at its top.

## Main definitions

* `AdditionalLemmas.CircleCore.labelledWells.plain`: the plain sheet without wells.
* `AdditionalLemmas.CircleCore.labelledPairs.ofLeft`, `AdditionalLemmas.CircleCore.labelledPairs.ofRight`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Indices

variable (b : ℕ)

/-- The last vertex, doubled and left out again. -/
theorem σ_last_op_comp_δ_last_op : (σ (Fin.last b)).op ≫ (δ (Fin.last (b + 1))).op = 𝟙 _ :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := Fin.last b))

theorem σ_castSucc_op_comp_δ_last_op : (σ (Fin.last b).castSucc).op ≫ (δ (Fin.last (b + 2))).op =
    (δ (Fin.last (b + 1))).op ≫ (σ (Fin.last b)).op :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_of_gt (i := Fin.last (b + 1)) (j := Fin.last b)
    (Fin.castSucc_lt_last _))

theorem σ_op_comp_last {b : ℕ} (i : Fin (b + 1)) :
    (σ i).op ≫ vertices (b + 1) (Fin.last _) = vertices b (Fin.last _) :=
  op_comp_vertices _ (Fin.predAbove_right_last)

theorem σ_op_comp_first {b : ℕ} (i : Fin (b + 1)) : (σ i).op ≫ vertices (b + 1) 0 = vertices b 0 :=
  op_comp_vertices _ (Fin.predAbove_right_zero (i := i))

theorem σ_last_op_comp_lastEdge (b : ℕ) : (σ (Fin.last (b + 1))).op ≫ (lastEdge (b + 1)).op =
    vertices (b + 1) (Fin.last _) ≫ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.predAbove_castSucc_self _
  · exact Fin.predAbove_right_last

end Indices

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

/-- A face of a degeneracy. -/
theorem faces_eq_self {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    (y : W ⟶ (grids R).obj (m, op a, b))
    {t : m ⟶ m'} {t₀ : m' ⟶ m} {s : b ⟶ b'} {s₀ : b' ⟶ b} (h : t ≫ t₀ = 𝟙 _) (h' : s ≫ s₀ = 𝟙 _) :
    (y ≫ stepMap t s) ≫ stepMap t₀ s₀ = y := by
  rw [stepMap_stepMap, h, h']
  exact (congrArg (y ≫ ·) ((grids R).map_id _)).trans (Category.comp_id y)

variable (x a b W) in
/-- The plain sheet, without wells. -/
def labelledWells.plain : W ⟶ (labelledWells b).space x a :=
  lift (constAt x SegalGamma.collapse _ _ _) (constAt x (SegalGamma.insertion 0) _ _ _)
    (constAt x (𝟙 _) _ _ _)
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (Eq.trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))) (constAt_comp_stepMap x _ _ (𝟙 _)).symm))
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (Eq.trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))) (constAt_comp_stepMap x _ (𝟙 _) _).symm))
    (constAt_comp_stepMap x _ (𝟙 _) _)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))
    (constAt_comp_stepMap x _ (𝟙 _) _) isWalled_constAt isWalled_constAt isWalled_constAt

namespace labelledPairs

/-- A sheet over one family of wells, as the left one. -/
def ofLeft : (labelledWells b).space x a ⟶ (labelledPairs b).space x a :=
  lift (v := labelledWells.state x a b ≫ stepMap (ofFun ![1]) (𝟙 _))
    (l := labelledWells.floor x a b ≫ stepMap (ofFun ![1, 2]) (𝟙 _))
    (q := labelledWells.floor x a b ≫ stepMap (𝟙 _) (σ (Fin.last b)).op)
    (z := labelledWells.sheet x a b ≫ stepMap (𝟙 _) (σ (Fin.last b).castSucc).op)
    (r := labelledWells.floor x a b ≫ stepMap (𝟙 _) (σ (Fin.last b)).op)
    (s := labelledWells.sheet x a b ≫ stepMap (𝟙 _) (σ (Fin.last b).castSucc).op)
    (IsWalled.map (labelledWells.state_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.floor_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.floor_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.sheet_wall x a b) rfl)
    (IsWalled.map (labelledWells.floor_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.sheet_wall x a b) rfl)
    (faces_eq (comp_stepMap_eq (labelledWells.state_upper x a b) (ofFun ![1]) (𝟙 _) (id_comm _).symm
      (id_comm _) rfl rfl) rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := labelledWells.floor x a b) rfl (Category.id_comp _) (σ_last_op_comp_δ_last_op b)
      (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (comp_stepMap_eq (labelledWells.floor_fold x a b) (𝟙 _) (σ (Fin.last b)).op rfl rfl
      rfl
      (σ_castSucc_op_comp_δ_last_op b).symm).symm rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    rfl rfl
    (faces_eq (comp_stepMap_eq (labelledWells.floor_fold x a b) (𝟙 _) (σ (Fin.last b)).op rfl rfl
      rfl
      (σ_castSucc_op_comp_δ_last_op b).symm).symm rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    rfl
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.state_low x a b) (ofFun ![1]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (labelledWells.floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.floor_line x a b) (𝟙 _)
      (vertices _ (Fin.last _)) rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (σ_op_comp_last _))
    (faces_eq_constAt (labelledWells.sheet_top x a b) rfl (σ_op_comp_last _))
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.floor_line x a b) (𝟙 _)
      (σ (Fin.last b)).op rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (Category.comp_id _))

/-- A sheet over one family of wells, as the right one. -/
def ofRight (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) :
    (labelledWells b).space x a ⟶ (labelledPairs b).space x a :=
  lift (v := labelledWells.state x a b ≫ stepMap (ofFun ![2]) (𝟙 _))
    (l := labelledWells.floor x a b ≫ stepMap (ofFun ![1, 3]) (𝟙 _))
    (q := labelledWells.sheet x a b ≫ stepMap (ofFun ![1]) (𝟙 _))
    (z := labelledWells.sheet x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1))).op)
    (r := constAt x (ofFun ![1]) _ _ _) (s := constAt x (𝟙 _) _ _ _)
    (IsWalled.map (labelledWells.state_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.floor_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.sheet_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (labelledWells.sheet_wall x a b) rfl)
    isWalled_constAt isWalled_constAt
    (faces_eq (comp_stepMap_eq (labelledWells.state_upper x a b) (ofFun ![2]) (𝟙 _) (id_comm _).symm
      (id_comm _) rfl rfl) rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (comp_stepMap_eq (labelledWells.floor_fold x a b) (ofFun ![1]) (𝟙 _) rfl rfl
      (id_comm _).symm (id_comm _)).symm rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := labelledWells.sheet x a b) rfl (Category.comp_id _)
      (σ_last_op_comp_δ_last_op (b + 1)) (SegalGamma.hom_ext (by decide)) rfl)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans ((stepMap_stepMap _ _ _ _ _).trans
      (comp_stepMap_zero hR₀ _ (by decide) _ (by decide))).symm)
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (faces_eq_constAt (comp_stepMap_eq_constAt
      (labelledWells.sheet_top x a b) (ofFun ![1]) (𝟙 _) rfl rfl (id_comm _).symm) (id_comm _)
        (id_comm _).symm).symm)
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (Eq.trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))) (constAt_comp_stepMap x _ _ (𝟙 _)).symm))
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (faces_eq_constAt (comp_stepMap_eq_constAt
      (labelledWells.sheet_top x a b) (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op rfl rfl rfl) rfl
        (σ_last_op_comp_lastEdge _)).symm)
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.state_low x a b) (ofFun ![2]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (labelledWells.floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (labelledWells.sheet_top x a b) (SegalGamma.hom_ext (by decide))
      (Category.id_comp _))
    (faces_eq_constAt (labelledWells.sheet_top x a b) rfl (σ_op_comp_last _))
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))

variable {hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)}

theorem ofLeft_comp_left : ofLeft ≫ left = 𝟙 ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    (faces_eq_self (labelledWells.state x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.floor x a b) rfl (σ_last_op_comp_δ_last_op b))
    (faces_eq_self (labelledWells.sheet x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := (Fin.last b).castSucc))))

theorem ofLeft_comp_both : ofLeft ≫ both = 𝟙 ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    (faces_eq_self (labelledWells.state x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.floor x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.sheet x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := (Fin.last b).castSucc))))

include hR₀ in
theorem ofLeft_comp_right : ofLeft ≫ right = labelledWells.plain x a b
    ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    ((stepMap_stepMap _ _ _ _ _).trans (comp_stepMap_zero hR₀ _ (by decide) _ (by decide)))
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.floor_line x a b) (ofFun ![1]) (𝟙 _)
      rfl rfl
      (SegalGamma.hom_ext (by decide))) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (comp_stepMap_eq_constAt (labelledWells.floor_line x a b) (𝟙 _)
      (σ (Fin.last b)).op rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (Category.comp_id _))

theorem ofRight_comp_right : ofRight hR₀ ≫ right = 𝟙 ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    (faces_eq_self (labelledWells.state x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.floor x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.sheet x a b) (SegalGamma.hom_ext (by decide)) rfl)

theorem ofRight_comp_both : ofRight hR₀ ≫ both = 𝟙 ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    (faces_eq_self (labelledWells.state x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.floor x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (labelledWells.sheet x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := Fin.last (b + 1)))))

theorem ofRight_comp_left :
    ofRight hR₀ ≫ left = labelledWells.plain x a b ((labelledWells b).space x a) :=
  labelledWells.hom_ext
    ((stepMap_stepMap _ _ _ _ _).trans (comp_stepMap_zero hR₀ _ (by decide) _ (by decide)))
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))
    (constAt_comp_stepMap x _ (𝟙 _) _)

end labelledPairs

end AdditionalLemmas.CircleCore

end

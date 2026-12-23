/-
Filled sheets over two families of wells one of which is empty.
-/
import Canon.Lemmas.CircleCore.Columns.Lifts
import Canon.Lemmas.CircleCore.Columns.PairGrids
import Canon.Lemmas.CircleCore.Columns.SingleLabels

/-!
# One empty family of filled wells

If one of two families of wells is empty, the endomorphism of the plain sheet that it gives is the
identity.

## Main results

* `AdditionalLemmas.CircleCore.filledPairs.ofLeft_comp_grid`,
  `AdditionalLemmas.CircleCore.filledPairs.ofRight_comp_grid`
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

theorem σ_last_op_comp_diag : (σ (Fin.last b)).op ≫ (SimplexCategory.diag (b + 1)).op =
    (SimplexCategory.diag b).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.predAbove_right_zero (i := Fin.last b)
  · exact Fin.predAbove_right_last

theorem σ_castSucc_op_comp_lastTriangle :
    (σ (Fin.last (b + 1)).castSucc).op ≫ (lastTriangle (b + 1)).op = (lastTriangle b).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.predAbove_right_zero (i := (Fin.last (b + 1)).castSucc)
  · exact Fin.predAbove_succ_self (Fin.last (b + 1)).castSucc
  · exact Fin.predAbove_right_last

theorem σ_last_op_comp_lastTriangle : (σ (Fin.last (b + 2))).op ≫ (lastTriangle (b + 1)).op =
    (σ 1 ≫ SimplexCategory.diag (b + 2)).op := by
  refine congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun j => ?_)))
  fin_cases j
  · exact Fin.predAbove_right_zero (i := Fin.last (b + 2))
  · exact Fin.predAbove_castSucc_self (Fin.last (b + 2))
  · exact Fin.predAbove_right_last

theorem lastTriangle_op_comp_δ_two :
    (lastTriangle b).op ≫ (δ 2).op = (δ (Fin.last _)).op ≫ (SimplexCategory.diag (b + 1)).op :=
  (δ_last_op_comp_diag b).symm

theorem σ_succ_op_comp_δ_zero_op {b : ℕ} (j : Fin (b + 1)) :
    (σ j.succ).op ≫ (δ 0).op = (δ 0).op ≫ (σ j).op :=
  congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_of_le (i := 0) (j := j) (Fin.zero_le _))

end Indices

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

variable (x a b W) in
/-- The plain sheet, without wells. -/
def filledWells.plain : W ⟶ (filledWells b).space x a :=
  lift (constAt x (SegalGamma.insertion 0) _ _ _) (constAt x (𝟙 _) _ _ _)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (Eq.trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))) (constAt_comp_stepMap x _ (𝟙 _) _).symm))
    (constAt_comp_stepMap x _ (𝟙 _) _)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))
    (constAt_comp_stepMap x _ (𝟙 _) _) isWalled_constAt isWalled_constAt

theorem plain_comp_toLabelledWells :
    filledWells.plain x a b W ≫ toLabelledWells = labelledWells.plain x a b W :=
  labelledWells.hom_ext ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide)))) (constAt_comp_stepMap x _ (𝟙 _) _)
    (constAt_comp_stepMap x _ (𝟙 _) _)

namespace filledPairs

/-- A filled sheet over one family of wells, as the left one. -/
def ofLeft : (filledWells b).space x a ⟶ (filledPairs b).space x a :=
  lift (l := filledWells.beside x a b ≫ stepMap (ofFun ![1, 2]) (𝟙 _))
    (q := filledWells.beside x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1))).op)
    (z := filledWells.whole x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1)).castSucc).op)
    (r := filledWells.beside x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1))).op)
    (s := filledWells.whole x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 1)).castSucc).op)
    (t := filledWells.beside x a b ≫ stepMap (𝟙 _) (σ 0 ≫ SimplexCategory.diag (b + 1)).op)
    (c := filledWells.whole x a b ≫ stepMap (𝟙 _) (σ 0 ≫ lastTriangle b).op)
    (IsWalled.map (filledWells.beside_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.beside_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) rfl)
    (IsWalled.map (filledWells.beside_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) rfl)
    (IsWalled.map (filledWells.beside_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) rfl)
    (faces_eq (y := filledWells.beside x a b) rfl (Category.id_comp _)
      (σ_last_op_comp_δ_last_op (b + 1)) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (comp_stepMap_eq (filledWells.beside_fold x a b) (𝟙 _) (σ (Fin.last (b + 1))).op rfl
      rfl
      rfl (σ_castSucc_op_comp_δ_last_op (b + 1)).symm).symm rfl rfl (SegalGamma.hom_ext (by decide))
        rfl)
    rfl rfl
    (faces_eq (comp_stepMap_eq (filledWells.beside_fold x a b) (𝟙 _) (σ (Fin.last (b + 1))).op rfl
      rfl
      rfl (σ_castSucc_op_comp_δ_last_op (b + 1)).symm).symm rfl rfl (SegalGamma.hom_ext (by decide))
        rfl)
    rfl
    ((faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (𝟙 _)
      (σ 0 ≫ SimplexCategory.diag (b + 1)).op rfl (Category.id_comp _) rfl)
        (SegalGamma.hom_ext (by decide))
        (Category.comp_id _)).trans (Eq.symm (faces_eq_constAt (comp_stepMap_eq_constAt
          (filledWells.beside_line x a b) (𝟙 _) ((σ (Fin.last (b + 1))).op ≫
            (σ 1 ≫ SimplexCategory.diag (b + 2)).op) rfl (Category.id_comp _) rfl)
              (SegalGamma.hom_ext (by decide)) rfl)))
    (faces_eq (y := filledWells.beside x a b) (γ := ofFun ![0, 1])
      (β := (σ 0 ≫ SimplexCategory.diag (b + 1)).op) rfl (Category.id_comp _) (Category.comp_id _)
        (Category.id_comp _) (congrArg (· ≫ (σ 0).op) (σ_last_op_comp_diag (b + 1))))
    ((faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_low x a b) (𝟙 _)
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op rfl rfl (ξ' := ofFun ![1])
        (SegalGamma.hom_ext (by decide)))
        rfl (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))).trans (Eq.symm (faces_eq_constAt
          (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (ofFun ![1])
            ((σ (Fin.last (b + 1))).op ≫ (SimplexCategory.diag (b + 2)).op) rfl (Category.id_comp _)
              (Category.id_comp _)) (SegalGamma.hom_ext (by decide)) rfl)))
    (faces_eq (y := filledWells.beside x a b) rfl rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl (σ_last_op_comp_diag (b + 1)))
    (faces_eq (y := filledWells.beside x a b) rfl rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl (σ_last_op_comp_diag (b + 1)))
    (faces_eq (comp_stepMap_eq (filledWells.beside_fold x a b) (𝟙 _)
      (σ 0 ≫ SimplexCategory.diag (b + 1)).op rfl rfl rfl
        (congrArg (· ≫ (σ 0).op) (lastTriangle_op_comp_δ_two b)).symm).symm rfl
          (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (SegalGamma.hom_ext (by decide))
            rfl)
    (faces_eq (y := filledWells.whole x a b) rfl rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl (σ_castSucc_op_comp_lastTriangle b))
    (faces_eq (y := filledWells.whole x a b) rfl rfl
      (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl (σ_castSucc_op_comp_lastTriangle b))
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_low x a b) (ofFun ![1, 2]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (filledWells.beside_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (𝟙 _)
      (vertices _ (Fin.last _)) rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (σ_op_comp_last _))
    (faces_eq_constAt (filledWells.whole_top x a b) rfl (σ_op_comp_last _))
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_low x a b) (𝟙 _) (𝟙 _) rfl rfl
      (SegalGamma.hom_ext (by decide))) rfl (σ_op_comp_first _))
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (𝟙 _)
      (σ (Fin.last (b + 1))).op rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (Category.comp_id _))

variable (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

/-- A filled sheet over one family of wells, as the right one. -/
def ofRight : (filledWells b).space x a ⟶ (filledPairs b).space x a :=
  lift (l := filledWells.beside x a b ≫ stepMap (ofFun ![1, 3]) (𝟙 _))
    (q := filledWells.whole x a b ≫ stepMap (ofFun ![1]) (𝟙 _))
    (z := filledWells.whole x a b ≫ stepMap (𝟙 _) (σ (Fin.last (b + 2))).op)
    (r := constAt x (ofFun ![1]) _ _ _) (s := constAt x (𝟙 _) _ _ _)
    (t := filledWells.whole x a b ≫ stepMap (ofFun ![1]) (σ 1 ≫ SimplexCategory.diag (b + 2)).op)
    (c := filledWells.whole x a b ≫ stepMap (𝟙 _) (σ 1 ≫ σ 1 ≫ SimplexCategory.diag (b + 2)).op)
    (IsWalled.map (filledWells.beside_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) rfl) isWalled_constAt isWalled_constAt
    (IsWalled.map (filledWells.whole_wall x a b) (SegalGamma.hom_ext (by decide)))
    (IsWalled.map (filledWells.whole_wall x a b) rfl)
    (faces_eq (comp_stepMap_eq (filledWells.beside_fold x a b) (ofFun ![1]) (𝟙 _) rfl rfl
      (id_comm _).symm (id_comm _)).symm rfl rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledWells.whole x a b) rfl (Category.comp_id _)
      (σ_last_op_comp_δ_last_op (b + 2)) (SegalGamma.hom_ext (by decide)) rfl)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans ((stepMap_stepMap _ _ _ _ _).trans
      (comp_stepMap_zero hR₀ _ (by decide) _ (by decide))).symm)
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (faces_eq_constAt (comp_stepMap_eq_constAt
      (filledWells.whole_top x a b) (ofFun ![1]) (𝟙 _) rfl rfl (id_comm _).symm) (id_comm _)
        (id_comm _).symm).symm)
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (Eq.trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))) (constAt_comp_stepMap x _ _ (𝟙 _)).symm))
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (faces_eq_constAt (comp_stepMap_eq_constAt
      (filledWells.whole_top x a b) (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op rfl rfl rfl) rfl
        (σ_last_op_comp_lastEdge _)).symm)
    (faces_eq (y := filledWells.whole x a b) (γ := 𝟙 _)
      (β := (σ 1 ≫ SimplexCategory.diag (b + 2)).op) rfl (SegalGamma.hom_ext (by decide))
        (Category.comp_id _) (SegalGamma.hom_ext (by decide)) (Category.id_comp _))
    (((stepMap_stepMap _ _ _ _ _).trans (comp_stepMap_zero (x := x) (ξ := ofFun ![0]) hR₀ _
      (by decide) _
      (by decide))).trans ((stepMap_stepMap _ _ _ _ _).trans
        (comp_stepMap_zero hR₀ _ (by decide) _ (by decide))).symm)
    (faces_eq (y := filledWells.whole x a b) (γ := ofFun ![1])
      (β := (SimplexCategory.diag (b + 2)).op) rfl (Category.comp_id _)
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (SegalGamma.hom_ext (by decide))
          (Category.id_comp _))
    (faces_eq (y := filledWells.whole x a b) (γ := ofFun ![1])
      (β := (SimplexCategory.diag (b + 2)).op) rfl (Category.comp_id _)
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (Category.comp_id _)
          (Category.id_comp _))
    ((faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.whole_top x a b) (ofFun ![1])
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op rfl rfl (id_comm _).symm) (id_comm _)
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))).trans
          (constAt_comp_stepMap x _ (𝟙 _) _).symm)
    (faces_eq (y := filledWells.whole x a b) (γ := 𝟙 _)
      (β := (σ 1 ≫ SimplexCategory.diag (b + 2)).op) rfl rfl
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (SegalGamma.hom_ext (by decide))
          (Category.comp_id _))
    (faces_eq (y := filledWells.whole x a b) (γ := 𝟙 _)
      (β := (σ 1 ≫ SimplexCategory.diag (b + 2)).op) rfl rfl
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl (σ_last_op_comp_lastTriangle b))
    ((faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.whole_top x a b) (𝟙 _)
      (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op rfl rfl rfl) rfl
        (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl))).trans
          (constAt_comp_stepMap x _ (𝟙 _) _).symm)
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_low x a b) (ofFun ![1, 3]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (filledWells.beside_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (filledWells.whole_top x a b) (SegalGamma.hom_ext (by decide))
      (Category.id_comp _))
    (faces_eq_constAt (filledWells.whole_top x a b) rfl (σ_op_comp_last _))
    (constAt_comp_stepMap x _ (𝟙 _) _)
    ((constAt_comp_stepMap x _ _ (𝟙 _)).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))

theorem ofLeft_comp_toLabelledPairs : ofLeft ≫ toLabelledPairs =
    toLabelledWells (R := R) (x := x) (a := a) (b := b) ≫ labelledPairs.ofLeft :=
  labelledPairs.hom_ext
    (faces_eq (y := filledWells.beside x a b) (γ := ofFun ![0, 1]) (β := 𝟙 _) rfl
      (SegalGamma.hom_ext (by decide)) rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledWells.beside x a b) rfl (id_comm _) (id_comm _).symm rfl rfl)
    (faces_eq (y := filledWells.beside x a b) rfl rfl (σ_succ_op_comp_δ_zero_op (Fin.last b)) rfl
      rfl)
    (faces_eq (y := filledWells.whole x a b) rfl rfl (σ_succ_op_comp_δ_zero_op
      (Fin.last b).castSucc) rfl
      rfl)
    (faces_eq (y := filledWells.beside x a b) rfl rfl (σ_succ_op_comp_δ_zero_op (Fin.last b)) rfl
      rfl)
    (faces_eq (y := filledWells.whole x a b) rfl rfl (σ_succ_op_comp_δ_zero_op
      (Fin.last b).castSucc) rfl
      rfl)

theorem ofRight_comp_toLabelledPairs : ofRight hR₀ ≫ toLabelledPairs =
    toLabelledWells (R := R) (x := x) (a := a) (b := b) ≫ labelledPairs.ofRight hR₀ :=
  labelledPairs.hom_ext
    (faces_eq (y := filledWells.beside x a b) (γ := ofFun ![0, 2]) (β := 𝟙 _) rfl
      (SegalGamma.hom_ext (by decide)) rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledWells.beside x a b) rfl (id_comm _) (id_comm _).symm rfl rfl)
    (faces_eq (y := filledWells.whole x a b) rfl (id_comm _) (id_comm _).symm rfl rfl)
    (faces_eq (y := filledWells.whole x a b) rfl rfl (σ_succ_op_comp_δ_zero_op (Fin.last (b + 1)))
      rfl
      rfl)
    (constAt_comp_stepMap x _ (𝟙 _) _) (constAt_comp_stepMap x _ (𝟙 _) _)

theorem ofLeft_comp_left : ofLeft ≫ left = 𝟙 ((filledWells b).space x a) :=
  filledWells.hom_ext
    (faces_eq_self (filledWells.beside x a b) rfl (σ_last_op_comp_δ_last_op (b + 1)))
    (faces_eq_self (filledWells.whole x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := (Fin.last (b + 1)).castSucc))))

theorem ofLeft_comp_both : ofLeft ≫ both = 𝟙 ((filledWells b).space x a) :=
  filledWells.hom_ext
    (faces_eq_self (filledWells.beside x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (filledWells.whole x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (i := (Fin.last (b + 1)).castSucc))))

theorem ofLeft_comp_right : ofLeft ≫ right = filledWells.plain x a b ((filledWells b).space x a) :=
  filledWells.hom_ext
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (ofFun ![1]) (𝟙 _)
      rfl rfl
      (SegalGamma.hom_ext (by decide))) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (comp_stepMap_eq_constAt (filledWells.beside_line x a b) (𝟙 _)
      (σ (Fin.last (b + 1))).op rfl (Category.id_comp _) rfl) (SegalGamma.hom_ext (by decide))
        (Category.comp_id _))

theorem ofRight_comp_right : ofRight hR₀ ≫ right = 𝟙 ((filledWells b).space x a) :=
  filledWells.hom_ext
    (faces_eq_self (filledWells.beside x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (filledWells.whole x a b) (SegalGamma.hom_ext (by decide)) rfl)

theorem ofRight_comp_both : ofRight hR₀ ≫ both = 𝟙 ((filledWells b).space x a) :=
  filledWells.hom_ext
    (faces_eq_self (filledWells.beside x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_self (filledWells.whole x a b) rfl
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (i := Fin.last (b + 2)))))

theorem ofRight_comp_left :
    ofRight hR₀ ≫ left = filledWells.plain x a b ((filledWells b).space x a) :=
  filledWells.hom_ext
    ((constAt_comp_stepMap x _ (𝟙 _) _).trans (congrArg (constAt x · _ _ _)
      (SegalGamma.hom_ext (by decide))))
    (constAt_comp_stepMap x _ (𝟙 _) _)

section Grids

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
  (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

/-- The right endomorphism is the identity. -/
theorem ofLeft_comp_grid : ofLeft ≫ grid =
    filledWells.long (x := x) (a := a) (b := b) ≫ strictGrids.map (𝟙 _) (σ 0) := by
  have h : ofLeft ≫ column x a b =
      filledWells.whole x a b ≫ stepMap (𝟙 _) (σ 0 ≫ lastTriangle b).op :=
    rfl
  rw [← cancel_mono (gridCells x a ⦋2⦌), Category.assoc, Category.assoc, grid_comp,
    map_comp_gridCells,
    ← Category.assoc, h, ← Category.assoc filledWells.long, filledWells.long_comp, op_id]
  exact faces_eq (y := filledWells.whole x a b) rfl rfl
    (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl rfl

/-- The left endomorphism is the identity. -/
theorem ofRight_comp_grid : ofRight hR₀ ≫ grid =
    filledWells.long (x := x) (a := a) (b := b) ≫ strictGrids.map (𝟙 _) (σ 1) := by
  have h : ofRight hR₀ ≫ column x a b =
      filledWells.whole x a b ≫ stepMap (𝟙 _) (σ 1 ≫ σ 1 ≫ SimplexCategory.diag (b + 2)).op :=
    rfl
  rw [← cancel_mono (gridCells x a ⦋2⦌), Category.assoc, Category.assoc, grid_comp,
    map_comp_gridCells,
    ← Category.assoc, h, ← Category.assoc filledWells.long, filledWells.long_comp, op_id]
  exact faces_eq (y := filledWells.whole x a b) rfl rfl
    (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl rfl

end Grids

end filledPairs

end AdditionalLemmas.CircleCore

end

/-
The single families of wells in a sheet.
-/
import Canon.Lemmas.CircleCore.Columns.FilledPairs
import Canon.Lemmas.CircleCore.Labels.Levels

/-!
# Single families of wells

A sheet over two families of wells gives sheets over the right family, over the left one and over
both.

## Main definitions

* `AdditionalLemmas.CircleCore.labelledPairs.left`, `AdditionalLemmas.CircleCore.labelledPairs.right`,
  `AdditionalLemmas.CircleCore.labelledPairs.both`: the sheets over one family, and over both.
* `AdditionalLemmas.CircleCore.filledPairs.left`, `AdditionalLemmas.CircleCore.filledPairs.right`,
  `AdditionalLemmas.CircleCore.filledPairs.both`: the same for filled wells.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

section Faces

variable {m₁ m₂ m₃ m₁' m₂' : SegalGamma} {b₁ b₂ b₃ b₁' b₂' : SimplexCategoryᵒᵖ}
  {y : W ⟶ (grids R).obj (m₁, op a, b₁)} {γ : m₁ ⟶ m₃} {β : b₁ ⟶ b₃} {t : m₁ ⟶ m₁'} {t₀ : m₁' ⟶ m₃}
  {s : b₁ ⟶ b₁'} {s₀ : b₁' ⟶ b₃}

/-- Faces of faces of two cells with a common face. -/
theorem faces_eq {y' : W ⟶ (grids R).obj (m₂, op a, b₂)} {γ' : m₂ ⟶ m₃} {β' : b₂ ⟶ b₃}
    (h : y ≫ stepMap γ β = y' ≫ stepMap γ' β') (h₁ : t ≫ t₀ = γ) (h₂ : s ≫ s₀ = β) {t' : m₂ ⟶ m₂'}
    {t₀' : m₂' ⟶ m₃} {s' : b₂ ⟶ b₂'} {s₀' : b₂' ⟶ b₃} (h₃ : t' ≫ t₀' = γ') (h₄ : s' ≫ s₀' = β') :
    (y ≫ stepMap t s) ≫ stepMap t₀ s₀ = (y' ≫ stepMap t' s') ≫ stepMap t₀' s₀' := by
  rw [stepMap_stepMap, stepMap_stepMap, h₁, h₂, h₃, h₄, h]

/-- Faces of faces of a cell with a constant face. -/
theorem faces_eq_constAt {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m₃}
    (h : y ≫ stepMap γ β = constAt x ξ _ _ _) (h₁ : t ≫ t₀ = γ) (h₂ : s ≫ s₀ = β) :
    (y ≫ stepMap t s) ≫ stepMap t₀ s₀ = constAt x ξ _ _ _ := by
  rw [stepMap_stepMap, h₁, h₂, h]

end Faces

namespace labelledPairs

variable (x a b)

/-- The surfaces above the right states are part of the sheet over the right wells. -/
theorem floor_right : floor x a b ≫ stepMap (ofFun (m' := 1) ![1, 0, 1]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![1, 0]) (δ (Fin.last _)).op :=
  (comp_stepMap_eq (lower_floor x a b) (ofFun ![1, 0]) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _)
    (SegalGamma.hom_ext (by decide)) rfl).symm

/-- The surfaces above the left states, beside the line there. -/
theorem state_left : state x a b ≫ stepMap (ofFun (m' := 1) ![1, 0]) (δ 0).op =
    rim x a b ≫ stepMap (ofFun ![0, 1]) (δ (Fin.last _)).op :=
  (comp_stepMap_eq (state_upper x a b) (ofFun ![1, 0]) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _)
    (t' := ofFun ![0, 1, 0]) (SegalGamma.hom_ext (by decide)) rfl).trans
      ((comp_stepMap_eq (lower_floor x a b) (ofFun ![0, 1]) (𝟙 _) (Category.id_comp _)
        (Category.comp_id _) (SegalGamma.hom_ext (by decide)) rfl).symm.trans
          (comp_stepMap_eq (rim_lower x a b) (𝟙 _) (δ (Fin.last _)).op (Category.comp_id _)
            (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)).symm)

/-- The line beside the surfaces above the left states is part of the sheet over the left wells. -/
theorem rim_left : rim x a b ≫ stepMap (ofFun (m' := 1) ![1, 1]) (δ (Fin.last _)).op =
    side x a b ≫ stepMap (𝟙 _) ((δ (Fin.last _)).op ≫ (δ (Fin.last _)).op) :=
  (comp_stepMap_eq (side_rim x a b) (𝟙 _) (δ (Fin.last _)).op rfl rfl (Category.comp_id _)
    (Category.id_comp _)).symm

/-- The surfaces above the states are part of the sheet over all wells. -/
theorem floor_both : floor x a b ≫ stepMap (ofFun (m' := 1) ![1, 1, 1]) (𝟙 _) =
    sheet x a b ≫ stepMap (𝟙 _) ((δ (Fin.last _)).op ≫ (δ (Fin.last _)).op) :=
  (comp_stepMap_eq (lower_floor x a b) (ofFun ![1, 1]) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _)
    (SegalGamma.hom_ext (by decide)) rfl).symm.trans
      (comp_stepMap_eq (sheet_lower x a b) (𝟙 _) (δ (Fin.last _)).op rfl rfl (Category.comp_id _)
        (Category.id_comp _)).symm

theorem side_top : side x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _ :=
  (comp_stepMap_eq (side_last x a b) (𝟙 _) (vertices _ (Fin.last _)) rfl (op_comp_vertices _ rfl)
    rfl
    (op_comp_vertices _ rfl)).trans (sheet_top x a b)

variable {x a b}

/-- The sheet over the right wells. -/
def right : (labelledPairs b).space x a ⟶ (labelledWells b).space x a :=
  labelledWells.lift
    (state x a b ≫ stepMap (ofFun ![0, 1]) (𝟙 _))
    (floor x a b ≫ stepMap (ofFun ![1, 0, 2]) (𝟙 _))
    (lower x a b ≫ stepMap (ofFun ![1, 0]) (𝟙 _))
    (faces_eq (comp_stepMap_eq (state_upper x a b) (ofFun ![0, 1]) (𝟙 _) (id_comm _).symm
      (id_comm _)
      (SegalGamma.hom_ext (by decide)) rfl) rfl rfl rfl rfl)
    (faces_eq (floor_right x a b) (SegalGamma.hom_ext (by decide)) rfl (Category.comp_id _)
      (Category.id_comp _))
    (faces_eq_constAt (comp_stepMap_eq_constAt (state_low x a b) (ofFun ![0, 1]) (𝟙 _)
      (id_comm _).symm
      (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (lower_top x a b) (Category.comp_id _) (Category.id_comp _))
    ((state_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((floor_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((lower_wall x a b).map (SegalGamma.hom_ext (by decide)))

/-- The sheet over the left wells. -/
def left : (labelledPairs b).space x a ⟶ (labelledWells b).space x a :=
  labelledWells.lift
    (state x a b ≫ stepMap (ofFun ![1, 0]) (𝟙 _))
    (rim x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op)
    (side x a b ≫ stepMap (𝟙 _) (δ (Fin.last _).castSucc).op)
    (faces_eq (state_left x a b) (Category.comp_id _) (Category.id_comp _)
      (SegalGamma.hom_ext (by decide)) (Category.comp_id _))
    (faces_eq (rim_left x a b) (SegalGamma.hom_ext (by decide)) (Category.comp_id _) rfl
      (δ_castSucc_comp_last (Fin.last _)))
    (faces_eq_constAt (comp_stepMap_eq_constAt (state_low x a b) (ofFun ![1, 0]) (𝟙 _)
      (id_comm _).symm
      (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (comp_stepMap_eq_constAt (rim_line x a b) (𝟙 _) (δ (Fin.last _)).op
      (id_comm _)
      (id_comm _).symm (Category.comp_id _)) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (side_top x a b) rfl (δ_castSucc_comp_vertex (Fin.last _)))
    ((state_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((rim_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((side_wall x a b).map rfl)

/-- The sheet over all wells. -/
def both : (labelledPairs b).space x a ⟶ (labelledWells b).space x a :=
  labelledWells.lift
    (state x a b ≫ stepMap (ofFun ![1, 1]) (𝟙 _))
    (floor x a b ≫ stepMap (ofFun ![1, 2, 2]) (𝟙 _))
    (sheet x a b ≫ stepMap (𝟙 _) (δ (Fin.last _).castSucc).op)
    (faces_eq (comp_stepMap_eq (state_upper x a b) (ofFun ![1, 1]) (𝟙 _) (id_comm _).symm
      (id_comm _)
      (SegalGamma.hom_ext (by decide)) rfl) rfl rfl rfl rfl)
    (faces_eq (floor_both x a b) (SegalGamma.hom_ext (by decide)) rfl rfl
      (δ_castSucc_comp_last (Fin.last _)))
    (faces_eq_constAt (comp_stepMap_eq_constAt (state_low x a b) (ofFun ![1, 1]) (𝟙 _)
      (id_comm _).symm
      (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (sheet_top x a b) rfl (δ_castSucc_comp_vertex (Fin.last _)))
    ((state_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((floor_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((sheet_wall x a b).map rfl)

end labelledPairs

namespace filledPairs

variable (x a b)

/-- The line beside the right states is part of the filled sheet over the right wells. -/
theorem floor_right : floor x a b ≫ stepMap (ofFun (m' := 1) ![1, 0, 1]) (𝟙 _) =
    lower x a b ≫ stepMap (ofFun ![1, 0]) (δ (Fin.last _)).op :=
  (comp_stepMap_eq (lower_floor x a b) (ofFun ![1, 0]) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _)
    (SegalGamma.hom_ext (by decide)) rfl).symm

/-- The line beside the left states is part of the filled sheet over the left wells. -/
theorem rim_left : rim x a b ≫ stepMap (ofFun (m' := 1) ![1, 1]) (δ (Fin.last _)).op =
    side x a b ≫ stepMap (𝟙 _) ((δ (Fin.last _)).op ≫ (δ (Fin.last _)).op) :=
  (comp_stepMap_eq (side_rim x a b) (𝟙 _) (δ (Fin.last _)).op rfl rfl (Category.comp_id _)
    (Category.id_comp _)).symm

/-- The line beside the states is part of the filled sheet over all wells. -/
theorem floor_both : floor x a b ≫ stepMap (ofFun (m' := 1) ![1, 1, 1]) (𝟙 _) =
    sheet x a b ≫ stepMap (𝟙 _) ((δ (Fin.last _)).op ≫ (δ (Fin.last _)).op) :=
  (comp_stepMap_eq (lower_floor x a b) (ofFun ![1, 1]) (𝟙 _) (Category.id_comp _)
    (Category.comp_id _)
    (SegalGamma.hom_ext (by decide)) rfl).symm.trans
      (comp_stepMap_eq (sheet_lower x a b) (𝟙 _) (δ (Fin.last _)).op rfl rfl (Category.comp_id _)
        (Category.id_comp _)).symm

theorem side_top : side x a b ≫ stepMap (𝟙 _) (vertices _ (Fin.last _)) = constAt x (𝟙 _) _ _ _ :=
  (comp_stepMap_eq (side_last x a b) (𝟙 _) (vertices _ (Fin.last _)) rfl (op_comp_vertices _ rfl)
    rfl
    (op_comp_vertices _ rfl)).trans (sheet_top x a b)

/-- The left states are beside a line. -/
theorem rim_state : rim x a b ≫ stepMap (ofFun (m' := 1) ![0, 1]) (δ (Fin.last _)).op =
    floor x a b ≫ stepMap (ofFun ![0, 1, 0]) (𝟙 _) :=
  (comp_stepMap_eq (rim_lower x a b) (𝟙 _) (δ (Fin.last _)).op (Category.comp_id _)
    (Category.id_comp _) (Category.comp_id _) (Category.id_comp _)).trans
      (comp_stepMap_eq (lower_floor x a b) (ofFun ![0, 1]) (𝟙 _) (Category.id_comp _)
        (Category.comp_id _) (SegalGamma.hom_ext (by decide)) rfl)

variable {x a b}

/-- The filled sheet over the right wells. -/
def right : (filledPairs b).space x a ⟶ (filledWells b).space x a :=
  filledWells.lift
    (floor x a b ≫ stepMap (ofFun ![1, 0, 2]) (𝟙 _))
    (lower x a b ≫ stepMap (ofFun ![1, 0]) (𝟙 _))
    (faces_eq (floor_right x a b) (SegalGamma.hom_ext (by decide)) rfl (Category.comp_id _)
      (Category.id_comp _))
    (faces_eq_constAt (comp_stepMap_eq_constAt (floor_low x a b) (ofFun ![1, 0, 2]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (lower_top x a b) (Category.comp_id _) (Category.id_comp _))
    ((floor_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((lower_wall x a b).map (SegalGamma.hom_ext (by decide)))

/-- The filled sheet over the left wells. -/
def left : (filledPairs b).space x a ⟶ (filledWells b).space x a :=
  filledWells.lift
    (rim x a b ≫ stepMap (𝟙 _) (δ (Fin.last _)).op)
    (side x a b ≫ stepMap (𝟙 _) (δ (Fin.last _).castSucc).op)
    (faces_eq (rim_left x a b) (SegalGamma.hom_ext (by decide)) (Category.comp_id _) rfl
      (δ_castSucc_comp_last (Fin.last _)))
    (faces_eq_constAt (comp_stepMap_eq_constAt (rim_low x a b) (𝟙 _) (𝟙 _) rfl rfl
      (SegalGamma.hom_ext (by decide))) rfl (op_comp_vertices _ rfl))
    (faces_eq_constAt (comp_stepMap_eq_constAt (rim_line x a b) (𝟙 _) (δ (Fin.last _)).op
      (id_comm _)
      (id_comm _).symm (Category.comp_id _)) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (side_top x a b) rfl (δ_castSucc_comp_vertex (Fin.last _)))
    ((rim_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((side_wall x a b).map rfl)

/-- The filled sheet over all wells. -/
def both : (filledPairs b).space x a ⟶ (filledWells b).space x a :=
  filledWells.lift
    (floor x a b ≫ stepMap (ofFun ![1, 2, 2]) (𝟙 _))
    (sheet x a b ≫ stepMap (𝟙 _) (δ (Fin.last _).castSucc).op)
    (faces_eq (floor_both x a b) (SegalGamma.hom_ext (by decide)) rfl rfl
      (δ_castSucc_comp_last (Fin.last _)))
    (faces_eq_constAt (comp_stepMap_eq_constAt (floor_low x a b) (ofFun ![1, 2, 2]) (𝟙 _)
      (id_comm _).symm (id_comm _) (SegalGamma.hom_ext (by decide))) rfl rfl)
    (faces_eq_constAt (floor_line x a b) (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq_constAt (sheet_top x a b) rfl (δ_castSucc_comp_vertex (Fin.last _)))
    ((floor_wall x a b).map (SegalGamma.hom_ext (by decide)))
    ((sheet_wall x a b).map rfl)

end filledPairs

theorem right_comp_toLabelledWells : filledPairs.right ≫ toLabelledWells =
    toLabelledPairs (R := R) (x := x) (a := a) (b := b) ≫ labelledPairs.right :=
  labelledWells.hom_ext
    (faces_eq (y := filledPairs.floor x a b) (γ := ofFun ![0, 0, 1]) (β := 𝟙 _) rfl
      (SegalGamma.hom_ext (by decide)) rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledPairs.floor x a b) (γ := ofFun ![1, 0, 2]) (β := (δ 0).op) rfl
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.comp_id _))
    (faces_eq (y := filledPairs.lower x a b) (γ := ofFun ![1, 0]) (β := (δ 0).op) rfl
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.comp_id _))

theorem left_comp_toLabelledWells : filledPairs.left ≫ toLabelledWells =
    toLabelledPairs (R := R) (x := x) (a := a) (b := b) ≫ labelledPairs.left :=
  labelledWells.hom_ext
    (faces_eq (filledPairs.rim_state x a b) (SegalGamma.hom_ext (by decide)) (Category.comp_id _)
      (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledPairs.rim x a b) rfl rfl (δ_last_op_comp_δ_zero_op _) rfl rfl)
    (faces_eq (y := filledPairs.side x a b) rfl rfl (δ_succ_comp_first (Fin.last _).castSucc) rfl
      rfl)

theorem both_comp_toLabelledWells : filledPairs.both ≫ toLabelledWells =
    toLabelledPairs (R := R) (x := x) (a := a) (b := b) ≫ labelledPairs.both :=
  labelledWells.hom_ext
    (faces_eq (y := filledPairs.floor x a b) (γ := ofFun ![0, 1, 1]) (β := 𝟙 _) rfl
      (SegalGamma.hom_ext (by decide)) rfl (SegalGamma.hom_ext (by decide)) rfl)
    (faces_eq (y := filledPairs.floor x a b) (γ := ofFun ![1, 2, 2]) (β := (δ 0).op) rfl
      (Category.comp_id _) (Category.id_comp _) (Category.id_comp _) (Category.comp_id _))
    (faces_eq (y := filledPairs.sheet x a b) rfl rfl (δ_succ_comp_first (Fin.last _).castSucc) rfl
      rfl)

end AdditionalLemmas.CircleCore

end

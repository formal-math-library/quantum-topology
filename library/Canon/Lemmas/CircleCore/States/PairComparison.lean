/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.CircleProducts
import Canon.Lemmas.CircleCore.States.MiddleSheets
import Canon.Lemmas.CircleCore.States.PairGrids
import Canon.Lemmas.CircleCore.States.RowAssociativity
import Canon.Lemmas.CircleCore.States.RowValues

/-!
# Products in a row and in a column

The surfaces of two colours may have a line between them and lie beside each other as well. Then a
state on them gives two products of the values of its colours, one in a row and one in a column.
These agree, and they differ by the braiding if the colours are exchanged.

## Main results

* `AdditionalLemmas.CircleCore.AreGridProducts.rowValues_iso`: the products agree.
* `AdditionalLemmas.CircleCore.AreGridProducts.rowValues_iso_hom`: they differ by the braiding if the
  colours are exchanged.
* `AdditionalLemmas.CircleCore.areBraided`: the laws of both products.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open AdditionalLemmas.Discs (Bord Filled)
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {b : ℕ}

/-- Colours that keep their names. -/
theorem fold_eq_self {m k : ℕ} (v : Filled f m b k) {γ : Fin m → Fin (m + 1)}
    (h : ∀ β, γ β = β.succ) : v.fold γ = v := by
  have e (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (b : ℕ) :
      gridsMap (R := A) (SegalGamma.ofFun γ) (𝟙 ⦋1⦌) (𝟙 ⦋b⦌) = 𝟙 _ := by
    have e : SegalGamma.ofFun γ = 𝟙 _ := SegalGamma.hom_ext fun i => by
      induction i using Fin.cases with
      | zero => rfl
      | succ β => exact h β
    rw [e]
    exact (grids A).map_id _
  exact filled_eq_of_cell (congrArg (fun t => objMap t v.bordism) (e _ b))
    (congrArg (fun t => (t.app (op fun _ => ⦋k⦌)).app (op ⦋0⦌) v.cell.1) (e _ (b + 1)))

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  {τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F}
  {τ' : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F}
  {i : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))} (H : AreGridProducts τ τ' i)
  {v : Filled f 2 b 0} {w₁ w₂ w : Filled f 1 b 0}
  (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)

section Charts

variable {c : Chart v.bordism}

/-- The sheets over a surface with lines and a middle level between the colours, between the first
line and the last one. -/
abbrev withoutLine {s : Fin 2 → (⦋2⦌ ⟶ ⦋1⦌)} {S : Middle (c.colouring.site s c.ground)}
    (hS : c.colouring.IsSplit S) (h₀ : ∀ β, β.succ = if δ 1 ≫ s β = 𝟙 _ then β.succ else 0) :
    PairChart v.bordism :=
  hS.column c.colouring.isFold_succ h₀ c.ground c.bordism_eq

include H

/-- **The colour on the left after the line**: the products agree. -/
theorem rowIso_eq_columnValue {S : Middle (c.colouring.site pairSides c.ground)}
    (hS : c.colouring.IsSplit S) (y : (c.stack.pair S).space.carrier)
    (h₀ : ∀ β, β.succ = if δ 1 ≫ pairSides β = 𝟙 _ then β.succ else 0)
    (hv : IsSeparated v.bordism) (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) : rowIso h τ hv h₁ h₂ h₃ e₁ e₂ e =
      columnValue h τ' (i := withoutLine hS h₀)
        ((hS.isPart_column c.colouring.isFold_succ h₀ c.ground subset_rfl).isPart_pair.map y)
          h₁ h₂ h₃ e₁ e₂ e := by
  let u : c.Rows pairSides := (S.isPart_over c.colouring.isInside_iUnion).map y
  obtain ⟨_, X, -⟩ := Chart.exists_isLabelMap h (by norm_num) (by decide) u
  obtain ⟨L, hX, hL⟩ : ∃ L, objMap (X.label h.target.point h.sheets) v.cell = L ∧
      Chart.IsLabel h u v.cell L := ⟨_, rfl, Chart.isLabel_label h X rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, objMap (X.pairLabel hS h.target.point h.sheets) v.cell = t := ⟨_, rfl⟩
  have n₁ := objMap_fold_bordism h₁
  have n₂ := objMap_fold_bordism h₂
  have n₃ := objMap_fold_bordism h₃
  have l := c.bordism_single (β := 0) (by decide) n₁
  have r := c.bordism_single (β := 1) (by decide) n₂
  have s₀₀ : δ 0 ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₁₀ : δ 1 ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₁₁ : δ 1 ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₂₁ : δ 2 ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  let c₁ : SheetOver w₁.bordism := ⟨⟨_, _, l, _⟩, Colouring.lineColumn s₀₀
    (RowStates.leftSheet hS y (c.colouring.leftGround c.ground) subset_rfl)⟩
  let c₂ : SheetOver w₂.bordism := ⟨⟨_, _, r, _⟩, Colouring.lineColumn s₂₁
    (RowStates.rightSheet hS y hS.rightGround subset_rfl)⟩
  let c₃ : SheetOver w.bordism := (withoutLine hS h₀).bothOver
    ((hS.isPart_column c.colouring.isFold_succ h₀ c.ground subset_rfl).isPart_pair.map y) n₃
  have hc : (Chart.over n₃ Chart.pairSides_both u).2.1 = c₃.2.1 :=
    (bothSheet_column hS c.colouring.isFold_succ h₀ (P := c.ground) subset_rfl c.bordism_eq y
      (c.isFold_fold n₃) Chart.pairSides_both (P₁ := (c.fold n₃).ground) subset_rfl n₃).symm
  have k₁ := hL.restrict n₁ Chart.pairSides_first (map_fold_cell h₁)
  have k₂ := hL.restrict n₂ Chart.pairSides_second (map_fold_cell h₂)
  have k₃ := hL.restrict n₃ Chart.pairSides_both (map_fold_cell h₃)
  refine (rowValue_eq h τ h₁ h₂ h₃ e₁ e₂ e _ hL).trans ((SheetOver.tensorAt_congr h
    (rowProduct h.target τ b) e₁ e₂ e k₁ k₂ k₃ k₁ k₂ (c' := c₃)
      (k₃.trans (SimplexCover.objMap_eq (S := h.cover _) hc rfl).symm) rfl rfl rfl hc).trans ?_)
  exact H.tensorAt_eq h rfl (X.objMap_column h hS rfl ht h₀).symm rfl rfl
    (X.objMap_both h hS ht hX) rfl
    (X.isRightUnitAt_column h hS rfl ht rfl H.column_right (map_fold_cell h₁) ⟨rfl, rfl⟩ s₀₀
      (by decide) Chart.pairSides_first (c₁ := c₁) rfl)
    (X.isLeftUnitAt_column h hS rfl ht rfl H.column_left (map_fold_cell h₂) ⟨rfl, rfl⟩ (by decide)
      s₂₁ Chart.pairSides_second (c₂ := c₂) rfl)
    (isRightUnitAt_rowProduct h H.row_right (h₀ := s₀₀) _ (X.objMap_left h hS rfl ht n₁
      (map_fold_cell h₁) ⟨rfl, rfl⟩ l) rfl (leftSheet_column hS c.colouring.isFold_succ h₀
        subset_rfl c.bordism_eq y n₁ s₁₀ subset_rfl))
    (isLeftUnitAt_rowProduct h H.row_left (h₂ := s₂₁) _ (X.objMap_right h hS rfl ht n₂
      (map_fold_cell h₂) ⟨rfl, rfl⟩ r) rfl (rightSheet_column hS c.colouring.isFold_succ h₀
        subset_rfl c.bordism_eq y n₂ s₁₁ subset_rfl))
    _ _ _ _ _ _ e₁ e₂ e

/-- **The colour on the left before the line**: the products differ by the braiding. -/
theorem rowIso_eq_braiding {S : Middle (c.colouring.site (pairSides ∘ ![1, 0]) c.ground)}
    (hS : c.colouring.IsSplit S) (y : (c.stack.pair S).space.carrier)
    (h₀ : ∀ β, β.succ = if δ 1 ≫ (pairSides ∘ ![1, 0]) β = 𝟙 _ then β.succ else 0)
    (hv : IsSeparated (v.fold ![2, 1]).bordism) (h₁ : v.fold ![1, 0] = w₁)
    (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w) (h₁' : (v.fold ![2, 1]).fold ![1, 0] = w₂)
    (h₂' : (v.fold ![2, 1]).fold ![0, 1] = w₁) (h₃' : (v.fold ![2, 1]).fold ![1, 1] = w) :
    rowIso h τ hv h₁' h₂' h₃' e₂ e₁ e = β_ _ _ ≪≫ columnValue h τ' (i := withoutLine hS h₀)
      ((hS.isPart_column c.colouring.isFold_succ h₀ c.ground subset_rfl).isPart_pair.map y)
        h₁ h₂ h₃ e₁ e₂ e := by
  let u : c.Rows (pairSides ∘ ![1, 0]) := (S.isPart_over c.colouring.isInside_iUnion).map y
  obtain ⟨_, X, -⟩ := Chart.exists_isLabelMap h (by norm_num) (by decide) u
  obtain ⟨L, hX, hL⟩ : ∃ L, objMap (X.label h.target.point h.sheets) v.cell = L ∧
      Chart.IsLabel h u v.cell L := ⟨_, rfl, Chart.isLabel_label h X rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, objMap (X.pairLabel hS h.target.point h.sheets) v.cell = t := ⟨_, rfl⟩
  have m₁ : v.fold (inColumn (pairSides ∘ ![1, 0]) (δ 2)) = w₁ :=
    (congrArg v.fold (by decide)).trans h₁
  have m₂ : v.fold (inColumn (pairSides ∘ ![1, 0]) (δ 0)) = w₂ :=
    (congrArg v.fold (by decide)).trans h₂
  have m₃ : v.fold (inColumn (pairSides ∘ ![1, 0]) (δ 1)) = w :=
    (congrArg v.fold (by decide)).trans h₃
  have n₁ := objMap_fold_bordism h₁
  have n₂ := objMap_fold_bordism h₂
  have n₃ := objMap_fold_bordism h₃
  have l := c.bordism_single (β := 0) (by decide) n₁
  have r := c.bordism_single (β := 1) (by decide) n₂
  have s₀₀ : δ 0 ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₁₀ : δ 1 ≫ σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₁₁ : δ 1 ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  have s₂₁ : δ 2 ≫ σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by decide
  let c₁ : SheetOver w₁.bordism := ⟨⟨_, _, l, _⟩, Colouring.lineColumn s₂₁
    (RowStates.leftSheet hS y (c.colouring.leftGround c.ground) subset_rfl)⟩
  let c₂ : SheetOver w₂.bordism := ⟨⟨_, _, r, _⟩, Colouring.lineColumn s₀₀
    (RowStates.rightSheet hS y hS.rightGround subset_rfl)⟩
  let c₃ : SheetOver w.bordism := (withoutLine hS h₀).bothOver
    ((hS.isPart_column c.colouring.isFold_succ h₀ c.ground subset_rfl).isPart_pair.map y) n₃
  have hc : (Chart.columnOver u m₃).2.1 = c₃.2.1 :=
    (bothSheet_column hS c.colouring.isFold_succ h₀ (P := c.ground) subset_rfl c.bordism_eq y
      (c.isFold_fold (objMap_fold_bordism m₃)) (fun _ => rfl)
      (P₁ := (c.fold (objMap_fold_bordism m₃)).ground) subset_rfl n₃).symm
  have k₁ := hL.restrict (objMap_fold_bordism m₁) (fun _ => rfl) (map_fold_cell m₁)
  have k₂ := hL.restrict (objMap_fold_bordism m₂) (fun _ => rfl) (map_fold_cell m₂)
  have k₃ := hL.restrict (objMap_fold_bordism m₃) (fun _ => rfl) (map_fold_cell m₃)
  refine (rowIso_eq_of_isLabel τ hL (by norm_num) (by decide) (γ := ![2, 1]) (ψ := 𝟙 ⦋2⦌)
    (by decide) (by decide) hv h₁' h₂' h₃' e₂ e₁ e (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (n₁ := m₂) (n₂ := m₁) (n := m₃)
    (congrArg (objMap · L) (restrict_eq_id rfl)) k₂ k₁ k₃).trans ((SheetOver.tensorAt_congr h
    (rowProduct h.target τ b) e₂ e₁ e k₂ k₁ k₃ k₂ k₁ (c' := c₃)
      (k₃.trans (SimplexCover.objMap_eq (S := h.cover _) hc rfl).symm) rfl rfl rfl hc).trans ?_)
  exact H.tensorAt_eq_braiding h rfl (X.objMap_column h hS rfl ht h₀).symm rfl rfl
    (X.objMap_both h hS ht hX) rfl
    (X.isLeftUnitAt_column h hS rfl ht rfl H.column_left (map_fold_cell h₂) ⟨rfl, rfl⟩ (by decide)
      s₀₀ (fun _ => rfl) (c₂ := c₂) rfl)
    (X.isRightUnitAt_column h hS rfl ht rfl H.column_right (map_fold_cell h₁) ⟨rfl, rfl⟩ s₂₁
      (by decide) (fun _ => rfl) (c₁ := c₁) rfl)
    (isRightUnitAt_rowProduct h H.row_right (h₀ := s₀₀) _ (X.objMap_right h hS rfl ht n₂
      (map_fold_cell h₂) ⟨rfl, rfl⟩ r) rfl (rightSheet_column hS c.colouring.isFold_succ h₀
        subset_rfl c.bordism_eq y n₂ s₁₀ subset_rfl))
    (isLeftUnitAt_rowProduct h H.row_left (h₂ := s₂₁) _ (X.objMap_left h hS rfl ht n₁
      (map_fold_cell h₁) ⟨rfl, rfl⟩ l) rfl (leftSheet_column hS c.colouring.isFold_succ h₀
        subset_rfl c.bordism_eq y n₁ s₁₁ subset_rfl))
    _ _ _ _ _ _ e₂ e₁ e

end Charts

include H in
/-- **Products in a row and in a column agree.** -/
theorem AreGridProducts.rowValues_iso (hv : IsSeparated v.bordism) (hv' : IsSideBySide v.bordism)
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w) :
    (rowValues h τ).iso hv h₁ h₂ h₃ e₁ e₂ e =
      (columnValues h τ' IsSideBySide.exists_isFramed).iso hv' h₁ h₂ h₃ e₁ e₂ e := by
  obtain ⟨Z, Y, S, p, k, l, hY, hS, hF, ⟨y⟩⟩ := hv'.exists_isFramed_of_isSeparated hv
  have h₀ : ∀ β : Fin 2, β.succ = if δ 1 ≫ pairSides β = 𝟙 _ then β.succ else 0 := by decide
  let c : Chart v.bordism := ⟨Z, Y, hY, Y.wholePlate⟩
  refine (rowIso_eq_columnValue (c := c) h H e₁ e₂ e hS y h₀ hv h₁ h₂ h₃).trans ?_
  exact (columnValues_iso h τ' _ hv' h₁ h₂ h₃ e₁ e₂ e _
    (hS.isFramed_column Y.isFold_succ h₀ Y.wholePlate hY hY rfl hF)).symm

include H in
/-- **Products in a row and in a column differ by the braiding** if the colours are exchanged. -/
theorem AreGridProducts.rowValues_iso_hom (hv : IsSeparated v.bordism)
    (hv' : IsSideBySide (v.fold ![2, 1]).bordism) (h₁ : v.fold ![1, 0] = w₁)
    (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (h₁' : (v.fold ![2, 1]).fold ![1, 0] = w₂) (h₂' : (v.fold ![2, 1]).fold ![0, 1] = w₁)
    (h₃' : (v.fold ![2, 1]).fold ![1, 1] = w) :
    ((rowValues h τ).iso hv h₁ h₂ h₃ e₁ e₂ e).hom = (β_ _ _).hom ≫
      ((columnValues h τ' IsSideBySide.exists_isFramed).iso hv' h₁' h₂' h₃' e₂ e₁ e).hom := by
  obtain ⟨Z, Y, S, p, k, l, hY, hS, hF, ⟨y⟩⟩ :=
    hv'.exists_isFramed_of_isSeparated_fold hv (objMap_fold_bordism rfl)
  generalize hV : v.fold ![2, 1] = V at *
  obtain rfl : V.fold ![2, 1] = v := by
    rw [← hV]
    exact (fold_fold_eq v fun _ => rfl).trans (fold_eq_self v (by decide))
  have h₀ : ∀ β : Fin 2, β.succ = if δ 1 ≫ (pairSides ∘ ![1, 0]) β = 𝟙 _ then β.succ else 0 := by
    decide
  let c : Chart V.bordism := ⟨Z, Y, hY, Y.wholePlate⟩
  refine congrArg Iso.hom ((rowIso_eq_braiding (c := c) h H e₂ e₁ e hS y h₀ hv h₁' h₂' h₃' h₁ h₂
    h₃).trans (congrArg (β_ _ _ ≪≫ ·) ?_))
  exact (columnValues_iso h τ' _ hv' h₁' h₂' h₃' e₂ e₁ e _
    (hS.isFramed_column Y.isFold_succ h₀ Y.wholePlate hY hY rfl hF)).symm

/-- The products of strict double loops are products of grids. -/
theorem exists_areGridProducts (l : LoopComparisons (R.obj (1 : ℕ)) x B) :
    ∃ u, AreGridProducts (alongProduct l) (acrossProduct l) u :=
  let ⟨u, ⟨h₁, h₂⟩, h₃, h₄⟩ := exists_loopUnit l
  ⟨u, product_interchange l, h₁, h₂, h₃, h₄⟩

/-- **Products of states in a row and in a column are products in a braided category.** -/
theorem areBraided (l : LoopComparisons (R.obj (1 : ℕ)) x B) :
    (rowValues h (alongProduct l)).AreBraided
      (columnValues h (acrossProduct l) IsSideBySide.exists_isFramed) where
  assoc h₁₂ h₂₃ h₁₃ _ o₁₂ o₂₃ o o' :=
    isAssocAt_rowValues_of_isPair (alongProduct_assoc l) h₁₂ h₂₃ h₁₃ o₁₂ o₂₃ o o'
  eq hv hv' :=
    let ⟨_, H⟩ := exists_areGridProducts l
    let ⟨_, u, _⟩ := hv.exists_isLabelMap h
    ⟨Chart.over (objMap_fold_bordism rfl) Chart.pairSides_first u,
      Chart.over (objMap_fold_bordism rfl) Chart.pairSides_second u,
      Chart.over (objMap_fold_bordism rfl) Chart.pairSides_both u,
      H.rowValues_iso h _ _ _ hv hv' rfl rfl rfl⟩
  eq_braiding hv hv' _ _ _ h₁ h₂ h₃ h₁' h₂' h₃' :=
    let ⟨_, H⟩ := exists_areGridProducts l
    let ⟨_, u, _⟩ := hv.exists_isLabelMap h
    ⟨Chart.over (objMap_fold_bordism h₁) Chart.pairSides_first u,
      Chart.over (objMap_fold_bordism h₂) Chart.pairSides_second u,
      Chart.over (objMap_fold_bordism h₃) Chart.pairSides_both u,
      H.rowValues_iso_hom h _ _ _ hv hv' h₁ h₂ h₃ h₁' h₂' h₃'⟩

end AdditionalLemmas.CircleCore

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.GridLaw
import Canon.Lemmas.CircleCore.States.SheetProducts

/-!
# Products of states along rows and along columns

A sheet over two families of surfaces may have two columns. If one of the families lies in the last
column and the other one in the first column, the products along the row and along the columns agree
or differ by the braiding.

## Main definitions and results

* `AdditionalLemmas.CircleCore.SheetOver.IsRightUnitAt`, `AdditionalLemmas.CircleCore.SheetOver.IsLeftUnitAt`:
  the product of a state with a unit is the change from one sheet to another.
* `AdditionalLemmas.CircleCore.AreGridProducts`: products along the rows and along the columns of grids.
* `AdditionalLemmas.CircleCore.AreGridProducts.tensorAt_eq`: the products agree if the family on the left
  lies in the last column.
* `AdditionalLemmas.CircleCore.AreGridProducts.tensorAt_eq_braiding`: they differ by the braiding if it
  lies in the first column.
-/

open CategoryTheory MonoidalCategory Simplicial HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open SimplexCategory (δ σ)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ} (h : IsAdapted f x) {B : Type*} [Category* B]
  [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}

namespace SheetOver

variable {s : (Discs.Bord 1 b).Obj}

/-- The change between two sheets does not depend on their pits. -/
theorem iso_eq_changeAt {c₁ c₂ d₁ d₂ : SheetOver s} (h₁ : c₁.2.1 = d₁.2.1) (h₂ : c₂.2.1 = d₂.2.1)
    {T : (Fill f s).Obj} (e₁ : objMap (d₁.label h) T = objMap (c₁.label h) T)
    (e₂ : objMap (d₂.label h) T = objMap (c₂.label h) T) :
    SimplexCover.iso (S := h.cover s) e₁ e₂ = c₁.changeAt h c₂ T := by
  have k₁ := SimplexCover.iso_of_eq (S := h.cover s) h₁ rfl e₁
  have k₂ := SimplexCover.iso_of_eq (S := h.cover s) h₂.symm e₂ rfl
  have e := SimplexCover.iso_trans (S := h.cover s) (c := c₁.2) rfl e₁ e₂
  have e' := SimplexCover.iso_trans (S := h.cover s) (c := c₁.2) (e := c₂.2) rfl e₂ rfl
  exact ((Iso.refl_trans _).symm.trans ((congrArg (· ≪≫ _) k₁).symm.trans e)).trans
    ((Iso.trans_refl _).symm.trans ((congrArg (_ ≪≫ ·) k₂).symm.trans e'))

variable {Y₂ : NUpleSimplicialSpace.{0} 1} {f₀ f₁ f₂ : Y₂ ⟶ (labelledWells b).space x ⦋1⦌}
  (τ : (hoCat.map f₀ ⋙ sheetValue h.target F b).prod' (hoCat.map f₂ ⋙ sheetValue h.target F b) ⋙
    tensor B ≅ hoCat.map f₁ ⋙ sheetValue h.target F b) {o : ((labelledWells b).space x ⦋1⦌).Obj}
  (u : 𝟙_ B ⟶ (sheetValue h.target F b).obj (hoCat.mk o)) (L : Y₂.Obj) (c c' : SheetOver s)
  (T : (Fill f s).Obj)

/-- The product of the state `T` with `u` on its right, at the label `L`, is the change from the
sheet `c` to the sheet `c'`. -/
def IsRightUnitAt : Prop :=
  ∃ k₁ k₂ k₃, (ρ_ _).inv ≫ _ ◁ u ≫ (productAt τ L k₁ k₂ k₃).hom =
    (sheetValue h.target F b).map (c.changeAt h c' T).hom

/-- The product of the state `T` with `u` on its left, at the label `L`, is the change from the
sheet `c` to the sheet `c'`. -/
def IsLeftUnitAt : Prop :=
  ∃ k₁ k₂ k₃, (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ L k₁ k₂ k₃).hom =
    (sheetValue h.target F b).map (c.changeAt h c' T).hom

variable {h τ u L c c' T} {d d' : SheetOver s}

/-- Only the sheets matter, and not their pits. -/
theorem IsRightUnitAt.congr (H : IsRightUnitAt h τ u L c c' T) (hd : d.2.1 = c.2.1)
    (hd' : d'.2.1 = c'.2.1) : IsRightUnitAt h τ u L d d' T := by
  have key {l l'} (g : objMap (c.label h) T = l) (g' : objMap (c'.label h) T = l') :
      ∃ k₁ k₂ k₃, (ρ_ _).inv ≫ _ ◁ u ≫ (productAt τ L k₁ k₂ k₃).hom =
        (sheetValue h.target F b).map (SimplexCover.iso (S := h.cover s) g g').hom := by
    subst g g'
    exact H
  have e := SimplexCover.objMap_eq (S := h.cover s) (w := T) hd rfl
  have e' := SimplexCover.objMap_eq (S := h.cover s) (w := T) hd' rfl
  obtain ⟨k₁, k₂, k₃, E⟩ := key e e'
  exact ⟨k₁, k₂, k₃, E.trans (congrArg (fun i : _ ≅ _ => (sheetValue h.target F b).map i.hom)
    (iso_eq_changeAt h hd hd' e e'))⟩

theorem IsLeftUnitAt.congr (H : IsLeftUnitAt h τ u L c c' T) (hd : d.2.1 = c.2.1)
    (hd' : d'.2.1 = c'.2.1) : IsLeftUnitAt h τ u L d d' T := by
  have key {l l'} (g : objMap (c.label h) T = l) (g' : objMap (c'.label h) T = l') :
      ∃ k₁ k₂ k₃, (λ_ _).inv ≫ u ▷ _ ≫ (productAt τ L k₁ k₂ k₃).hom =
        (sheetValue h.target F b).map (SimplexCover.iso (S := h.cover s) g g').hom := by
    subst g g'
    exact H
  have e := SimplexCover.objMap_eq (S := h.cover s) (w := T) hd rfl
  have e' := SimplexCover.objMap_eq (S := h.cover s) (w := T) hd' rfl
  obtain ⟨k₁, k₂, k₃, E⟩ := key e e'
  exact ⟨k₁, k₂, k₃, E.trans (congrArg (fun i : _ ≅ _ => (sheetValue h.target F b).map i.hom)
    (iso_eq_changeAt h hd hd' e e'))⟩

end SheetOver

open SheetOver (IsRightUnitAt IsLeftUnitAt tensorAt)

variable [BraidedCategory B]

section Interchange

variable {Y₂ Y₂' Y₃ : NUpleSimplicialSpace.{0} 1} {d₀ d₁ d₂ : Y₂ ⟶ (labelledWells b).space x ⦋1⦌}
  {d₀' d₁' d₂' : Y₂' ⟶ (labelledWells b).space x ⦋1⦌}
  {τ : (hoCat.map d₀ ⋙ sheetValue h.target F b).prod' (hoCat.map d₂ ⋙ sheetValue h.target F b) ⋙
    tensor B ≅ hoCat.map d₁ ⋙ sheetValue h.target F b}
  {τ' : (hoCat.map d₀' ⋙ sheetValue h.target F b).prod'
    (hoCat.map d₂' ⋙ sheetValue h.target F b) ⋙ tensor B ≅ hoCat.map d₁' ⋙ sheetValue h.target F b}
  {E : Fin 3 → (Y₃ ⟶ Y₂)} {E' : Fin 3 → (Y₃ ⟶ Y₂')} (H : IsInterchange τ τ' E E') {T : Y₃.Obj}
  {t₀ t₁ t₂ : Y₂.Obj} {t₀' t₁' t₂' : Y₂'.Obj} (g₀ : objMap (E 0) T = t₀) (g₁ : objMap (E 1) T = t₁)
  (g₂ : objMap (E 2) T = t₂) (g₀' : objMap (E' 0) T = t₀') (g₁' : objMap (E' 1) T = t₁')
  (g₂' : objMap (E' 2) T = t₂') {o₁ o₂ : ((labelledWells b).space x ⦋1⦌).Obj}
  {u : 𝟙_ B ⟶ (sheetValue h.target F b).obj (hoCat.mk o₁)}
  {v : 𝟙_ B ⟶ (sheetValue h.target F b).obj (hoCat.mk o₂)} {s₁ s₂ s : (Discs.Bord 1 b).Obj}
  {T₁ : (Fill f s₁).Obj} {T₂ : (Fill f s₂).Obj} {T₃ : (Fill f s).Obj}

include H g₀ g₁ g₂ g₀' g₁' g₂'

/-- **The first family in the last column on the left, and the second one in the first column on
the right**: the products agree. -/
theorem tensorAt_eq_of_interchange {c₀₀ c₀₁ c₁₀ : SheetOver s₁} {c₂₂ c₂₁ c₁₂ : SheetOver s₂}
    {c : SheetOver s} (e₀₁ : IsRightUnitAt h τ' u t₀' c₀₀ c₀₁ T₁)
    (e₂₁ : IsLeftUnitAt h τ' v t₂' c₂₂ c₂₁ T₂) (e₁₀ : IsRightUnitAt h τ v t₀ c₀₀ c₁₀ T₁)
    (e₁₂ : IsLeftUnitAt h τ u t₂ c₂₂ c₁₂ T₂) (r₁ r₂ r₃ k₁ k₂ k₃) (e₁ : SheetOver s₁)
    (e₂ : SheetOver s₂) (e : SheetOver s) :
    tensorAt h τ (L := t₁) (T₁ := T₁) (T₂ := T₂) (T := T₃) c₀₁ c₂₁ c r₁ r₂ r₃ e₁ e₂ e =
      tensorAt h τ' (L := t₁') c₁₀ c₁₂ c k₁ k₂ k₃ e₁ e₂ e := by
  obtain ⟨_, _, _, e₀₁⟩ := e₀₁
  obtain ⟨_, _, _, e₂₁⟩ := e₂₁
  obtain ⟨_, _, _, e₁₀⟩ := e₁₀
  obtain ⟨_, _, _, e₁₂⟩ := e₁₂
  have K {s : (Discs.Bord 1 b).Obj} (c c' : SheetOver s) (t : (Fill f s).Obj) (e : SheetOver s) :
      ((e.change h F c).app (hoCat.mk t)).hom ≫
        (sheetValue h.target F b).map (c.changeAt h c' t).hom =
          ((e.change h F c').app (hoCat.mk t)).hom :=
    congrArg (fun φ => φ.hom.app (hoCat.mk t)) (e.change_trans h F c c')
  have key := H.tensorHom_comp_eq g₀ g₁ g₂ g₀' g₁' g₂' (r₀₁ := r₁) (r₂₁ := r₂) (r₁₁ := r₃)
    (c₁₀ := k₁) (c₁₂ := k₂) (c₁₁ := k₃)
    ((congrArg (((e₁.change h F c₀₀).app (hoCat.mk T₁)).hom ≫ ·) e₀₁).trans (K c₀₀ c₀₁ T₁ e₁))
    ((congrArg (((e₂.change h F c₂₂).app (hoCat.mk T₂)).hom ≫ ·) e₂₁).trans (K c₂₂ c₂₁ T₂ e₂))
    ((congrArg (((e₁.change h F c₀₀).app (hoCat.mk T₁)).hom ≫ ·) e₁₀).trans (K c₀₀ c₁₀ T₁ e₁))
    ((congrArg (((e₂.change h F c₂₂).app (hoCat.mk T₂)).hom ≫ ·) e₁₂).trans (K c₂₂ c₁₂ T₂ e₂))
  exact Iso.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((e.change h F c).app (hoCat.mk T₃)).inv) key).trans (Category.assoc _ _ _)))

/-- **The first family in the last column on the right, and the second one in the first column on
the left**: the products differ by the braiding. -/
theorem tensorAt_eq_braiding_of_interchange {c₀₂ c₀₁ c₁₂ : SheetOver s₁}
    {c₂₀ c₂₁ c₁₀ : SheetOver s₂} {c : SheetOver s} (e₀₁ : IsLeftUnitAt h τ' u t₀' c₀₂ c₀₁ T₁)
    (e₂₁ : IsRightUnitAt h τ' v t₂' c₂₀ c₂₁ T₂) (e₁₂ : IsRightUnitAt h τ v t₂ c₀₂ c₁₂ T₁)
    (e₁₀ : IsLeftUnitAt h τ u t₀ c₂₀ c₁₀ T₂) (r₁ r₂ r₃ k₁ k₂ k₃) (e₁ : SheetOver s₁)
    (e₂ : SheetOver s₂) (e : SheetOver s) :
    tensorAt h τ (L := t₁) (T₁ := T₁) (T₂ := T₂) (T := T₃) c₀₁ c₂₁ c r₁ r₂ r₃ e₁ e₂ e =
      β_ _ _ ≪≫ tensorAt h τ' (L := t₁') c₁₀ c₁₂ c k₁ k₂ k₃ e₂ e₁ e := by
  obtain ⟨_, _, _, e₀₁⟩ := e₀₁
  obtain ⟨_, _, _, e₂₁⟩ := e₂₁
  obtain ⟨_, _, _, e₁₀⟩ := e₁₀
  obtain ⟨_, _, _, e₁₂⟩ := e₁₂
  have K {s : (Discs.Bord 1 b).Obj} (c c' : SheetOver s) (t : (Fill f s).Obj) (e : SheetOver s) :
      ((e.change h F c).app (hoCat.mk t)).hom ≫
        (sheetValue h.target F b).map (c.changeAt h c' t).hom =
          ((e.change h F c').app (hoCat.mk t)).hom :=
    congrArg (fun φ => φ.hom.app (hoCat.mk t)) (e.change_trans h F c c')
  have key := H.tensorHom_comp_eq_braiding g₀ g₁ g₂ g₀' g₁' g₂' (r₀₁ := r₁) (r₂₁ := r₂)
    (r₁₁ := r₃) (c₁₀ := k₁) (c₁₂ := k₂) (c₁₁ := k₃)
    ((congrArg (((e₁.change h F c₀₂).app (hoCat.mk T₁)).hom ≫ ·) e₀₁).trans (K c₀₂ c₀₁ T₁ e₁))
    ((congrArg (((e₂.change h F c₂₀).app (hoCat.mk T₂)).hom ≫ ·) e₂₁).trans (K c₂₀ c₂₁ T₂ e₂))
    ((congrArg (((e₁.change h F c₀₂).app (hoCat.mk T₁)).hom ≫ ·) e₁₂).trans (K c₀₂ c₁₂ T₁ e₁))
    ((congrArg (((e₂.change h F c₂₀).app (hoCat.mk T₂)).hom ≫ ·) e₁₀).trans (K c₂₀ c₁₀ T₂ e₂))
  refine Iso.ext ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((e.change h F c).app (hoCat.mk T₃)).inv) key).trans ?_))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Interchange

/-- Products `τ` along the rows and `τ'` along the columns of grids, with the unit `u`. -/
structure AreGridProducts (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F)
  (τ' : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F)
  (u : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))) : Prop where
  interchange : IsInterchange τ τ' (fun j => strictGrids.map (x := x) (𝟙 ⦋2⦌) (δ (j : Fin 3)))
    fun i => strictGrids.map (δ (i : Fin 3)) (𝟙 ⦋2⦌)
  row_right : IsRightUnit τ (strictGrids.map (σ 0) (𝟙 _)) u.hom
  row_left : IsLeftUnit τ (strictGrids.map (σ 1) (𝟙 _)) u.hom
  column_right : IsRightUnit τ' (strictGrids.map (𝟙 _) (σ 0)) u.hom
  column_left : IsLeftUnit τ' (strictGrids.map (𝟙 _) (σ 1)) u.hom

namespace AreGridProducts

variable {τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F}
  {τ' : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (δ (1 : Fin 3))) ⋙ F}
  {u : 𝟙_ B ≅ F.obj (hoCat.mk (strictGrids.unit x ⦋1⦌ ⦋1⦌))} (H : AreGridProducts τ τ' u)
  {t : ((labelledPairs b).space x ⦋2⦌).Obj} {t₀ t₁ t₂ : ((labelledPairs b).space x ⦋1⦌).Obj}
  {l₀ l₁ l₂ : ((labelledWells b).space x ⦋2⦌).Obj}
  (ht₀ : objMap (ColumnSystem.restrict (δ 0)) t = t₀)
  (ht₁ : objMap (ColumnSystem.restrict (δ 1)) t = t₁)
  (ht₂ : objMap (ColumnSystem.restrict (δ 2)) t = t₂)
  (hl₀ : objMap labelledPairs.left t = l₀) (hl₁ : objMap labelledPairs.both t = l₁)
  (hl₂ : objMap labelledPairs.right t = l₂) {s₁ s₂ s : (Discs.Bord 1 b).Obj}
  {T₁ : (Fill f s₁).Obj} {T₂ : (Fill f s₂).Obj} {T₃ : (Fill f s).Obj}

include ht₀ ht₁ ht₂ hl₀ hl₁ hl₂ H

/-- **The first family in the last column on the left, and the second one in the first column on
the right**: the products agree. -/
theorem tensorAt_eq {c₀₀ c₀₁ c₁₀ : SheetOver s₁} {c₂₂ c₂₁ c₁₂ : SheetOver s₂} {c : SheetOver s}
    (e₀₁ : IsRightUnitAt h (columnProduct h.target τ' b) (sheetUnit h.target u b).hom t₀ c₀₀ c₀₁ T₁)
    (e₂₁ : IsLeftUnitAt h (columnProduct h.target τ' b) (sheetUnit h.target u b).hom t₂ c₂₂ c₂₁ T₂)
    (e₁₀ : IsRightUnitAt h (rowProduct h.target τ b) (sheetUnit h.target u b).hom l₀ c₀₀ c₁₀ T₁)
    (e₁₂ : IsLeftUnitAt h (rowProduct h.target τ b) (sheetUnit h.target u b).hom l₂ c₂₂ c₁₂ T₂)
    (r₁ r₂ r₃ k₁ k₂ k₃) (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e : SheetOver s) :
    tensorAt h (rowProduct h.target τ b) (T₁ := T₁) (T₂ := T₂) (T := T₃) (L := l₁)
        c₀₁ c₂₁ c r₁ r₂ r₃ e₁ e₂ e =
      tensorAt h (columnProduct h.target τ' b) (L := t₁) c₁₀ c₁₂ c k₁ k₂ k₃ e₁ e₂ e :=
  tensorAt_eq_of_interchange h (rowProduct_interchange (b := b) h.target H.interchange)
    (T := t) hl₀ hl₁ hl₂ ht₀ ht₁ ht₂ e₀₁ e₂₁ e₁₀ e₁₂ r₁ r₂ r₃ k₁ k₂ k₃ e₁ e₂ e

/-- **The first family in the last column on the right, and the second one in the first column on
the left**: the products differ by the braiding. -/
theorem tensorAt_eq_braiding {c₀₂ c₀₁ c₁₂ : SheetOver s₁} {c₂₀ c₂₁ c₁₀ : SheetOver s₂}
    {c : SheetOver s}
    (e₀₁ : IsLeftUnitAt h (columnProduct h.target τ' b) (sheetUnit h.target u b).hom t₀ c₀₂ c₀₁ T₁)
    (e₂₁ : IsRightUnitAt h (columnProduct h.target τ' b) (sheetUnit h.target u b).hom t₂ c₂₀ c₂₁ T₂)
    (e₁₂ : IsRightUnitAt h (rowProduct h.target τ b) (sheetUnit h.target u b).hom l₂ c₀₂ c₁₂ T₁)
    (e₁₀ : IsLeftUnitAt h (rowProduct h.target τ b) (sheetUnit h.target u b).hom l₀ c₂₀ c₁₀ T₂)
    (r₁ r₂ r₃ k₁ k₂ k₃) (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e : SheetOver s) :
    tensorAt h (rowProduct h.target τ b) (T₁ := T₁) (T₂ := T₂) (T := T₃) (L := l₁)
        c₀₁ c₂₁ c r₁ r₂ r₃ e₁ e₂ e =
      β_ _ _ ≪≫ tensorAt h (columnProduct h.target τ' b) (L := t₁) c₁₀ c₁₂ c k₁ k₂ k₃ e₂ e₁ e :=
  tensorAt_eq_braiding_of_interchange h (rowProduct_interchange (b := b) h.target H.interchange)
    (T := t) hl₀ hl₁ hl₂ ht₀ ht₁ ht₂ e₀₁ e₂₁ e₁₂ e₁₀ r₁ r₂ r₃ k₁ k₂ k₃ e₁ e₂ e

end AreGridProducts

end AdditionalLemmas.CircleCore

end

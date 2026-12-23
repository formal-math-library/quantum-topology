/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.RowFaces
import Canon.Lemmas.CircleCore.States.RowProducts

/-!
# Products of states with a line between them

The value of a state in two colours with a line between them is the product of the values of its
colours. These products do not change if a level of the surfaces is forgotten.

## Main definitions and results

* `AdditionalLemmas.CircleCore.RowStates.ofFace_comp_tensorAt`: a level may be forgotten before or after
  states in a row are multiplied.
* `AdditionalLemmas.CircleCore.rowValues`: the products of states in two colours.
-/

open CategoryTheory MonoidalCategory Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs (Bord Filled)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) {b : ℕ}

section Face

variable {Z : Stack (b + 1)} {Y : Colouring Z 2} {P : Y.Ground} {N : (Bord 2 (b + 1)).Obj}
  {N' : (Bord 2 b).Obj} {i : Fin (b + 2)} {u : (Z.over (Y.site pairSides P)).space.carrier}
  {D : NUpleSimplicialSpace.{0} 1} {p : D ⟶ (Functor.const _).obj Δ[0]} {q : D ⟶ Fill f N}
  (X : RowStates f (fun _ : Fin 1 => u) p q) (hN : objMap (gridsMap (𝟙 _) (𝟙 _) (δ i)) N = N')
  {t : D.Obj}

/-- The columns of a label without one of the levels. -/
theorem RowStates.objMap_label_face {φ : ⦋1⦌ ⟶ ⦋2⦌} {w : Filled f 1 (b + 1) 0} {w' : Filled f 1 b 0}
    {c : SheetOver w.bordism} (hw : w.face i = w')
    (hc : objMap (ColumnSystem.restrict φ) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c.label h) w.cell) : objMap (ColumnSystem.restrict φ)
        (objMap ((X.face i hN).label h.target.point h.sheets) t) =
      objMap ((c.face (objMap_bordism hw)).label h) w'.cell := by
  rw [← X.label_face]
  exact (congrArg (fun g => objMap g (objMap (X.label h.target.point h.sheets) t))
    (labelledWells.restrict_comp_face i φ).symm).trans ((congrArg (objMap _) hc).trans
      (c.objMap_label h (objMap_bordism hw) (map_cell hw)))

variable {w₁ w₂ w : Filled f 1 (b + 1) 0} {w₁' w₂' w' : Filled f 1 b 0} (g₁ : w₁.face i = w₁')
  (g₂ : w₂.face i = w₂') (g : w.face i = w') {c₁ : SheetOver w₁.bordism} {c₂ : SheetOver w₂.bordism}
  {c : SheetOver w.bordism}

/-- **A level of the surfaces may be forgotten before or after states in a row are multiplied.** -/
theorem RowStates.ofFace_comp_tensorAt
    (k₁ : objMap (ColumnSystem.restrict (δ 0)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c₁.label h) w₁.cell)
    (k₂ : objMap (ColumnSystem.restrict (δ 2)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c₂.label h) w₂.cell)
    (k : objMap (ColumnSystem.restrict (δ 1)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c.label h) w.cell)
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    (e₁' : SheetOver w₁'.bordism) (e₂' : SheetOver w₂'.bordism) (e' : SheetOver w'.bordism) :
    (ofFace h F g₁ e₁' e₁ ⊗ᵢ ofFace h F g₂ e₂' e₂) ≪≫
        SheetOver.tensorAt h (rowProduct h.target τ (b + 1)) c₁ c₂ c k₁ k₂ k e₁ e₂ e =
      SheetOver.tensorAt h (rowProduct h.target τ b) _ _ _ (X.objMap_label_face h hN g₁ k₁)
        (X.objMap_label_face h hN g₂ k₂) (X.objMap_label_face h hN g k) e₁' e₂' e' ≪≫
          ofFace h F g e' e :=
  SheetOver.faceAt_comp_tensorAt h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (rowProduct_face h.target τ i (congrArg (fun l => objMap l t)
      (X.label_face i hN h.target.point h.sheets)) _ _ _ k₁ k₂ k _ _ _)

end Face

/-- The product of states with a line between them does not change if a level is forgotten. -/
theorem rowIso_face {v : Filled f 2 (b + 1) 0} (i : Fin (b + 2)) (hv : IsSeparated v.bordism)
    (hv' : IsSeparated (v.face i).bordism) {w₁ w₂ w : Filled f 1 (b + 1) 0}
    {w₁' w₂' w' : Filled f 1 b 0} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) (h₁' : (v.face i).fold ![1, 0] = w₁')
    (h₂' : (v.face i).fold ![0, 1] = w₂') (h₃' : (v.face i).fold ![1, 1] = w')
    (g₁ : w₁.face i = w₁') (g₂ : w₂.face i = w₂') (g₃ : w.face i = w')
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    (e₁' : SheetOver w₁'.bordism) (e₂' : SheetOver w₂'.bordism) (e' : SheetOver w'.bordism) :
    (ofFace h F g₁ e₁' e₁ ⊗ᵢ ofFace h F g₂ e₂' e₂) ≪≫ rowIso h τ hv h₁ h₂ h₃ e₁ e₂ e =
      rowIso h τ hv' h₁' h₂' h₃' e₁' e₂' e' ≪≫ ofFace h F g₃ e' e := by
  obtain ⟨c, u, _, X, rfl⟩ := hv.exists_isLabelMap h
  have hL := Chart.isLabel_label h X (t := v.cell) rfl
  have n₁ := objMap_fold_bordism h₁
  have n₂ := objMap_fold_bordism h₂
  have n₃ := objMap_fold_bordism h₃
  let c₁ : SheetOver w₁.bordism := Chart.over n₁ Chart.pairSides_first u
  let c₂ : SheetOver w₂.bordism := Chart.over n₂ Chart.pairSides_second u
  let c₃ : SheetOver w.bordism := Chart.over n₃ Chart.pairSides_both u
  have k₁ := hL.restrict n₁ Chart.pairSides_first (map_fold_cell h₁)
  have k₂ := hL.restrict n₂ Chart.pairSides_second (map_fold_cell h₂)
  have k₃ := hL.restrict n₃ Chart.pairSides_both (map_fold_cell h₃)
  have hY : (c.colouring.face i).bordism 0 = (v.face i).bordism :=
    (c.colouring.reindex_bordism i).symm.trans ((objMap_level (δ i) _).symm.trans
      (congrArg (objMap (gridsMap (𝟙 _) (𝟙 _) (δ i))) c.bordism_eq))
  have key {N : (Bord 1 (b + 1)).Obj} {γ : Fin 2 → Fin 2} {φ : ⦋1⦌ ⟶ ⦋2⦌}
      (n : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) v.bordism = N)
      (hφ : ∀ β, γ β = if φ ≫ pairSides β = 𝟙 _ then 1 else 0) :=
    congrArg Subtype.val ((c.isFold_fold n).faceSheet_sheet i (P := c.ground)
      (P' := (c.fold n).ground) subset_rfl φ (eq_comp_of_eq_succ hφ)
      (eq_one_or_eq_zero_of_eq_zero hφ) u)
  have H := rowIso_eq_tensorAt h τ hv h₁ h₂ h₃ e₁ e₂ e c.bordism_eq X (t := v.cell) rfl
    (c₁ := c₁) (c₂ := c₂) (c := c₃) (f₁ := c.isFold_fold n₁) (f₂ := c.isFold_fold n₂)
    (f₃ := c.isFold_fold n₃) (k₁ := subset_rfl) (k₂ := subset_rfl) (k₃ := subset_rfl) rfl rfl rfl
    k₁ k₂ k₃
  have H' := rowIso_eq_tensorAt h τ hv' h₁' h₂' h₃' e₁' e₂' e' hY (P := c.ground) (X.face i rfl)
    (t := v.cell) rfl (c₁ := c₁.face (objMap_bordism g₁)) (c₂ := c₂.face (objMap_bordism g₂))
    (c := c₃.face (objMap_bordism g₃)) (f₁ := (c.isFold_fold n₁).face i)
    (f₂ := (c.isFold_fold n₂).face i) (f₃ := (c.isFold_fold n₃).face i) (P₁ := (c.fold n₁).ground)
    (P₂ := (c.fold n₂).ground) (P₃ := (c.fold n₃).ground) (k₁ := subset_rfl) (k₂ := subset_rfl)
    (k₃ := subset_rfl) (key n₁ Chart.pairSides_first) (key n₂ Chart.pairSides_second)
    (key n₃ Chart.pairSides_both) (X.objMap_label_face h rfl g₁ k₁)
    (X.objMap_label_face h rfl g₂ k₂) (X.objMap_label_face h rfl g₃ k₃)
  exact (congrArg (_ ≪≫ ·) H).trans ((X.ofFace_comp_tensorAt h τ rfl g₁ g₂ g₃ k₁ k₂ k₃ e₁ e₂ e e₁'
    e₂' e').trans (congrArg (· ≪≫ _) H'.symm))

/-- **The products of states in two colours with a line between them.** -/
def rowValues : PairValues h F IsSeparated where
  iso hv _ _ _ h₁ h₂ h₃ e₁ e₂ e := rowIso h τ hv h₁ h₂ h₃ e₁ e₂ e
  change _ _ _ _ h₁ h₂ h₃ e₁ e₁' e₂ e₂' e e' := rowValue_change h τ h₁ h₂ h₃ e₁ e₂ e _ e₁' e₂' e'
  natural hv _ _ _ h₁ h₂ h₃ e₁ e₂ e :=
    rowValue_natural h τ (hv.exists_isLabelMap h).choose_spec.choose_spec.choose_spec h₁ h₂ h₃ e₁ e₂
      e
  face i hv hv' _ _ _ _ _ _ h₁ h₂ h₃ h₁' h₂' h₃' g₁ g₂ g₃ e₁ e₂ e e₁' e₂' e' :=
    rowIso_face h τ i hv hv' h₁ h₂ h₃ h₁' h₂' h₃' g₁ g₂ g₃ e₁ e₂ e e₁' e₂' e'

end AdditionalLemmas.CircleCore

end

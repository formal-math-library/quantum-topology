/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.BesideProducts
import Canon.Lemmas.CircleCore.States.PairLines
import Canon.Lemmas.CircleCore.States.RowPaths
import Canon.Lemmas.CircleCore.States.RowValue
import Mathlib.CategoryTheory.Extensive

/-!
# Products of states in a row

If a line runs between the two colours of a planar surface, then states in the two colours form a
row. So the value of a state on the surface is the product of the values of the states on the single
colours. It does not depend on the line.

## Main definitions and results

* `AdditionalLemmas.CircleCore.Chart.IsLabel`: labels of states in a row.
* `AdditionalLemmas.CircleCore.Chart.rowAt`: the product of states in a row, with
  `AdditionalLemmas.CircleCore.Chart.rowAt_eq`: it does not depend on the line.
* `AdditionalLemmas.CircleCore.rowIso`: the product of the values of states in two colours, with
  `AdditionalLemmas.CircleCore.rowIso_eq_tensorAt`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {a b m : ℕ}

namespace Chart

section Label

variable {N : (Discs.Bord m b).Obj} {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {c c' : Chart N}

/-- **Labels of a sheet with states in a row.** -/
def IsLabel (u : c.Rows s) (T : (Fill f N).Obj) (L : ((labelledWells b).space x ⦋a⦌).Obj) : Prop :=
  ∃ X : RowStates f (fun _ : Fin 1 => u) (toPoint _) (constHom T ((Functor.const _).obj Δ[0])),
    X.label h.target.point h.sheets = constHom L _

theorem isLabel_label {u : c.Rows s} {D : NUpleSimplicialSpace.{0} 1}
    {p : D ⟶ (Functor.const _).obj Δ[0]} {q : D ⟶ Fill f N}
    (X : RowStates f (fun _ : Fin 1 => u) p q) {t : D.Obj} {T : (Fill f N).Obj}
    (ht : objMap q t = T) : IsLabel h u T (objMap (X.label h.target.point h.sheets) t) := by
  subst ht
  exact ⟨X.comp (constHom t _)
    (NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) (constHom_comp t q),
      (X.comp_label _ _ _ _ _).symm.trans (constHom_comp t _)⟩

/-- Labels of a sheet, for all states in its colours at once. -/
def IsLabelMap (u : c.Rows s) (g : Fill f N ⟶ (labelledWells b).space x ⦋a⦌) : Prop :=
  ∃ X : RowStates f (fun _ : Fin 1 => u) (toPoint _) (𝟙 (Fill f N)),
    X.label h.target.point h.sheets = g

/-- **States can be put into a row** in every sheet with lines between the colours. -/
theorem exists_isLabelMap (hm : m ≤ 3)
    (hs : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) (u : c.Rows s) :
    ∃ g : Fill f N ⟶ _, IsLabelMap h u g := by
  obtain ⟨X, -⟩ := exists_rowStates x (γ := id) h.target h.clusters hm c.bordism_eq hs
    (fun _ => u) (toPoint _) (𝟙 _) (Limits.initial.to _) (y := Limits.initial.to _)
    ⟨fun _ => Limits.initial.hom_ext _ _, fun _ => Limits.initial.hom_ext _ _⟩
    ⟨Limits.initial.to _, Limits.initial.hom_ext _ _⟩ (Limits.initial.hom_ext _ _)
  exact ⟨_, X, rfl⟩

variable {h} {u v : c.Rows s} {T : (Fill f N).Obj} {L L' : ((labelledWells b).space x ⦋a⦌).Obj}
  {g : Fill f N ⟶ (labelledWells b).space x ⦋a⦌}

theorem IsLabelMap.isLabel (hg : IsLabelMap h u g) (T : (Fill f N).Obj) :
    IsLabel h u T (objMap g T) := by
  obtain ⟨X, rfl⟩ := hg
  exact isLabel_label h X rfl

theorem IsLabelMap.comp_restrict (hg : IsLabelMap h u g) {N' : (Discs.Bord 1 b).Obj}
    {γ : Fin m → Fin 2} (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N')
    {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) :
    g ≫ ColumnSystem.restrict φ =
      Fill.fold f (SegalGamma.ofFun γ) hN ≫ (Chart.over hN hφ u).label h := by
  obtain ⟨X, rfl⟩ := hg
  exact (X.label_comp_restrict h hN hφ).trans (congrArg (· ≫ _) (Category.id_comp _))

/-- Labels do not depend on the pits of the sheet. -/
theorem IsLabel.congr (hL : IsLabel h u T L) {u' : c'.Rows s} (hu : u.1 = u'.1) :
    IsLabel h u' T L := by
  obtain ⟨X, hX⟩ := hL
  exact ⟨rowStates (fun _ => hu) X, (label_rowStates (fun _ => hu) X _ _).trans hX⟩

/-- **The columns of a label.** -/
theorem IsLabel.restrict (hL : IsLabel h u T L) {N' : (Discs.Bord 1 b).Obj} {γ : Fin m → Fin 2}
    (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') {φ : ⦋1⦌ ⟶ ⦋a⦌}
    (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {t : (Fill f N').Obj}
    (ht : objMap (Fill.fold f _ hN) T = t) :
    objMap (ColumnSystem.restrict φ) L = objMap ((Chart.over hN hφ u).label h) t := by
  obtain ⟨X, hX⟩ := hL
  have hD : @NUpleSimplicialSpace.Obj 1 ((Functor.const _).obj Δ[0]) :=
    SSet.stdSimplex.obj₀Equiv.symm 0
  have e := X.label_comp_restrict h hN hφ
  rw [hX, constHom_comp, constHom_comp, constHom_comp, ht] at e
  exact (objMap_constHom _ hD).symm.trans ((congrArg (objMap · hD) e).trans (objMap_constHom _ hD))

/-- **Two labels are joined** over the change of their columns. -/
theorem IsLabel.exists_map (hm : m ≤ 3)
    (hs : ∀ β, (s β).toOrderHom 0 = 0 ∧ (s β).toOrderHom (Fin.last _) = 1) (hL : IsLabel h u T L)
    (hL' : IsLabel h v T L') : ∃ ψ : hoCat.mk L ⟶ hoCat.mk L',
      ∀ {N' : (Discs.Bord 1 b).Obj} {γ : Fin m → Fin 2}
        (hN : objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) N = N') {φ : ⦋1⦌ ⟶ ⦋a⦌}
        (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0) {t : (Fill f N').Obj},
        objMap (Fill.fold f (SegalGamma.ofFun γ) hN) T = t →
          HEq ((hoCat.map (ColumnSystem.restrict φ)).map ψ)
            ((Chart.over hN hφ u).changeAt h (Chart.over hN hφ v) t).hom := by
  obtain ⟨X, hX⟩ := hL
  obtain ⟨X', hX'⟩ := hL'
  let hD : @NUpleSimplicialSpace.Obj 1 ((Functor.const _).obj Δ[0]) :=
    SSet.stdSimplex.obj₀Equiv.symm 0
  obtain rfl : objMap (X.label h.target.point h.sheets) hD = L :=
    (congrArg (objMap · hD) hX).trans (objMap_constHom _ hD)
  obtain rfl : objMap (X'.label h.target.point h.sheets) hD = L' :=
    (congrArg (objMap · hD) hX').trans (objMap_constHom _ hD)
  obtain ⟨ψ, hψ⟩ := exists_map_label h hm hs X X' hD
  refine ⟨ψ, fun hN _ hφ _ ht => hψ hN hφ ?_⟩
  rw [constHom_comp, ht, objMap_constHom]

end Label

section Product

variable {N : (Discs.Bord 2 b).Obj} {N₁ N₂ N₃ : (Discs.Bord 1 b).Obj}
  (h₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) N = N₁)
  (h₂ : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) N = N₂)
  (h₃ : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) N = N₃)

theorem pairSides_first (β : Fin 2) : (![1, 0] : Fin 2 → Fin 2) β =
    if δ 0 ≫ pairSides β = 𝟙 _ then 1 else 0 := by
  revert β
  decide

theorem pairSides_second (β : Fin 2) : (![0, 1] : Fin 2 → Fin 2) β =
    if δ 2 ≫ pairSides β = 𝟙 _ then 1 else 0 := by
  revert β
  decide

theorem pairSides_both (β : Fin 2) : (![1, 1] : Fin 2 → Fin 2) β =
    if δ 1 ≫ pairSides β = 𝟙 _ then 1 else 0 := by
  revert β
  decide

variable {h} {T : (Fill f N).Obj} {t₁ : (Fill f N₁).Obj} {t₂ : (Fill f N₂).Obj}
  {t₃ : (Fill f N₃).Obj} (ht₁ : objMap (Fill.fold f _ h₁) T = t₁)
  (ht₂ : objMap (Fill.fold f _ h₂) T = t₂) (ht₃ : objMap (Fill.fold f _ h₃) T = t₃)
  {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F)
  (e₁ : SheetOver N₁) (e₂ : SheetOver N₂) (e₃ : SheetOver N₃) {c c' : Chart N}
  {u v : c.Rows pairSides} {u' : c'.Rows pairSides} {L L' : ((labelledWells b).space x ⦋2⦌).Obj}

/-- **The product of the values of two states in a row**, in any sheets. -/
def rowAt (hL : IsLabel h u T L) :
    (e₁.value h F).obj (hoCat.mk t₁) ⊗ (e₂.value h F).obj (hoCat.mk t₂) ≅
      (e₃.value h F).obj (hoCat.mk t₃) :=
  SheetOver.tensorAt h (rowProduct h.target τ b) _ _ _ (hL.restrict h₁ pairSides_first ht₁)
    (hL.restrict h₂ pairSides_second ht₂) (hL.restrict h₃ pairSides_both ht₃) e₁ e₂ e₃

theorem rowAt_eq_rowAt (hL : IsLabel h u T L) (hL' : IsLabel h v T L') :
    rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL = rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL' := by
  obtain ⟨ψ, hψ⟩ := hL.exists_map (by norm_num) (by decide) hL'
  exact SheetOver.tensorAt_of_map h _ _ _ _ _ _ _ _ _ _ (hψ h₁ pairSides_first ht₁)
    (hψ h₂ pairSides_second ht₂) (hψ h₃ pairSides_both ht₃)

theorem rowAt_congr (hc : ∀ β, c'.colouring.part β ⊆ c.colouring.part β) (hL : IsLabel h u T L)
    (hu : u.1 = u'.1) : rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL =
      rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ (hL.congr hu) :=
  SheetOver.tensorAt_congr h _ _ _ _ _ _ _ _ _ _ rfl (column_congr h₁ pairSides_first hc hu)
    (column_congr h₂ pairSides_second hc hu) (column_congr h₃ pairSides_both hc hu)

/-- **The product does not depend on the line** between the colours. -/
theorem rowAt_eq (hL : IsLabel h u T L) (hL' : IsLabel h u' T L') :
    rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL = rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL' := by
  obtain ⟨i, v, v', w, w', hw, hw', hi⟩ := exists_inter u u'
  obtain ⟨g, hg⟩ := exists_isLabelMap h (by norm_num) (by decide) w
  obtain ⟨g', hg'⟩ := exists_isLabelMap h (by norm_num) (by decide) w'
  have hX := hg.isLabel T
  have hX' := hg'.isLabel T
  rw [rowAt_eq_rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hL hX,
    rowAt_congr h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ (fun β => (hi β).trans Set.inter_subset_left) hX hw,
    rowAt_eq_rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ (hX.congr hw) (hX'.congr hw'),
    ← rowAt_congr h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ (fun β => (hi β).trans Set.inter_subset_right) hX'
      hw', rowAt_eq_rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ hX' hL']

/-- **The product is natural.** -/
theorem rowAt_natural {g : Fill f N ⟶ (labelledWells b).space x ⦋2⦌} (hg : IsLabelMap h u g)
    {T' : (Fill f N).Obj} {t₁' : (Fill f N₁).Obj} {t₂' : (Fill f N₂).Obj} {t₃' : (Fill f N₃).Obj}
    (ht₁' : objMap (Fill.fold f _ h₁) T' = t₁') (ht₂' : objMap (Fill.fold f _ h₂) T' = t₂')
    (ht₃' : objMap (Fill.fold f _ h₃) T' = t₃') {φ : hoCat.mk T ⟶ hoCat.mk T'}
    {ψ₁ : hoCat.mk t₁ ⟶ hoCat.mk t₁'} {ψ₂ : hoCat.mk t₂ ⟶ hoCat.mk t₂'}
    {ψ₃ : hoCat.mk t₃ ⟶ hoCat.mk t₃'} (k₁ : HEq ((hoCat.map (Fill.fold f _ h₁)).map φ) ψ₁)
    (k₂ : HEq ((hoCat.map (Fill.fold f _ h₂)).map φ) ψ₂)
    (k₃ : HEq ((hoCat.map (Fill.fold f _ h₃)).map φ) ψ₃) :
    ((e₁.value h F).map ψ₁ ⊗ₘ (e₂.value h F).map ψ₂) ≫
        (rowAt h₁ h₂ h₃ ht₁' ht₂' ht₃' τ e₁ e₂ e₃ (hg.isLabel T')).hom =
      (rowAt h₁ h₂ h₃ ht₁ ht₂ ht₃ τ e₁ e₂ e₃ (hg.isLabel T)).hom ≫ (e₃.value h F).map ψ₃ := by
  obtain ⟨φ', H⟩ := exists_heq_map g φ
  exact SheetOver.tensorAt_natural h _ _ _ _ _ _ _ _ _ _ _ _ _
    (H (hg.comp_restrict h₁ pairSides_first) ht₁ ht₁' k₁)
    (H (hg.comp_restrict h₂ pairSides_second) ht₂ ht₂' k₂)
    (H (hg.comp_restrict h₃ pairSides_both) ht₃ ht₃' k₃)

end Product

end Chart

section Fold

variable {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {Z Z' Z'' : Stack b} {Y : Colouring Z m} {Y' : Colouring Z' 1}
  {Y'' : Colouring Z'' 1} {γ : Fin m → Fin 2} {P : Y.Ground} {P' : Y'.Ground} {P'' : Y''.Ground}

/-- A column of a sheet does not depend on the height of its colours. -/
theorem Colouring.IsFold.column_congr (h' : Y.IsFold Y' γ) (h'' : Y.IsFold Y'' γ) (hP' : P'.1 ⊆ P.1)
    (hP'' : P''.1 ⊆ P.1) {φ : ⦋1⦌ ⟶ ⦋a⦌} (hφ : ∀ β, γ β = if φ ≫ s β = 𝟙 _ then 1 else 0)
    (u : (Z.over (Y.site s P)).space.carrier) : (h'.column hP' hφ u).1 = (h''.column hP'' hφ u).1 :=
  Prod.ext rfl (congrArg (fun t => Pits.flatten (Z.over (Y.site s P)) (_ \ t) u.1.2)
    (Set.iUnion_congr fun j => (h'.part j).trans (h''.part j).symm))

end Fold

section Value

open AdditionalLemmas.Discs (Bord Filled)

include h in
/-- States in two colours with a line between them form a row. -/
theorem IsSeparated.exists_isLabelMap {N : (Bord 2 b).Obj} (hN : IsSeparated N) :
    ∃ (c : Chart N) (u : c.Rows pairSides) (g : _), Chart.IsLabelMap h u g := by
  obtain ⟨S, Y, d, hY, hd⟩ := hN
  obtain ⟨u⟩ := Chart.nonempty_rows ⟨S, Y, hY, Y.wholePlate⟩ (hd _)
  exact ⟨_, u, Chart.exists_isLabelMap h (by norm_num) (by decide) u⟩

variable {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F).prod'
    (hoCat.map (strictGrids.map (δ (2 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (δ (1 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ F)

section Product

variable {v : Filled f 2 b 0} {w₁ w₂ w : Filled f 1 b 0} (h₁ : v.fold ![1, 0] = w₁)
  (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w) (e₁ : SheetOver w₁.bordism)
  (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism) {c c' : Chart v.bordism}
  {u : c.Rows pairSides} {u' : c'.Rows pairSides} {L L' : ((labelledWells b).space x ⦋2⦌).Obj}

/-- The product of the values of the colours of a state, along a sheet with a line. -/
def rowValue (hL : Chart.IsLabel h u v.cell L) :
    valueAt h F w₁ e₁ ⊗ valueAt h F w₂ e₂ ≅ valueAt h F w e :=
  Chart.rowAt (objMap_fold_bordism h₁) (objMap_fold_bordism h₂) (objMap_fold_bordism h₃)
    (map_fold_cell h₁) (map_fold_cell h₂) (map_fold_cell h₃) τ e₁ e₂ e hL

/-- It does not depend on the sheet. -/
theorem rowValue_eq (hL : Chart.IsLabel h u v.cell L) (hL' : Chart.IsLabel h u' v.cell L') :
    rowValue h τ h₁ h₂ h₃ e₁ e₂ e hL = rowValue h τ h₁ h₂ h₃ e₁ e₂ e hL' :=
  Chart.rowAt_eq _ _ _ _ _ _ τ e₁ e₂ e hL hL'

theorem rowValue_change (hL : Chart.IsLabel h u v.cell L) (e₁' : SheetOver w₁.bordism)
    (e₂' : SheetOver w₂.bordism) (e' : SheetOver w.bordism) :
    (changeAt h F w₁ e₁ e₁' ⊗ᵢ changeAt h F w₂ e₂ e₂') ≪≫ rowValue h τ h₁ h₂ h₃ e₁' e₂' e' hL =
      rowValue h τ h₁ h₂ h₃ e₁ e₂ e hL ≪≫ changeAt h F w e e' :=
  SheetOver.tensorAt_change (T₁ := w₁.cell) (T₂ := w₂.cell) (T := w.cell) h _ _ _ _ _ _ _ _ _ _ _ _
    _

end Product

theorem rowValue_natural {v : Filled f 2 b 1} {c : Chart v.bordism} {u : c.Rows pairSides}
    {g : Fill f v.bordism ⟶ (labelledWells b).space x ⦋2⦌} (hg : Chart.IsLabelMap h u g)
    {w₁ w₂ w : Filled f 1 b 1} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism)
    (e : SheetOver w.bordism) :
    ((e₁.value h F).map w₁.cell.hom ⊗ₘ (e₂.value h F).map w₂.cell.hom) ≫
        (rowValue (v := v.vertex 1) h τ (vertex_fold_eq h₁ 1) (vertex_fold_eq h₂ 1)
          (vertex_fold_eq h₃ 1) e₁ e₂ e (hg.isLabel _)).hom =
      (rowValue (v := v.vertex 0) h τ (vertex_fold_eq h₁ 0) (vertex_fold_eq h₂ 0)
        (vertex_fold_eq h₃ 0) e₁ e₂ e (hg.isLabel _)).hom ≫
          (e.value h F).map w.cell.hom :=
  Chart.rowAt_natural (T := v.cell.vertex 0) (T' := v.cell.vertex 1) (φ := v.cell.hom)
    (ψ₁ := w₁.cell.hom) (ψ₂ := w₂.cell.hom) (ψ₃ := w.cell.hom) (objMap_fold_bordism h₁)
    (objMap_fold_bordism h₂) (objMap_fold_bordism h₃) (map_fold_cell (vertex_fold_eq h₁ 0))
    (map_fold_cell (vertex_fold_eq h₂ 0)) (map_fold_cell (vertex_fold_eq h₃ 0)) τ e₁ e₂ e hg
    (map_fold_cell (vertex_fold_eq h₁ 1)) (map_fold_cell (vertex_fold_eq h₂ 1))
    (map_fold_cell (vertex_fold_eq h₃ 1)) (heq_chain_hom _ _ (map_fold_cell h₁))
    (heq_chain_hom _ _ (map_fold_cell h₂)) (heq_chain_hom _ _ (map_fold_cell h₃))

section Iso

variable {v : Filled f 2 b 0} (hv : IsSeparated v.bordism) {w₁ w₂ w : Filled f 1 b 0}
  (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
  (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)

/-- **The product of the values of states in two colours** with a line between them. -/
def rowIso : valueAt h F w₁ e₁ ⊗ valueAt h F w₂ e₂ ≅ valueAt h F w e :=
  rowValue h τ h₁ h₂ h₃ e₁ e₂ e
    ((hv.exists_isLabelMap h).choose_spec.choose_spec.choose_spec.isLabel v.cell)

/-- **The product can be computed in any sheet** with a line, from the label of any states in a row.
-/
theorem rowIso_eq_tensorAt {S S₁ S₂ S₃ : Stack b} {Y : Colouring S 2} {Y₁ : Colouring S₁ 1}
    {Y₂ : Colouring S₂ 1} {Y₃ : Colouring S₃ 1} (hY : Y.bordism 0 = v.bordism) {P : Y.Ground}
    {u : (S.over (Y.site pairSides P)).space.carrier} {D : NUpleSimplicialSpace.{0} 1}
    {p : D ⟶ (Functor.const _).obj Δ[0]} {q : D ⟶ Fill f v.bordism}
    (X : RowStates f (fun _ : Fin 1 => u) p q) {t : D.Obj} (ht : objMap q t = v.cell)
    {f₁ : Y.IsFold Y₁ ![1, 0]} {f₂ : Y.IsFold Y₂ ![0, 1]} {f₃ : Y.IsFold Y₃ ![1, 1]}
    {P₁ : Y₁.Ground} {P₂ : Y₂.Ground} {P₃ : Y₃.Ground} {k₁ : P₁.1 ⊆ P.1} {k₂ : P₂.1 ⊆ P.1}
    {k₃ : P₃.1 ⊆ P.1} {c₁ : SheetOver w₁.bordism} {c₂ : SheetOver w₂.bordism}
    {c : SheetOver w.bordism} (hc₁ : c₁.2.1 = (f₁.column k₁ Chart.pairSides_first u).1)
    (hc₂ : c₂.2.1 = (f₂.column k₂ Chart.pairSides_second u).1)
    (hc : c.2.1 = (f₃.column k₃ Chart.pairSides_both u).1)
    (g₁ : objMap (ColumnSystem.restrict (δ 0)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c₁.label h) w₁.cell)
    (g₂ : objMap (ColumnSystem.restrict (δ 2)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c₂.label h) w₂.cell)
    (g₃ : objMap (ColumnSystem.restrict (δ 1)) (objMap (X.label h.target.point h.sheets) t) =
      objMap (c.label h) w.cell) : rowIso h τ hv h₁ h₂ h₃ e₁ e₂ e =
        SheetOver.tensorAt h (rowProduct h.target τ b) c₁ c₂ c g₁ g₂ g₃ e₁ e₂ e := by
  let i : Chart v.bordism := ⟨S, Y, hY, P⟩
  have key {w' : Filled f 1 b 0} {γ : Fin 2 → Fin 2} (h' : v.fold γ = w') {φ : ⦋1⦌ ⟶ ⦋2⦌}
      (hφ : ∀ β, γ β = if φ ≫ pairSides β = 𝟙 _ then 1 else 0) {S' : Stack b} {Y' : Colouring S' 1}
      (f' : Y.IsFold Y' γ) {P' : Y'.Ground} (k' : P'.1 ⊆ P.1) :
      (Chart.over (c := i) (objMap_fold_bordism h') hφ u).2.1 = (f'.column k' hφ u).1 :=
    (i.isFold_fold (objMap_fold_bordism h')).column_congr f' subset_rfl k' hφ u
  refine (rowValue_eq h τ h₁ h₂ h₃ e₁ e₂ e _ (Chart.isLabel_label (c := i) h X ht)).trans ?_
  exact SheetOver.tensorAt_congr h _ _ _ _ _ _ _ _ _ _ rfl ((key h₁ _ f₁ k₁).trans hc₁.symm)
    ((key h₂ _ f₂ k₂).trans hc₂.symm) ((key h₃ _ f₃ k₃).trans hc.symm)

end Iso

end Value

end AdditionalLemmas.CircleCore

end

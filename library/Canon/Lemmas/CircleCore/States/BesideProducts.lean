/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.PairFaces
import Canon.Lemmas.CircleCore.States.PairProducts

/-!
# Products of states in two colours beside each other

If the surfaces of two colours lie beside each other, then the value of a state in both colours is
the product of the values of its colours. This does not depend on any choice.

## Main definitions and results

* `AdditionalLemmas.CircleCore.PairChart.columnAt_eq_of_isFramed`: the product does not depend on the
  chart.
* `AdditionalLemmas.CircleCore.columnValues`: the products of states in two colours, with
  `AdditionalLemmas.CircleCore.columnValues_iso`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set
open AdditionalLemmas.Discs (Bord Chain Filled)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ}

namespace PairChart

variable {s : (Bord 2 b).Obj} {i j : PairChart s} {p p' : ℝ × ℝ} {k l k' l' : Fin 4 → ℝ}

theorem IsFramed.nonempty_sheets (hi : i.IsFramed p k l) : Nonempty i.Sheets :=
  let ⟨u, _⟩ := exists_common hi hi (fun n => by simpa using hi.lt n) (fun _ => subset_rfl)
    ((sup_idem l).symm ▸ hi.subset) le_rfl le_rfl
  ⟨u⟩

theorem IsFramed.face {s : (Bord 2 (b + 1)).Obj} {s' : (Bord 2 b).Obj} {i : PairChart s}
    (hi : i.IsFramed p k l) (n : Fin (b + 2))
    (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ n)) s = s') :
    (i.face n hs).IsFramed p k l :=
  { hi with mem_openBox := fun q hq =>
      hi.mem_openBox q (hq.trans ((i.colouring.stack 0).face_le n)) }

variable (h : IsAdapted f x) {s₁ s₂ s₃ : (Bord 1 b).Obj}
  (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s₁)
  (hs₂ : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s₂)
  (hs₃ : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s₃) {T : (Fill f s).Obj}
  {t₁ : (Fill f s₁).Obj} {t₂ : (Fill f s₂).Obj} {t₃ : (Fill f s₃).Obj}
  (ht₁ : objMap (Fill.fold f _ hs₁) T = t₁) (ht₂ : objMap (Fill.fold f _ hs₂) T = t₂)
  (ht₃ : objMap (Fill.fold f _ hs₃) T = t₃)
  {B : Type*} [Category* B] [MonoidalCategory B] {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (labelledPairs.left (n := 1)) ⋙ sheetValue h.target F b).prod'
    (hoCat.map (labelledPairs.right (n := 1)) ⋙ sheetValue h.target F b) ⋙ tensor B ≅
      hoCat.map (labelledPairs.both (n := 1)) ⋙ sheetValue h.target F b)
  (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e₃ : SheetOver s₃)

/-- **The product does not depend on the chart.** -/
theorem columnAt_eq_of_isFramed (hi : i.IsFramed p k l) (hj : j.IsFramed p' k' l') (u : i.Sheets)
    (v : j.Sheets) : i.columnAt h u hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ =
      j.columnAt h v hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ := by
  have H := hi.reflTransGen hj
  clear hj
  induction H with
  | refl => exact i.columnAt_eq h u v hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃
  | tail _ H' ih =>
    obtain ⟨w, w', e⟩ := H'
    exact (ih w).trans ((columnAt_congr _ h hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ e).trans
      (columnAt_eq _ h w' v hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃))

end PairChart

/-- The class of a 3-morphism under a map. -/
theorem heq_chain_hom {X Y : NUpleSimplicialSpace.{0} 1} (p : X ⟶ Y) (c : Chain X 1)
    {c' : Chain Y 1} (hc : c.map p = c') : HEq ((hoCat.map p).map c.hom) c'.hom := by
  subst hc
  refine HEq.symm ((heq_of_eq (chain_hom_map p c)).trans ?_)
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

section Fold

variable {m m' k : ℕ} {v : Filled f m b k} {γ : Fin m → Fin (m' + 1)} {w : Filled f m' b k}
  (hv : v.fold γ = w)

include hv

theorem objMap_fold_bordism :
    objMap (gridsMap (SegalGamma.ofFun γ) (𝟙 _) (𝟙 _)) v.bordism = w.bordism :=
  congrArg (·.bordism) hv

/-- States after a change of colours. -/
theorem map_fold_cell :
    v.cell.map (Fill.fold f (SegalGamma.ofFun γ) (objMap_fold_bordism hv)) = w.cell := by
  subst hv
  rfl

end Fold

variable (h : IsAdapted f x) {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))) ⋙ F).prod'
    (hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))) ⋙ F) ⋙ tensor B ≅
      hoCat.map (strictGrids.map (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))) ⋙ F)

section Value

variable {v : Filled f 2 b 0} {i j : PairChart v.bordism} (u : i.Sheets) (u' : j.Sheets)
  {w₁ w₂ w : Filled f 1 b 0} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
  (h₃ : v.fold ![1, 1] = w) (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism)
  (e : SheetOver w.bordism)

/-- The product of the values of the colours of a state, along a sheet. -/
def columnValue : valueAt h F w₁ e₁ ⊗ valueAt h F w₂ e₂ ≅ valueAt h F w e :=
  i.columnAt h u (objMap_fold_bordism h₁) (objMap_fold_bordism h₂) (objMap_fold_bordism h₃) v.cell
    (map_fold_cell h₁) (map_fold_cell h₂) (map_fold_cell h₃) (columnProduct h.target τ b) e₁ e₂ e

variable {p p' : ℝ × ℝ} {k l k' l' : Fin 4 → ℝ}

/-- It does not depend on the sheet. -/
theorem columnValue_eq (hi : i.IsFramed p k l) (hj : j.IsFramed p' k' l') :
    columnValue h τ u h₁ h₂ h₃ e₁ e₂ e = columnValue h τ u' h₁ h₂ h₃ e₁ e₂ e :=
  PairChart.columnAt_eq_of_isFramed h _ _ _ _ _ _ _ e₁ e₂ e hi hj u u'

theorem columnValue_change (e₁' : SheetOver w₁.bordism) (e₂' : SheetOver w₂.bordism)
    (e' : SheetOver w.bordism) :
    (changeAt h F w₁ e₁ e₁' ⊗ᵢ changeAt h F w₂ e₂ e₂') ≪≫ columnValue h τ u h₁ h₂ h₃ e₁' e₂' e' =
      columnValue h τ u h₁ h₂ h₃ e₁ e₂ e ≪≫ changeAt h F w e e' :=
  SheetOver.tensorAt_change (T₁ := w₁.cell) (T₂ := w₂.cell) (T := w.cell) h _ _ _ _ _ _ _ _ _ _ _ _
    _

end Value

theorem columnValue_natural {v : Filled f 2 b 1} {i : PairChart v.bordism} (u : i.Sheets)
    {w₁ w₂ w : Filled f 1 b 1} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism)
    (e : SheetOver w.bordism) :
    ((e₁.value h F).map w₁.cell.hom ⊗ₘ (e₂.value h F).map w₂.cell.hom) ≫
        (columnValue (v := v.vertex 1) h τ u (vertex_fold_eq h₁ 1) (vertex_fold_eq h₂ 1)
          (vertex_fold_eq h₃ 1) e₁ e₂ e).hom =
      (columnValue (v := v.vertex 0) h τ u (vertex_fold_eq h₁ 0) (vertex_fold_eq h₂ 0)
        (vertex_fold_eq h₃ 0) e₁ e₂ e).hom ≫ (e.value h F).map w.cell.hom :=
  i.columnAt_natural (T := v.cell.vertex 0) (T' := v.cell.vertex 1) (φ := v.cell.hom)
    (ψ₁ := w₁.cell.hom) (ψ₂ := w₂.cell.hom) (ψ₃ := w.cell.hom) h u (objMap_fold_bordism h₁)
    (objMap_fold_bordism h₂) (objMap_fold_bordism h₃) (map_fold_cell (vertex_fold_eq h₁ 0))
    (map_fold_cell (vertex_fold_eq h₂ 0)) (map_fold_cell (vertex_fold_eq h₃ 0))
    (columnProduct h.target τ b) e₁ e₂ e (map_fold_cell (vertex_fold_eq h₁ 1))
    (map_fold_cell (vertex_fold_eq h₂ 1)) (map_fold_cell (vertex_fold_eq h₃ 1))
    (heq_chain_hom _ _ (map_fold_cell h₁)) (heq_chain_hom _ _ (map_fold_cell h₂))
    (heq_chain_hom _ _ (map_fold_cell h₃))

theorem columnValue_face {v : Filled f 2 (b + 1) 0} (n : Fin (b + 2)) {i : PairChart v.bordism}
    {j : PairChart (v.face n).bordism} (u : i.Sheets) (u' : j.Sheets) {p p' : ℝ × ℝ}
    {k l k' l' : Fin 4 → ℝ} (hi : i.IsFramed p k l) (hj : j.IsFramed p' k' l')
    {w₁ w₂ w : Filled f 1 (b + 1) 0} {w₁' w₂' w' : Filled f 1 b 0}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (h₁' : (v.face n).fold ![1, 0] = w₁') (h₂' : (v.face n).fold ![0, 1] = w₂')
    (h₃' : (v.face n).fold ![1, 1] = w') (g₁ : w₁.face n = w₁') (g₂ : w₂.face n = w₂')
    (g₃ : w.face n = w')
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    (e₁' : SheetOver w₁'.bordism) (e₂' : SheetOver w₂'.bordism) (e' : SheetOver w'.bordism) :
    (ofFace h F g₁ e₁' e₁ ⊗ᵢ ofFace h F g₂ e₂' e₂) ≪≫ columnValue h τ u h₁ h₂ h₃ e₁ e₂ e =
      columnValue h τ u' h₁' h₂' h₃' e₁' e₂' e' ≪≫ ofFace h F g₃ e' e := by
  have hv : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ n)) v.bordism = (v.face n).bordism :=
    rfl
  have hc : objMap (Fill.face f n hv) v.cell = (v.face n).cell := rfl
  have H := i.faceAt_comp_columnAt (T := v.cell) (T' := (v.face n).cell) (F := F) n hv h u
    (objMap_fold_bordism h₁) (objMap_fold_bordism h₂) (objMap_fold_bordism h₃)
    (objMap_fold_bordism h₁') (objMap_fold_bordism h₂') (objMap_fold_bordism h₃')
    (objMap_bordism g₁) (objMap_bordism g₂) (objMap_bordism g₃) hc (map_fold_cell h₁)
    (map_fold_cell h₂) (map_fold_cell h₃) (map_fold_cell h₁') (map_fold_cell h₂')
    (map_fold_cell h₃') (map_cell g₁) (map_cell g₂) (map_cell g₃) τ e₁ e₂ e e₁' e₂' e'
  refine H.trans (congrArg (· ≪≫ _) ?_)
  exact PairChart.columnAt_eq_of_isFramed h _ _ _ _ _ _ _ e₁' e₂' e' (hi.face n hv) hj _ _

variable {A : ∀ {b}, (Bord 2 b).Obj → Prop}
  (hA : ∀ {b} {s : (Bord 2 b).Obj}, A s → ∃ (i : PairChart s) (p : ℝ × ℝ) (k l : Fin 4 → ℝ),
    i.IsFramed p k l)

include hA in
theorem exists_isFramed_sheets {s : (Bord 2 b).Obj} (hs : A s) :
    ∃ (i : PairChart s) (_ : i.Sheets) (p : ℝ × ℝ) (k l : Fin 4 → ℝ), i.IsFramed p k l :=
  let ⟨i, p, k, l, hi⟩ := hA hs
  let ⟨u⟩ := hi.nonempty_sheets
  ⟨i, u, p, k, l, hi⟩

/-- **The products of states in two colours beside each other.** -/
def columnValues : PairValues h F A where
  iso {_ _} hv {_ _ _} h₁ h₂ h₃ e₁ e₂ e :=
    columnValue h τ (exists_isFramed_sheets hA hv).choose_spec.choose h₁ h₂ h₃ e₁ e₂ e
  change {_ _} _ {_ _ _} h₁ h₂ h₃ e₁ e₁' e₂ e₂' e e' :=
    columnValue_change h τ _ h₁ h₂ h₃ e₁ e₂ e e₁' e₂' e'
  natural {_ _} _ {_ _ _} h₁ h₂ h₃ e₁ e₂ e := columnValue_natural h τ _ h₁ h₂ h₃ e₁ e₂ e
  face {_ _} n hv hv' {_ _ _ _ _ _} h₁ h₂ h₃ h₁' h₂' h₃' g₁ g₂ g₃ e₁ e₂ e e₁' e₂' e' :=
    let ⟨_, _, _, hi⟩ := (exists_isFramed_sheets hA hv).choose_spec.choose_spec
    let ⟨_, _, _, hj⟩ := (exists_isFramed_sheets hA hv').choose_spec.choose_spec
    columnValue_face h τ n _ _ hi hj h₁ h₂ h₃ h₁' h₂' h₃' g₁ g₂ g₃ e₁ e₂ e e₁' e₂' e'

/-- They can be computed along any sheet. -/
theorem columnValues_iso {v : Filled f 2 b 0} (hv : A v.bordism) {w₁ w₂ w : Filled f 1 b 0}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    {i : PairChart v.bordism} (u : i.Sheets) {p : ℝ × ℝ} {k l : Fin 4 → ℝ}
    (hi : i.IsFramed p k l) : (columnValues h τ hA).iso hv h₁ h₂ h₃ e₁ e₂ e =
      columnValue h τ u h₁ h₂ h₃ e₁ e₂ e :=
  let ⟨_, _, _, hj⟩ := (exists_isFramed_sheets hA hv).choose_spec.choose_spec
  columnValue_eq h τ _ u h₁ h₂ h₃ e₁ e₂ e hj hi

end AdditionalLemmas.CircleCore

end

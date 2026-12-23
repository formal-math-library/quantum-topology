/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.ColumnValue
import Canon.Lemmas.CircleCore.States.PairSheets
import Canon.Lemmas.CircleCore.States.SheetProducts

/-!
# Products of states beside each other

Let a planar surface have two colours, one on the left and one on the right. Then the value of a
state on it is the product of the values of the states on the single colours, in any sheets.

## Main definitions and results

* `AdditionalLemmas.CircleCore.PairChart.columnAt`: the product.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A morphism is carried over, and from there on. -/
theorem exists_heq_map {W Y : NUpleSimplicialSpace.{0} 1} (k : W ⟶ Y) {w w' : W.Obj}
    (φ : hoCat.mk w ⟶ hoCat.mk w') :
    ∃ φ' : hoCat.mk (objMap k w) ⟶ hoCat.mk (objMap k w'), ∀ {Y' Z : NUpleSimplicialSpace.{0} 1}
      {g : Y ⟶ Z} {k' : W ⟶ Y'} {g' : Y' ⟶ Z}, k ≫ g = k' ≫ g' → ∀ {y y' : Y'.Obj},
      objMap k' w = y → objMap k' w' = y' → ∀ {ψ : hoCat.mk y ⟶ hoCat.mk y'},
      HEq ((hoCat.map k').map φ) ψ → HEq ((hoCat.map g).map φ') ((hoCat.map g').map ψ) := by
  refine ⟨(hoCat.map k).map φ, ?_⟩
  rintro Y' Z g k' g' H _ _ rfl rfl ψ hψ
  have e {f f' : W ⟶ Z} (h : f = f') : HEq ((hoCat.map f).map φ) ((hoCat.map f').map φ) :=
    h ▸ HEq.rfl
  obtain rfl := eq_of_heq hψ
  exact (heq_of_eq (map_comp_map_hom k g φ)).trans
    ((e H).trans (heq_of_eq (map_comp_map_hom k' g' φ).symm))

/-- Maps from a family to one of the sets of a cover preserve the isomorphisms. -/
theorem SimplexFamily.IsMap.heq_iso {W W' Y Y' : NUpleSimplicialSpace.{0} 1} {C I V : Type*}
    {F : SimplexFamily C W Y} {S : SimplexCover I V W' Y'} {i : I} {g : Y ⟶ Y'} {k : W ⟶ W'}
    {ψ : C → S.carrier i} (H : F.IsMap (S.family i) g k ψ) (c c' : C) {w : W.Obj} {w' : W'.Obj}
    (hw : objMap k w = w') :
    HEq ((hoCat.map g).map (F.isoAt (c := c) (c' := c') (w := w) rfl rfl).hom)
      (SimplexCover.iso (S := S) (c := ψ c) (d := ψ c') (w := w') rfl rfl).hom := by
  subst hw
  have key {l l' : Y'.Obj} (k₁ : objMap g (objMap (F.obj c) w) = l)
      (k₂ : objMap g (objMap (F.obj c') w) = l') (m₁ : objMap ((S.family i).obj (ψ c)) _ = l)
      (m₂ : objMap ((S.family i).obj (ψ c')) _ = l') :
      HEq ((hoCat.map g).map (F.isoAt (c := c) (c' := c') (w := w) rfl rfl).hom)
        (SimplexCover.iso (S := S) (w := objMap k w) m₁ m₂).hom := by
    subst k₁ k₂
    exact heq_of_eq (congrArg Iso.hom ((H.isoAt rfl rfl).trans (SimplexCover.iso_same _ _).symm))
  exact key (congrArg (fun t => objMap t w) (H.obj c)) (congrArg (fun t => objMap t w) (H.obj c'))
    rfl rfl

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ}

namespace PairChart

variable {s : (Discs.Bord 2 b).Obj} (i : PairChart s) (h : IsAdapted f x) (u v : i.Sheets)
  {s₁ s₂ s₃ : (Discs.Bord 1 b).Obj}
  (hs₁ : objMap (gridsMap (SegalGamma.ofFun ![1, 0]) (𝟙 _) (𝟙 _)) s = s₁)
  (hs₂ : objMap (gridsMap (SegalGamma.ofFun ![0, 1]) (𝟙 _) (𝟙 _)) s = s₂)
  (hs₃ : objMap (gridsMap (SegalGamma.ofFun ![1, 1]) (𝟙 _) (𝟙 _)) s = s₃)

/-- The label of a sheet over a surface in two colours with a state. -/
def label : Fill f s ⟶ (labelledPairs b).space x ⦋1⦌ :=
  (i.labels h.target.point h.sheets h.clusters (by norm_num)).obj u

variable {i u} in
/-- The label depends on the sheet alone. -/
theorem label_congr {j : PairChart s} {v : j.Sheets} (e : u.1 = v.1) :
    i.label h u = j.label h v := by
  have h' := labels_congr (i := i) (j := j) h.target.point h.sheets h.clusters (by norm_num)
    (u := fun _ : Fin 1 => u) (v := fun _ => v) fun _ => e
  exact NatTrans.ext (funext fun K => congrArg (fun t => _ ≫ t.app K) h')

/-- The sheet over the surface on the left. -/
abbrev leftOver : SheetOver s₁ := ⟨i.left hs₁, i.leftSheet u hs₁⟩

/-- The sheet over the surface on the right. -/
abbrev rightOver : SheetOver s₂ := ⟨i.right hs₂, i.rightSheet u hs₂⟩

/-- The sheet over the surfaces on both sides. -/
abbrev bothOver : SheetOver s₃ := ⟨i.both hs₃, i.bothSheet u hs₃⟩

theorem label_comp_left : i.label h u ≫ labelledPairs.left =
    Fill.fold f (SegalGamma.ofFun ![1, 0]) hs₁ ≫ (i.leftOver u hs₁).label h :=
  (i.isMap_left h.target.point h.sheets h.clusters (by norm_num) hs₁).obj u

theorem label_comp_right : i.label h u ≫ labelledPairs.right =
    Fill.fold f (SegalGamma.ofFun ![0, 1]) hs₂ ≫ (i.rightOver u hs₂).label h :=
  (i.isMap_right h.target.point h.sheets h.clusters (by norm_num) hs₂).obj u

theorem label_comp_both : i.label h u ≫ labelledPairs.both =
    Fill.fold f (SegalGamma.ofFun ![1, 1]) hs₃ ≫ (i.bothOver u hs₃).label h :=
  (i.isMap_both h.target.point h.sheets h.clusters (by norm_num) hs₃).obj u

variable (T : (Fill f s).Obj) {t₁ : (Fill f s₁).Obj} {t₂ : (Fill f s₂).Obj} {t₃ : (Fill f s₃).Obj}
  (ht₁ : objMap (Fill.fold f _ hs₁) T = t₁) (ht₂ : objMap (Fill.fold f _ hs₂) T = t₂)
  (ht₃ : objMap (Fill.fold f _ hs₃) T = t₃)

/-- The labels of two sheets are isomorphic. -/
def changeAt : hoCat.mk (objMap (i.label h u) T) ≅ hoCat.mk (objMap (i.label h v) T) :=
  (i.labels h.target.point h.sheets h.clusters (by norm_num)).isoAt rfl rfl

include ht₁ in
theorem objMap_left : objMap labelledPairs.left (objMap (i.label h u) T) =
    objMap ((i.leftOver u hs₁).label h) t₁ :=
  (congrArg (fun t => objMap t T) (i.label_comp_left h u hs₁)).trans
    (congrArg (objMap ((i.leftOver u hs₁).label h)) ht₁)

include ht₂ in
theorem objMap_right : objMap labelledPairs.right (objMap (i.label h u) T) =
    objMap ((i.rightOver u hs₂).label h) t₂ :=
  (congrArg (fun t => objMap t T) (i.label_comp_right h u hs₂)).trans
    (congrArg (objMap ((i.rightOver u hs₂).label h)) ht₂)

include ht₃ in
theorem objMap_both : objMap labelledPairs.both (objMap (i.label h u) T) =
    objMap ((i.bothOver u hs₃).label h) t₃ :=
  (congrArg (fun t => objMap t T) (i.label_comp_both h u hs₃)).trans
    (congrArg (objMap ((i.bothOver u hs₃).label h)) ht₃)

include ht₁ in
theorem map_changeAt_left :
    HEq ((hoCat.map (labelledPairs.left (n := 1))).map (i.changeAt h u v T).hom)
      ((i.leftOver u hs₁).changeAt h (i.leftOver v hs₁) t₁).hom :=
  (i.isMap_left h.target.point h.sheets h.clusters (by norm_num) hs₁).heq_iso (S := h.cover s₁)
    u v ht₁

include ht₂ in
theorem map_changeAt_right :
    HEq ((hoCat.map (labelledPairs.right (n := 1))).map (i.changeAt h u v T).hom)
      ((i.rightOver u hs₂).changeAt h (i.rightOver v hs₂) t₂).hom :=
  (i.isMap_right h.target.point h.sheets h.clusters (by norm_num) hs₂).heq_iso (S := h.cover s₂)
    u v ht₂

include ht₃ in
theorem map_changeAt_both :
    HEq ((hoCat.map (labelledPairs.both (n := 1))).map (i.changeAt h u v T).hom)
      ((i.bothOver u hs₃).changeAt h (i.bothOver v hs₃) t₃).hom :=
  (i.isMap_both h.target.point h.sheets h.clusters (by norm_num) hs₃).heq_iso (S := h.cover s₃)
    u v ht₃

variable {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B}
  (τ : (hoCat.map (labelledPairs.left (n := 1)) ⋙ sheetValue h.target F b).prod'
    (hoCat.map (labelledPairs.right (n := 1)) ⋙ sheetValue h.target F b) ⋙ tensor B ≅
      hoCat.map (labelledPairs.both (n := 1)) ⋙ sheetValue h.target F b)
  (e₁ : SheetOver s₁) (e₂ : SheetOver s₂) (e₃ : SheetOver s₃)

/-- **The product of the values of two states beside each other**, in any sheets. -/
def columnAt : (e₁.value h F).obj (hoCat.mk t₁) ⊗ (e₂.value h F).obj (hoCat.mk t₂) ≅
    (e₃.value h F).obj (hoCat.mk t₃) :=
  SheetOver.tensorAt h τ _ _ _ (i.objMap_left h u hs₁ T ht₁) (i.objMap_right h u hs₂ T ht₂)
    (i.objMap_both h u hs₃ T ht₃) e₁ e₂ e₃

/-- It does not depend on the sheet. -/
theorem columnAt_eq : i.columnAt h u hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ =
    i.columnAt h v hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ :=
  SheetOver.tensorAt_of_map h _ _ _ _ _ _ _ _ _ _ (i.map_changeAt_left h u v hs₁ T ht₁)
    (i.map_changeAt_right h u v hs₂ T ht₂) (i.map_changeAt_both h u v hs₃ T ht₃)

/-- It does not depend on the pits of the sheet. -/
theorem columnAt_congr {j : PairChart s} {u : i.Sheets} {v : j.Sheets} (e : u.1 = v.1) :
    i.columnAt h u hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ =
      j.columnAt h v hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃ :=
  SheetOver.tensorAt_congr h _ _ _ _ _ _ _ _ _ _
    (congrArg (fun t => objMap t T) (label_congr h e)) (leftSheet_congr i e hs₁)
    (rightSheet_congr i e hs₂) (bothSheet_congr i e hs₃)

/-- **The product is natural.** -/
theorem columnAt_natural {T' : (Fill f s).Obj} {t₁' : (Fill f s₁).Obj} {t₂' : (Fill f s₂).Obj}
    {t₃' : (Fill f s₃).Obj} (ht₁' : objMap (Fill.fold f _ hs₁) T' = t₁')
    (ht₂' : objMap (Fill.fold f _ hs₂) T' = t₂') (ht₃' : objMap (Fill.fold f _ hs₃) T' = t₃')
    {φ : hoCat.mk T ⟶ hoCat.mk T'} {ψ₁ : hoCat.mk t₁ ⟶ hoCat.mk t₁'}
    {ψ₂ : hoCat.mk t₂ ⟶ hoCat.mk t₂'} {ψ₃ : hoCat.mk t₃ ⟶ hoCat.mk t₃'}
    (k₁ : HEq ((hoCat.map (Fill.fold f _ hs₁)).map φ) ψ₁)
    (k₂ : HEq ((hoCat.map (Fill.fold f _ hs₂)).map φ) ψ₂)
    (k₃ : HEq ((hoCat.map (Fill.fold f _ hs₃)).map φ) ψ₃) :
    ((e₁.value h F).map ψ₁ ⊗ₘ (e₂.value h F).map ψ₂) ≫
        (i.columnAt h u hs₁ hs₂ hs₃ T' ht₁' ht₂' ht₃' τ e₁ e₂ e₃).hom =
      (i.columnAt h u hs₁ hs₂ hs₃ T ht₁ ht₂ ht₃ τ e₁ e₂ e₃).hom ≫ (e₃.value h F).map ψ₃ := by
  obtain ⟨φ', H⟩ := exists_heq_map (i.label h u) φ
  exact SheetOver.tensorAt_natural h _ _ _ _ _ _ _ _ _ _ _ _ _
    (H (i.label_comp_left h u hs₁) ht₁ ht₁' k₁) (H (i.label_comp_right h u hs₂) ht₂ ht₂' k₂)
    (H (i.label_comp_both h u hs₃) ht₃ ht₃' k₃)

end PairChart

end AdditionalLemmas.CircleCore

end

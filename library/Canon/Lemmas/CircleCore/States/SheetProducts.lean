/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.Pairings
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# Products of states in any sheets

If the labels of three sheets are the faces of one label, then the value in one of them may be the
product of those in the others. So the values of these states in any sheets have a product.

## Main definitions and results

* `AdditionalLemmas.CircleCore.SheetOver.tensorAt`: the product of two states in any sheets.
* `AdditionalLemmas.CircleCore.SheetOver.tensorAt_change`: it does not depend on the sheets.
* `AdditionalLemmas.CircleCore.SheetOver.tensorAt_natural`: it is natural in the states.
* `AdditionalLemmas.CircleCore.SheetOver.faceAt_comp_tensorAt`: a level may be forgotten before or after.
-/

open CategoryTheory MonoidalCategory Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {B : Type*} [Category* B] [MonoidalCategory B]

/-- The products at objects that are joined by a morphism. -/
theorem map_tensor_comp_productAt {Y Y₂ : NUpleSimplicialSpace.{0} 1} {V : hoCat Y ⥤ B}
    {f₀ f₁ f₂ : Y₂ ⟶ Y}
    (τ : (hoCat.map f₀ ⋙ V).prod' (hoCat.map f₂ ⋙ V) ⋙ tensor B ≅ hoCat.map f₁ ⋙ V) {L L' : Y₂.Obj}
    {φ : hoCat.mk L ⟶ hoCat.mk L'} {l₁ l₁' l₂ l₂' l l' : Y.Obj} (k₁ : objMap f₀ L = l₁)
    (k₁' : objMap f₀ L' = l₁') (k₂ : objMap f₂ L = l₂) (k₂' : objMap f₂ L' = l₂')
    (k : objMap f₁ L = l) (k' : objMap f₁ L' = l') {φ₁ : hoCat.mk l₁ ⟶ hoCat.mk l₁'}
    {φ₂ : hoCat.mk l₂ ⟶ hoCat.mk l₂'} {φ₃ : hoCat.mk l ⟶ hoCat.mk l'}
    (h₁ : HEq ((hoCat.map f₀).map φ) φ₁) (h₂ : HEq ((hoCat.map f₂).map φ) φ₂)
    (h₃ : HEq ((hoCat.map f₁).map φ) φ₃) :
    (V.map φ₁ ⊗ₘ V.map φ₂) ≫ (productAt τ L' k₁' k₂' k').hom =
      (productAt τ L k₁ k₂ k).hom ≫ V.map φ₃ := by
  subst k₁ k₁' k₂ k₂' k k'
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rw [productAt_rfl, productAt_rfl]
  exact τ.hom.naturality φ

namespace SheetOver

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {b : ℕ} (h : IsAdapted f x)
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B} {Y₂ : NUpleSimplicialSpace.{0} 1}
  {f₀ f₁ f₂ : Y₂ ⟶ (labelledWells b).space x ⦋1⦌}
  (τ : (hoCat.map f₀ ⋙ sheetValue h.target F b).prod' (hoCat.map f₂ ⋙ sheetValue h.target F b) ⋙
    tensor B ≅ hoCat.map f₁ ⋙ sheetValue h.target F b)
  {s₁ s₂ s : (Discs.Bord 1 b).Obj} {T₁ : (Fill f s₁).Obj} {T₂ : (Fill f s₂).Obj}
  {T : (Fill f s).Obj} (c₁ : SheetOver s₁) (c₂ : SheetOver s₂) (c : SheetOver s) {L : Y₂.Obj}
  (h₁ : objMap f₀ L = objMap (c₁.label h) T₁) (h₂ : objMap f₂ L = objMap (c₂.label h) T₂)
  (h₃ : objMap f₁ L = objMap (c.label h) T) (e₁ : SheetOver s₁) (e₂ : SheetOver s₂)
  (e : SheetOver s)

/-- **The product of states**, from a label whose faces are those of three sheets. -/
def tensorAt : (e₁.value h F).obj (hoCat.mk T₁) ⊗ (e₂.value h F).obj (hoCat.mk T₂) ≅
    (e.value h F).obj (hoCat.mk T) :=
  ((e₁.change h F c₁).app (hoCat.mk T₁) ⊗ᵢ (e₂.change h F c₂).app (hoCat.mk T₂)) ≪≫
    productAt τ L h₁ h₂ h₃ ≪≫ ((e.change h F c).app (hoCat.mk T)).symm

/-- It does not depend on the sheets. -/
theorem tensorAt_change (e₁' : SheetOver s₁) (e₂' : SheetOver s₂) (e' : SheetOver s) :
    ((e₁.change h F e₁').app (hoCat.mk T₁) ⊗ᵢ (e₂.change h F e₂').app (hoCat.mk T₂)) ≪≫
        tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁' e₂' e' =
      tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁ e₂ e ≪≫ (e.change h F e').app (hoCat.mk T) := by
  have H {s : (Discs.Bord 1 b).Obj} (e e' e'' : SheetOver s) (t : (Fill f s).Obj) :
      ((e.change h F e').app (hoCat.mk t)).hom ≫ ((e'.change h F e'').app (hoCat.mk t)).hom =
        ((e.change h F e'').app (hoCat.mk t)).hom ≫ 𝟙 _ :=
    (congrArg (fun φ => φ.hom.app (hoCat.mk t)) (e.change_trans h F e' e'')).trans
      (Category.comp_id _).symm
  refine Iso.ext (tensor_comp_eq (H e₁ e₁' c₁ T₁) (H e₂ e₂' c₂ T₂) (H e e' c T) ?_)
  exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

section Map

variable {L' : Y₂.Obj} {φ : hoCat.mk L ⟶ hoCat.mk L'}

/-- Labels that are joined by changes of the sheets give the same product. -/
theorem tensorAt_of_map {c₁ c₁' : SheetOver s₁} {c₂ c₂' : SheetOver s₂} {c c' : SheetOver s}
    (h₁ : objMap f₀ L = objMap (c₁.label h) T₁) (h₂ : objMap f₂ L = objMap (c₂.label h) T₂)
    (h₃ : objMap f₁ L = objMap (c.label h) T) (h₁' : objMap f₀ L' = objMap (c₁'.label h) T₁)
    (h₂' : objMap f₂ L' = objMap (c₂'.label h) T₂) (h₃' : objMap f₁ L' = objMap (c'.label h) T)
    (g₁ : HEq ((hoCat.map f₀).map φ) (c₁.changeAt h c₁' T₁).hom)
    (g₂ : HEq ((hoCat.map f₂).map φ) (c₂.changeAt h c₂' T₂).hom)
    (g₃ : HEq ((hoCat.map f₁).map φ) (c.changeAt h c' T).hom) :
    tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁ e₂ e = tensorAt h τ c₁' c₂' c' h₁' h₂' h₃' e₁ e₂ e := by
  have H {s : (Discs.Bord 1 b).Obj} (e e' e'' : SheetOver s) (t : (Fill f s).Obj) :
      𝟙 _ ≫ ((e.change h F e'').app (hoCat.mk t)).hom = ((e.change h F e').app (hoCat.mk t)).hom ≫
        (sheetValue h.target F b).map (e'.changeAt h e'' t).hom :=
    (Category.id_comp _).trans
      (congrArg (fun φ => φ.hom.app (hoCat.mk t)) (e.change_trans h F e' e'')).symm
  have key := tensor_comp_eq (H e₁ c₁ c₁' T₁) (H e₂ c₂ c₂' T₂) (H e c c' T)
    (map_tensor_comp_productAt τ h₁ h₁' h₂ h₂' h₃ h₃' g₁ g₂ g₃)
  exact Iso.ext ((Category.comp_id _).symm.trans (key.symm.trans
    ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _))))

/-- Only the sheets matter, and not their pits. -/
theorem tensorAt_congr {c₁ c₁' : SheetOver s₁} {c₂ c₂' : SheetOver s₂} {c c' : SheetOver s}
    (h₁ : objMap f₀ L = objMap (c₁.label h) T₁) (h₂ : objMap f₂ L = objMap (c₂.label h) T₂)
    (h₃ : objMap f₁ L = objMap (c.label h) T) (h₁' : objMap f₀ L' = objMap (c₁'.label h) T₁)
    (h₂' : objMap f₂ L' = objMap (c₂'.label h) T₂) (h₃' : objMap f₁ L' = objMap (c'.label h) T)
    (hL : L = L') (k₁ : c₁.2.1 = c₁'.2.1) (k₂ : c₂.2.1 = c₂'.2.1) (k : c.2.1 = c'.2.1) :
    tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁ e₂ e = tensorAt h τ c₁' c₂' c' h₁' h₂' h₃' e₁ e₂ e := by
  subst hL
  have key {s : (Discs.Bord 1 b).Obj} {c c' : SheetOver s} (k : c.2.1 = c'.2.1) {T : (Fill f s).Obj}
      {g : Y₂ ⟶ (labelledWells b).space x ⦋1⦌} (h₁ : objMap g L = objMap (c.label h) T)
      (h₁' : objMap g L = objMap (c'.label h) T) :
      HEq ((hoCat.map g).map (𝟙 (hoCat.mk L))) (c.changeAt h c' T).hom := by
    have H {l l' : ((labelledWells b).space x ⦋1⦌).Obj} (e : l = l') (g : objMap (c.label h) T = l)
        (g' : objMap (c'.label h) T = l') :
        HEq (𝟙 (hoCat.mk l)) (SimplexCover.iso (S := h.cover s) g g').hom := by
      subst e
      exact heq_of_eq (congrArg Iso.hom (SimplexCover.iso_of_eq (S := h.cover s) k g g')).symm
    refine (heq_of_eq ((hoCat.map g).map_id _)).trans (HEq.trans ?_ (H (h₁.symm.trans h₁') rfl rfl))
    exact h₁ ▸ HEq.rfl
  exact tensorAt_of_map h τ e₁ e₂ e h₁ h₂ h₃ h₁' h₂' h₃' (key k₁ h₁ h₁') (key k₂ h₂ h₂')
    (key k h₃ h₃')

variable {T₁' : (Fill f s₁).Obj} {T₂' : (Fill f s₂).Obj} {T' : (Fill f s).Obj}
  {ψ₁ : hoCat.mk T₁ ⟶ hoCat.mk T₁'} {ψ₂ : hoCat.mk T₂ ⟶ hoCat.mk T₂'} {ψ : hoCat.mk T ⟶ hoCat.mk T'}

/-- **The product is natural in the states.** -/
theorem tensorAt_natural (h₁' : objMap f₀ L' = objMap (c₁.label h) T₁')
    (h₂' : objMap f₂ L' = objMap (c₂.label h) T₂') (h₃' : objMap f₁ L' = objMap (c.label h) T')
    (g₁ : HEq ((hoCat.map f₀).map φ) ((hoCat.map (c₁.label h)).map ψ₁))
    (g₂ : HEq ((hoCat.map f₂).map φ) ((hoCat.map (c₂.label h)).map ψ₂))
    (g₃ : HEq ((hoCat.map f₁).map φ) ((hoCat.map (c.label h)).map ψ)) :
    ((e₁.value h F).map ψ₁ ⊗ₘ (e₂.value h F).map ψ₂) ≫
        (tensorAt h τ c₁ c₂ c h₁' h₂' h₃' e₁ e₂ e).hom =
      (tensorAt h τ c₁ c₂ c h₁ h₂ h₃ e₁ e₂ e).hom ≫ (e.value h F).map ψ :=
  tensor_comp_eq ((e₁.change h F c₁).hom.naturality ψ₁) ((e₂.change h F c₂).hom.naturality ψ₂)
    ((e.change h F c).hom.naturality ψ)
    (map_tensor_comp_productAt τ h₁ h₁' h₂ h₂' h₃ h₃' g₁ g₂ g₃)

end Map

section Face

variable {s₁' s₂' s' : (Discs.Bord 1 (b + 1)).Obj} {i : Fin (b + 2)}
  (hs₁ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s₁' = s₁)
  (hs₂ : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s₂' = s₂)
  (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s' = s)
  {T₁' : (Fill f s₁').Obj} {T₂' : (Fill f s₂').Obj} {T' : (Fill f s').Obj}
  (ht₁ : objMap (Fill.face f i hs₁) T₁' = T₁) (ht₂ : objMap (Fill.face f i hs₂) T₂' = T₂)
  (ht : objMap (Fill.face f i hs) T' = T) (e₁' : SheetOver s₁') (e₂' : SheetOver s₂')
  (e' : SheetOver s') {Y₂' : NUpleSimplicialSpace.{0} 1}
  {f₀' f₁' f₂' : Y₂' ⟶ (labelledWells (b + 1)).space x ⦋1⦌}
  (τ' : (hoCat.map f₀' ⋙ sheetValue h.target F (b + 1)).prod'
    (hoCat.map f₂' ⋙ sheetValue h.target F (b + 1)) ⋙ tensor B ≅
      hoCat.map f₁' ⋙ sheetValue h.target F (b + 1))
  {c₁ : SheetOver s₁'} {c₂ : SheetOver s₂'} {c : SheetOver s'} {L' : Y₂'.Obj}
  (h₁' : objMap f₀' L' = objMap (c₁.label h) T₁') (h₂' : objMap f₂' L' = objMap (c₂.label h) T₂')
  (h₃' : objMap f₁' L' = objMap (c.label h) T')
  (h₁ : objMap f₀ L = objMap ((c₁.face hs₁).label h) T₁)
  (h₂ : objMap f₂ L = objMap ((c₂.face hs₂).label h) T₂)
  (h₃ : objMap f₁ L = objMap ((c.face hs).label h) T)

/-- **A level of the surfaces may be forgotten before or after states are multiplied.** -/
theorem faceAt_comp_tensorAt (k : (faceIso h.target F i _ (c₁.objMap_label h hs₁ ht₁) ⊗ᵢ
      faceIso h.target F i _ (c₂.objMap_label h hs₂ ht₂)) ≪≫ productAt τ' L' h₁' h₂' h₃' =
        productAt τ L h₁ h₂ h₃ ≪≫ faceIso h.target F i _ (c.objMap_label h hs ht)) :
    (e₁'.faceAt h F hs₁ e₁ T₁' ht₁ ⊗ᵢ e₂'.faceAt h F hs₂ e₂ T₂' ht₂) ≪≫
        tensorAt h τ' c₁ c₂ c h₁' h₂' h₃' e₁' e₂' e' =
      tensorAt h τ (c₁.face hs₁) (c₂.face hs₂) (c.face hs) h₁ h₂ h₃ e₁ e₂ e ≪≫
        e'.faceAt h F hs e T' ht := by
  have key {s' : (Discs.Bord 1 (b + 1)).Obj} {s : (Discs.Bord 1 b).Obj}
      (hs : objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) s' = s) {T' : (Fill f s').Obj}
      {T : (Fill f s).Obj} (ht : objMap (Fill.face f i hs) T' = T) (c e' : SheetOver s')
      (e : SheetOver s) :
      (e'.faceAt h F hs e T' ht).hom ≫ ((e'.change h F c).app (hoCat.mk T')).hom =
        ((e.change h F (c.face hs)).app (hoCat.mk T)).hom ≫
          (faceIso h.target F i _ (c.objMap_label h hs ht)).hom :=
    congrArg Iso.hom ((e'.faceAt_comp_change h F hs c e ht).trans
      ((c.change_comp_faceAt h F hs (c.face hs) e ht).symm.trans
        (congrArg (_ ≪≫ ·) (c.faceAt_self h F hs ht))))
  exact Iso.ext (tensor_comp_eq (key hs₁ ht₁ c₁ e₁' e₁) (key hs₂ ht₂ c₂ e₂' e₂) (key hs ht c e' e)
    (congrArg Iso.hom k))

end Face

end SheetOver

end AdditionalLemmas.CircleCore

end

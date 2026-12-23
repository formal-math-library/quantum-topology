/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.States.Ascents
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Products of states along planar surfaces

Let the states in two colours on some circles have products. Then states on other circles that come
from the two colours along planar surfaces have products too. These are natural, and they do not
change if a lower part of the surfaces is counted with the states.

## Main definitions

* `AdditionalLemmas.CircleCore.PairValues`: products of states in two colours.
* `AdditionalLemmas.CircleCore.PairValues.product`: products along surfaces, with
  `AdditionalLemmas.CircleCore.PairValues.product_natural`,
  `AdditionalLemmas.CircleCore.PairValues.product_raise` and
  `AdditionalLemmas.CircleCore.PairValues.product_assoc`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs (Bord Filled)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {X₁ X₂ X Y₁ Y₂ Y Z₁ Z₂ Z : C}

/-- A product does not change if all three objects are replaced. -/
theorem tensorIso_trans_symm (a₁ : X₁ ≅ Y₁) (a₂ : X₂ ≅ Y₂) (a : X ≅ Y) {c₁ : Y₁ ≅ Z₁}
    {c₂ : Y₂ ≅ Z₂} {c : Y ≅ Z} {m : Y₁ ⊗ Y₂ ≅ Y} {m' : Z₁ ⊗ Z₂ ≅ Z}
    (h : (c₁ ⊗ᵢ c₂) ≪≫ m' = m ≪≫ c) :
    ((a₁ ≪≫ c₁) ⊗ᵢ (a₂ ≪≫ c₂)) ≪≫ m' ≪≫ (a ≪≫ c).symm = (a₁ ⊗ᵢ a₂) ≪≫ m ≪≫ a.symm := by
  have h' : (c₁.hom ⊗ₘ c₂.hom) ≫ m'.hom = m.hom ≫ c.hom := congrArg Iso.hom h
  ext
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Iso.trans_inv]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% h']
  simp

theorem tensorIso_trans_symm_trans {t₁ : X₁ ≅ Z₁} {t₂ : X₂ ≅ Z₂} {t : X ≅ Z} {l₁ : Y₁ ≅ Z₁}
    {l₂ : Y₂ ≅ Z₂} {l : Y ≅ Z} {m₀ : X₁ ⊗ X₂ ≅ X} {m₁ : Y₁ ⊗ Y₂ ≅ Y} {m : Z₁ ⊗ Z₂ ≅ Z}
    (h₀ : (t₁ ⊗ᵢ t₂) ≪≫ m = m₀ ≪≫ t) (h₁ : (l₁ ⊗ᵢ l₂) ≪≫ m = m₁ ≪≫ l) :
    ((t₁ ≪≫ l₁.symm) ⊗ᵢ (t₂ ≪≫ l₂.symm)) ≪≫ m₁ = m₀ ≪≫ t ≪≫ l.symm := by
  have h₀' : (t₁.hom ⊗ₘ t₂.hom) ≫ m.hom = m₀.hom ≫ t.hom := congrArg Iso.hom h₀
  have h₁' : (l₁.hom ⊗ₘ l₂.hom) ≫ m.hom = m₁.hom ≫ l.hom := congrArg Iso.hom h₁
  have h₂ : (l₁.inv ⊗ₘ l₂.inv) ≫ m₁.hom = m.hom ≫ l.inv := by
    rw [← Iso.comp_inv_eq] at h₁'
    rw [← h₁', ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom]
    simp
  ext
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
  rw [← tensorHom_comp_tensorHom_assoc, h₂, reassoc_of% h₀']

/-- Products of natural isomorphisms are natural. -/
theorem tensorHom_comp_symm {X₁' X₂' X' Y₁' Y₂' Y' : C} {a₁ : X₁ ≅ Y₁} {a₂ : X₂ ≅ Y₂} {a : X ≅ Y}
    {a₁' : X₁' ≅ Y₁'} {a₂' : X₂' ≅ Y₂'} {a' : X' ≅ Y'} {m : Y₁ ⊗ Y₂ ≅ Y} {m' : Y₁' ⊗ Y₂' ≅ Y'}
    {f₁ : X₁ ⟶ X₁'} {f₂ : X₂ ⟶ X₂'} {f : X ⟶ X'} {g₁ : Y₁ ⟶ Y₁'} {g₂ : Y₂ ⟶ Y₂'} {g : Y ⟶ Y'}
    (h₁ : f₁ ≫ a₁'.hom = a₁.hom ≫ g₁) (h₂ : f₂ ≫ a₂'.hom = a₂.hom ≫ g₂)
    (h : f ≫ a'.hom = a.hom ≫ g) (hm : (g₁ ⊗ₘ g₂) ≫ m'.hom = m.hom ≫ g) :
    (f₁ ⊗ₘ f₂) ≫ ((a₁' ⊗ᵢ a₂') ≪≫ m' ≪≫ a'.symm).hom =
      ((a₁ ⊗ᵢ a₂) ≪≫ m ≪≫ a.symm).hom ≫ f := by
  have h' : g ≫ a'.inv = a.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc, reassoc_of% hm, h']

/-- An associative product stays so if all objects are replaced. -/
theorem assoc_of_iso {X₃ Y₃ X₁₂ Y₁₂ X₂₃ Y₂₃ : C} (a₁ : X₁ ≅ Y₁) (a₂ : X₂ ≅ Y₂) (a₃ : X₃ ≅ Y₃)
    (a₁₂ : X₁₂ ≅ Y₁₂) (a₂₃ : X₂₃ ≅ Y₂₃) (a : X ≅ Y) {m₁₂ : Y₁ ⊗ Y₂ ≅ Y₁₂} {m : Y₁₂ ⊗ Y₃ ≅ Y}
    {m₂₃ : Y₂ ⊗ Y₃ ≅ Y₂₃} {m' : Y₁ ⊗ Y₂₃ ≅ Y}
    (h : m₁₂.hom ▷ _ ≫ m.hom = (α_ _ _ _).hom ≫ _ ◁ m₂₃.hom ≫ m'.hom) :
    ((a₁ ⊗ᵢ a₂) ≪≫ m₁₂ ≪≫ a₁₂.symm).hom ▷ _ ≫ ((a₁₂ ⊗ᵢ a₃) ≪≫ m ≪≫ a.symm).hom =
      (α_ _ _ _).hom ≫ _ ◁ ((a₂ ⊗ᵢ a₃) ≪≫ m₂₃ ≪≫ a₂₃.symm).hom ≫
        ((a₁ ⊗ᵢ a₂₃) ≪≫ m' ≪≫ a.symm).hom := by
  have h₁ : ((a₁.hom ⊗ₘ a₂.hom) ≫ m₁₂.hom ≫ a₁₂.inv) ▷ X₃ ≫ (a₁₂.hom ⊗ₘ a₃.hom) =
      ((a₁.hom ⊗ₘ a₂.hom) ⊗ₘ a₃.hom) ≫ m₁₂.hom ▷ Y₃ := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have h₂ : X₁ ◁ ((a₂.hom ⊗ₘ a₃.hom) ≫ m₂₃.hom ≫ a₂₃.inv) ≫ (a₁.hom ⊗ₘ a₂₃.hom) =
      (a₁.hom ⊗ₘ (a₂.hom ⊗ₘ a₃.hom)) ≫ Y₁ ◁ m₂₃.hom := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h, associator_naturality_assoc]

end Monoidal

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x) {B : Type*} [Category* B] [MonoidalCategory B]
  (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B)

/-- **Products of states in two colours**, for surfaces in two colours that satisfy `A`. -/
structure PairValues (A : ∀ {b}, (Bord 2 b).Obj → Prop) where
  /-- The product. -/
  iso {b : ℕ} {v : Filled f 2 b 0} (hv : A v.bordism) {w₁ w₂ w : Filled f 1 b 0}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism) :
    valueAt h F w₁ e₁ ⊗ valueAt h F w₂ e₂ ≅ valueAt h F w e
  /-- It does not depend on the sheets. -/
  change {b : ℕ} {v : Filled f 2 b 0} (hv : A v.bordism) {w₁ w₂ w : Filled f 1 b 0}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (e₁ e₁' : SheetOver w₁.bordism) (e₂ e₂' : SheetOver w₂.bordism) (e e' : SheetOver w.bordism) :
    (changeAt h F w₁ e₁ e₁' ⊗ᵢ changeAt h F w₂ e₂ e₂') ≪≫ iso hv h₁ h₂ h₃ e₁' e₂' e' =
      iso hv h₁ h₂ h₃ e₁ e₂ e ≪≫ changeAt h F w e e'
  /-- It is natural in the states. -/
  natural {b : ℕ} {v : Filled f 2 b 1} (hv : A v.bordism) {w₁ w₂ w : Filled f 1 b 1}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism) :
    ((e₁.value h F).map w₁.cell.hom ⊗ₘ (e₂.value h F).map w₂.cell.hom) ≫
        (iso (v := v.vertex 1) hv (vertex_fold_eq h₁ 1) (vertex_fold_eq h₂ 1)
          (vertex_fold_eq h₃ 1) e₁ e₂ e).hom =
      (iso (v := v.vertex 0) hv (vertex_fold_eq h₁ 0) (vertex_fold_eq h₂ 0)
        (vertex_fold_eq h₃ 0) e₁ e₂ e).hom ≫ (e.value h F).map w.cell.hom
  /-- It does not change if a level is forgotten. -/
  face {b : ℕ} {v : Filled f 2 (b + 1) 0} (i : Fin (b + 2)) (hv : A v.bordism)
    (hv' : A (v.face i).bordism) {w₁ w₂ w : Filled f 1 (b + 1) 0} {w₁' w₂' w' : Filled f 1 b 0}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (h₁' : (v.face i).fold ![1, 0] = w₁') (h₂' : (v.face i).fold ![0, 1] = w₂')
    (h₃' : (v.face i).fold ![1, 1] = w') (g₁ : w₁.face i = w₁') (g₂ : w₂.face i = w₂')
    (g₃ : w.face i = w')
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    (e₁' : SheetOver w₁'.bordism) (e₂' : SheetOver w₂'.bordism) (e' : SheetOver w'.bordism) :
    (ofFace h F g₁ e₁' e₁ ⊗ᵢ ofFace h F g₂ e₂' e₂) ≪≫ iso hv h₁ h₂ h₃ e₁ e₂ e =
      iso hv' h₁' h₂' h₃' e₁' e₂' e' ≪≫ ofFace h F g₃ e' e

namespace PairValues

variable {h F} {A : ∀ {b}, (Bord 2 b).Obj → Prop} (P : PairValues h F A)

section Product

variable {v : Filled f 2 0 0} (hv : A v.bordism) {r₁ r₂ r w₁ w₂ w : Filled f 1 0 0}
  (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
  (p₁ : Ascent r₁ w₁) (p₂ : Ascent r₂ w₂) (p : Ascent r w) (d₁ : SheetOver r₁.bordism)
  (d₂ : SheetOver r₂.bordism) (d : SheetOver r.bordism)

/-- **The product of states that come from two colours along surfaces.** -/
def product : valueAt h F r₁ d₁ ⊗ valueAt h F r₂ d₂ ≅ valueAt h F r d :=
  (p₁.value h F d₁ p₁.lowSheet ⊗ᵢ p₂.value h F d₂ p₂.lowSheet) ≪≫
    P.iso hv h₁ h₂ h₃ p₁.lowSheet p₂.lowSheet p.lowSheet ≪≫ (p.value h F d p.lowSheet).symm

theorem product_eq (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism)
    (e : SheetOver w.bordism) : P.product hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d =
      (p₁.value h F d₁ e₁ ⊗ᵢ p₂.value h F d₂ e₂) ≪≫ P.iso hv h₁ h₂ h₃ e₁ e₂ e ≪≫
        (p.value h F d e).symm := by
  rw [← p₁.value_comp_change h F d₁ p₁.lowSheet e₁, ← p₂.value_comp_change h F d₂ p₂.lowSheet e₂,
    ← p.value_comp_change h F d p.lowSheet e]
  exact (tensorIso_trans_symm _ _ _ (P.change hv h₁ h₂ h₃ _ _ _ _ _ _)).symm

/-- The surfaces may be replaced by others with the same values. -/
theorem product_congr {p₁' : Ascent r₁ w₁} {p₂' : Ascent r₂ w₂} {p' : Ascent r w}
    (g₁ : ∀ e, p₁.value h F d₁ e = p₁'.value h F d₁ e)
    (g₂ : ∀ e, p₂.value h F d₂ e = p₂'.value h F d₂ e)
    (g₃ : ∀ e, p.value h F d e = p'.value h F d e) : P.product hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d =
      P.product hv h₁ h₂ h₃ p₁' p₂' p' d₁ d₂ d := by
  rw [P.product_eq hv h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d p₁'.lowSheet p₂'.lowSheet p'.lowSheet, g₁, g₂, g₃]
  rfl

end Product

/-- **The product is natural.** -/
theorem product_natural {v : Filled f 2 0 1} (hv : A v.bordism) {r₁ r₂ r w₁ w₂ w : Filled f 1 0 1}
    (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂) (h₃ : v.fold ![1, 1] = w)
    (p₁ : Ascent r₁ w₁) (p₂ : Ascent r₂ w₂) (p : Ascent r w) (d₁ : SheetOver r₁.bordism)
    (d₂ : SheetOver r₂.bordism) (d : SheetOver r.bordism) :
    ((d₁.value h F).map r₁.cell.hom ⊗ₘ (d₂.value h F).map r₂.cell.hom) ≫
        (P.product (v := v.vertex 1) hv (vertex_fold_eq h₁ 1) (vertex_fold_eq h₂ 1)
          (vertex_fold_eq h₃ 1) (p₁.vertex 1) (p₂.vertex 1) (p.vertex 1) d₁ d₂ d).hom =
      (P.product (v := v.vertex 0) hv (vertex_fold_eq h₁ 0) (vertex_fold_eq h₂ 0)
        (vertex_fold_eq h₃ 0) (p₁.vertex 0) (p₂.vertex 0) (p.vertex 0) d₁ d₂ d).hom ≫
          (d.value h F).map r.cell.hom :=
  tensorHom_comp_symm (p₁.value_natural h F d₁ p₁.lowSheet) (p₂.value_natural h F d₂ p₂.lowSheet)
    (p.value_natural h F d p.lowSheet) (P.natural hv h₁ h₂ h₃ p₁.lowSheet p₂.lowSheet p.lowSheet)

section Raise

variable {U : Filled f 2 1 0} (hU : A U.bordism) (hU₀ : A (U.face 0).bordism)
  (hU₁ : A (U.face 1).bordism) {r₁ r₂ r w₁ w₂ w w₁' w₂' w' : Filled f 1 0 0}
  (h₁ : (U.face 1).fold ![1, 0] = w₁) (h₂ : (U.face 1).fold ![0, 1] = w₂)
  (h₃ : (U.face 1).fold ![1, 1] = w) (h₁' : (U.face 0).fold ![1, 0] = w₁')
  (h₂' : (U.face 0).fold ![0, 1] = w₂') (h₃' : (U.face 0).fold ![1, 1] = w')

include hU in
theorem iso_comp {q₁ : Ascent w₁' w₁} {q₂ : Ascent w₂' w₂} {q : Ascent w' w}
    (g₁ : q₁.chain = U.fold ![1, 0]) (g₂ : q₂.chain = U.fold ![0, 1])
    (g₃ : q.chain = U.fold ![1, 1])
    (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e : SheetOver w.bordism)
    (e₁' : SheetOver w₁'.bordism) (e₂' : SheetOver w₂'.bordism) (e' : SheetOver w'.bordism) :
    (q₁.value h F e₁' e₁ ⊗ᵢ q₂.value h F e₂' e₂) ≪≫ P.iso hU₁ h₁ h₂ h₃ e₁ e₂ e =
      P.iso hU₀ h₁' h₂' h₃' e₁' e₂' e' ≪≫ q.value h F e' e :=
  tensorIso_trans_symm_trans
    (P.face 0 hU hU₀ g₁.symm g₂.symm g₃.symm h₁' h₂' h₃' q₁.top q₂.top q.top _ _ _ _ _ _)
    (P.face 1 hU hU₁ g₁.symm g₂.symm g₃.symm h₁ h₂ h₃ q₁.low q₂.low q.low _ _ _ _ _ _)

include hU in
/-- **A lower part of the surfaces may be counted with the states.** -/
theorem product_raise {p₁ : Ascent r₁ w₁} {p₂ : Ascent r₂ w₂} {p : Ascent r w}
    {p₁' : Ascent r₁ w₁'} {p₂' : Ascent r₂ w₂'} {p' : Ascent r w'}
    (g₁ : Ascent.IsRaised (U.fold ![1, 0]) p₁ p₁') (g₂ : Ascent.IsRaised (U.fold ![0, 1]) p₂ p₂')
    (g₃ : Ascent.IsRaised (U.fold ![1, 1]) p p') (d₁ : SheetOver r₁.bordism)
    (d₂ : SheetOver r₂.bordism) (d : SheetOver r.bordism) :
    P.product hU₁ h₁ h₂ h₃ p₁ p₂ p d₁ d₂ d = P.product hU₀ h₁' h₂' h₃' p₁' p₂' p' d₁ d₂ d := by
  obtain ⟨q₁, hq₁, H₁⟩ := g₁.exists_ascent h F ((face_fold_eq U _ 0).trans h₁')
    ((face_fold_eq U _ 1).trans h₁)
  obtain ⟨q₂, hq₂, H₂⟩ := g₂.exists_ascent h F ((face_fold_eq U _ 0).trans h₂')
    ((face_fold_eq U _ 1).trans h₂)
  obtain ⟨q, hq, H⟩ := g₃.exists_ascent h F ((face_fold_eq U _ 0).trans h₃')
    ((face_fold_eq U _ 1).trans h₃)
  unfold product
  rw [← H₁ d₁ p₁'.lowSheet, ← H₂ d₂ p₂'.lowSheet, ← H d p'.lowSheet]
  exact tensorIso_trans_symm _ _ _
    (P.iso_comp hU hU₀ hU₁ h₁ h₂ h₃ h₁' h₂' h₃' hq₁ hq₂ hq _ _ _ _ _ _)

end Raise

/-- **Products of states in three colours are associative** along surfaces. -/
theorem product_assoc {v₁₂ v₂₃ v v' : Filled f 2 0 0} (hv₁₂ : A v₁₂.bordism) (hv₂₃ : A v₂₃.bordism)
    (hv : A v.bordism) (hv' : A v'.bordism) {r₁ r₂ r₃ r₁₂ r₂₃ r w₁ w₂ w₃ w₁₂ w₂₃ w : Filled f 1 0 0}
    {h₁ : v₁₂.fold ![1, 0] = w₁} {h₂ : v₁₂.fold ![0, 1] = w₂} {h₁₂ : v₁₂.fold ![1, 1] = w₁₂}
    {h₂' : v₂₃.fold ![1, 0] = w₂} {h₃ : v₂₃.fold ![0, 1] = w₃} {h₂₃ : v₂₃.fold ![1, 1] = w₂₃}
    {h₁₂' : v.fold ![1, 0] = w₁₂} {h₃' : v.fold ![0, 1] = w₃} {g : v.fold ![1, 1] = w}
    {h₁' : v'.fold ![1, 0] = w₁} {h₂₃' : v'.fold ![0, 1] = w₂₃} {g' : v'.fold ![1, 1] = w}
    {e₁ : SheetOver w₁.bordism} {e₂ : SheetOver w₂.bordism} {e₃ : SheetOver w₃.bordism}
    {e₁₂ : SheetOver w₁₂.bordism} {e₂₃ : SheetOver w₂₃.bordism} {e : SheetOver w.bordism}
    (H : (P.iso hv₁₂ h₁ h₂ h₁₂ e₁ e₂ e₁₂).hom ▷ _ ≫ (P.iso hv h₁₂' h₃' g e₁₂ e₃ e).hom =
      (α_ _ _ _).hom ≫ _ ◁ (P.iso hv₂₃ h₂' h₃ h₂₃ e₂ e₃ e₂₃).hom ≫
        (P.iso hv' h₁' h₂₃' g' e₁ e₂₃ e).hom)
    (p₁ : Ascent r₁ w₁) (p₂ : Ascent r₂ w₂) (p₃ : Ascent r₃ w₃) (p₁₂ : Ascent r₁₂ w₁₂)
    (p₂₃ : Ascent r₂₃ w₂₃) (p : Ascent r w) (d₁ : SheetOver r₁.bordism) (d₂ : SheetOver r₂.bordism)
    (d₃ : SheetOver r₃.bordism) (d₁₂ : SheetOver r₁₂.bordism) (d₂₃ : SheetOver r₂₃.bordism)
    (d : SheetOver r.bordism) :
    (P.product hv₁₂ h₁ h₂ h₁₂ p₁ p₂ p₁₂ d₁ d₂ d₁₂).hom ▷ _ ≫
        (P.product hv h₁₂' h₃' g p₁₂ p₃ p d₁₂ d₃ d).hom =
      (α_ _ _ _).hom ≫ _ ◁ (P.product hv₂₃ h₂' h₃ h₂₃ p₂ p₃ p₂₃ d₂ d₃ d₂₃).hom ≫
        (P.product hv' h₁' h₂₃' g' p₁ p₂₃ p d₁ d₂₃ d).hom := by
  rw [P.product_eq hv₁₂ h₁ h₂ h₁₂ p₁ p₂ p₁₂ d₁ d₂ d₁₂ e₁ e₂ e₁₂,
    P.product_eq hv h₁₂' h₃' g p₁₂ p₃ p d₁₂ d₃ d e₁₂ e₃ e,
    P.product_eq hv₂₃ h₂' h₃ h₂₃ p₂ p₃ p₂₃ d₂ d₃ d₂₃ e₂ e₃ e₂₃,
    P.product_eq hv' h₁' h₂₃' g' p₁ p₂₃ p d₁ d₂₃ d e₁ e₂₃ e]
  exact assoc_of_iso _ _ _ _ _ _ H

end PairValues

end AdditionalLemmas.CircleCore

end

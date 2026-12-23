/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Word

/-!
# A crossing and the crossing back

In a row of coloured strands a positive crossing and a negative one at the same place cancel, on
the labels and on the morphisms, in both orders.  So letters each followed by their inverses do
not change the morphism of a word.

## Main results

* `DefectTQFT.BookPage.crossHom_cancel`: a crossing and the crossing back.
* `DefectTQFT.BookPage.wordHom_excursion`: letters each followed by their inverses.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G)

/-- A crossing and the crossing back keep a row. -/
theorem crossRow_crossRow_not : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    crossRow d i (!e) (crossRow d i e r) = r
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, a :: b :: r => by simp [crossRow, strandDegree, mul_assoc]
  | 0, false, a :: b :: r => by simp [crossRow, strandDegree, mul_assoc]
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (a :: ·) (crossRow_crossRow_not i e r)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C) (V : ι → C)
  (hV : ∀ c, S.grading.component (d c) (V c))

omit [Preadditive C] in
/-- A crossing and its inverse. -/
theorem comp_inv_cancel {A B Y W : C} (β : A ⊗ B ≅ Y ⊗ A) (γ : Y ≅ W) (p : B = B) :
    (β.hom ≫ γ.hom ▷ A) ≫ (eqToHom rfl ≫ γ.inv) ▷ A ≫ β.inv = A ◁ eqToHom p := by
  simp

/-- **A positive crossing and then a negative one.** -/
theorem crossHom_true_false : ∀ (i : ℕ) (r : List (G × ι)),
    crossHom S d V hV i true r ≫ crossHom S d V hV i false (crossRow d i true r) =
      eqToHom (congrArg (rowObj S V) (crossRow_crossRow_not d i true r).symm)
  | 0, [] => (Category.id_comp _).trans rfl
  | 0, [_] => (Category.id_comp _).trans rfl
  | i + 1, [] => (Category.id_comp _).trans rfl
  | i + 1, a :: r => by
    refine ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (_ ◁ ·) (crossHom_true_false i r))).trans ?_
    exact whiskerLeft_eqToHom _ _
  | 0, a :: b :: r => by
    have key : ∀ (m : G) (e : m = b.1) (e' : strandDegree d a * b.1 = strandDegree d a * m),
        ((S.braiding _ _ (S.map_component a.1 (d a.2) _ (hV a.2))
            ((S.action.F b.1).obj (V b.2))).hom ≫
          (S.action.γ (strandDegree d a) b.1).hom.app (V b.2) ▷ _) ≫
          (eqToHom (congrArg (fun m => (S.action.F m).obj (V b.2)) e') ≫
            (S.action.γ (strandDegree d a) m).inv.app (V b.2)) ▷ _ ≫
          (S.braiding _ _ (S.map_component a.1 (d a.2) _ (hV a.2))
            ((S.action.F m).obj (V b.2))).inv =
        (S.action.F a.1).obj (V a.2) ◁
          eqToHom (congrArg (fun m => (S.action.F m).obj (V b.2)) e.symm) := by
      rintro _ rfl _
      exact comp_inv_cancel _ ((S.action.γ (strandDegree d a) b.1).app (V b.2)) _
    have flat : ∀ {X X' : C} (p : X = X'),
        (α_ ((S.action.F a.1).obj (V a.2)) X (rowObj S V r)).inv ≫
            ((S.action.F a.1).obj (V a.2) ◁ eqToHom p) ▷ rowObj S V r ≫ (α_ _ X' _).hom =
          eqToHom (congrArg (fun Y => (S.action.F a.1).obj (V a.2) ⊗ (Y ⊗ rowObj S V r)) p) := by
      rintro _ _ rfl
      simp
    show ((α_ _ _ _).inv ≫ _ ▷ _ ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫ _ ▷ _ ≫ (α_ _ _ _).hom) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
    refine Eq.trans ?_ (flat (congrArg (fun m => (S.action.F m).obj (V b.2))
      (inv_mul_cancel_left (strandDegree d a) b.1).symm))
    exact congrArg (fun x => (α_ _ _ _).inv ≫ x ▷ _ ≫ (α_ _ _ _).hom)
      (key _ (inv_mul_cancel_left _ _) (mul_inv_cancel_left _ _).symm)

/-- A positive crossing is an isomorphism. -/
theorem isIso_crossHom_true : ∀ (i : ℕ) (r : List (G × ι)),
    IsIso (crossHom S d V hV i true r)
  | 0, [] => inferInstanceAs (IsIso (𝟙 _))
  | 0, [_] => inferInstanceAs (IsIso (𝟙 _))
  | i + 1, [] => inferInstanceAs (IsIso (𝟙 _))
  | i + 1, a :: r => by
    have := isIso_crossHom_true i r
    exact inferInstanceAs (IsIso (_ ◁ crossHom S d V hV i true r))
  | 0, a :: b :: r =>
    ((α_ ((S.action.F a.1).obj (V a.2)) ((S.action.F b.1).obj (V b.2)) (rowObj S V r)).symm ≪≫
      whiskerRightIso (S.braiding _ _ (S.map_component a.1 (d a.2) _ (hV a.2))
          ((S.action.F b.1).obj (V b.2)) ≪≫
        whiskerRightIso ((S.action.γ (strandDegree d a) b.1).app (V b.2)) _) (rowObj S V r) ≪≫
      α_ _ _ _).isIso_hom

/-- **A crossing and the crossing back.** -/
theorem crossHom_cancel (i : ℕ) : ∀ (e : Bool) (r : List (G × ι)),
    crossHom S d V hV i e r ≫ crossHom S d V hV i (!e) (crossRow d i e r) =
      eqToHom (congrArg (rowObj S V) (crossRow_crossRow_not d i e r).symm)
  | true, r => crossHom_true_false d S V hV i r
  | false, r => by
    show crossHom S d V hV i false r ≫ crossHom S d V hV i true (crossRow d i false r) = _
    have := isIso_crossHom_true d S V hV i (crossRow d i false r)
    have key : ∀ {r' : List (G × ι)} (e : crossRow d i true (crossRow d i false r) = r'),
        crossHom S d V hV i true (crossRow d i false r) ≫ eqToHom (congrArg (rowObj S V) e) ≫
            crossHom S d V hV i false r' =
          eqToHom (congrArg (rowObj S V)
            ((crossRow_crossRow_not d i true (crossRow d i false r)).symm.trans
              (congrArg (crossRow d i false) e))) := by
      rintro _ rfl
      simp [crossHom_true_false]
    rw [← cancel_epi (crossHom S d V hV i true (crossRow d i false r) ≫
      eqToHom (congrArg (rowObj S V) (crossRow_crossRow_not d i false r)))]
    simp only [Category.assoc]
    rw [reassoc_of% key (crossRow_crossRow_not d i false r)]
    simp

/-- Two cancelling crossings after a morphism. -/
theorem comp_crossHom_pair (i : ℕ) : ∀ (e : Bool) {r₁ r₂ : List (G × ι)} {X : C}
    (x : X ⟶ rowObj S V r₁) (p : crossRow d i e (crossRow d i (!e) r₁) = r₂) (q : r₁ = r₂),
    ((x ≫ crossHom S d V hV i (!e) r₁) ≫ crossHom S d V hV i e (crossRow d i (!e) r₁)) ≫
        eqToHom (congrArg (rowObj S V) p) =
      x ≫ eqToHom (congrArg (rowObj S V) q)
  | true, r₁, _, _, x, p, rfl => by
    show ((x ≫ crossHom S d V hV i false r₁) ≫ crossHom S d V hV i true (crossRow d i false r₁)) ≫
      _ = _
    have h : crossHom S d V hV i false r₁ ≫ crossHom S d V hV i true (crossRow d i false r₁) = _ :=
      crossHom_cancel d S V hV i false r₁
    rw [Category.assoc x, h, Category.assoc]
    exact congrArg (x ≫ ·) (eqToHom_trans _ _)
  | false, r₁, _, _, x, p, rfl => by
    show ((x ≫ crossHom S d V hV i true r₁) ≫ crossHom S d V hV i false (crossRow d i true r₁)) ≫
      _ = _
    have h : crossHom S d V hV i true r₁ ≫ crossHom S d V hV i false (crossRow d i true r₁) = _ :=
      crossHom_true_false d S V hV i r₁
    rw [Category.assoc x, h, Category.assoc]
    exact congrArg (x ≫ ·) (eqToHom_trans _ _)

/-! ### Excursions -/

open SurgeryHQFT.OpenBook.Stages (excursion)

variable {n : ℕ}

/-- Excursions do not change the row at the top of a word. -/
theorem wordRow_excursion : ∀ (l w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordRow d (excursion l ++ w) r = wordRow d w r
  | [], _, _ => rfl
  | a :: l, w, r => by
    rw [← wordRow_excursion l w r]
    refine Eq.trans ?_ (crossRow_crossRow_not d a.1.val (!a.2) _)
    rw [Bool.not_not]
    rfl

/-- **Excursions do not change the morphism of a word.** -/
theorem wordHom_excursion : ∀ (l w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    wordHom S d V hV (excursion l ++ w) r ≫
        eqToHom (congrArg (rowObj S V) (wordRow_excursion d l w r)) =
      wordHom S d V hV w r
  | [], _, _ => Category.comp_id _
  | a :: l, w, r =>
    (comp_crossHom_pair d S V hV a.1.val a.2 (wordHom S d V hV (excursion l ++ w) r)
      (wordRow_excursion d (a :: l) w r) (wordRow_excursion d l w r)).trans (wordHom_excursion l w r)

end DefectTQFT.BookPage

end

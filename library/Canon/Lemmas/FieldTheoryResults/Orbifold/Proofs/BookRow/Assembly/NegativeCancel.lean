/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.NegativeMoves
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowFlips
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookBackProgramme

/-!
# A letter after the letter back cancels in front of a map

The programme of a letter followed by that of the letter back pairs each flip with its inverse,
from the last flip of the first programme outwards.  When the endomorphism of each pair moves
along the flips after it to one that a map absorbs, or is absorbed on the way, the two programmes
before that map are the map.

## Main results

* `FieldTheoryResults.Orbifold.flipProgramme_back_absorbed`: the seven flips.
* `FieldTheoryResults.Orbifold.saddleProgramme_back_absorbed`: the two saddles.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ Aᵢ Aⱼ B₃ B₅ C₄ C₆ D₁ D₅ E₄ E₈ F₃ F₆ G₄ G₉ H₄ H₆ I₀ I₅ J₀ J₃ R
    Z : C}

/-- **The seven flips and the seven back cancel** in front of a map that absorbs what their pairs
become. -/
theorem flipProgramme_back_absorbed
    {m₂ : D₅ ⊗ D₁ ⟶ A₁ ⊗ B₅} {m₃ : E₈ ⊗ E₄ ⟶ C₄ ⊗ A₈} {m₄ : F₃ ⊗ F₆ ⟶ C₆ ⊗ B₃}
    {m₅ : G₄ ⊗ G₉ ⟶ E₄ ⊗ A₉} {m₆ : H₄ ⊗ H₆ ⟶ F₆ ⊗ G₄} {m₇ : I₅ ⊗ I₀ ⟶ A₀ ⊗ D₅}
    {m₈ : J₀ ⊗ J₃ ⟶ I₀ ⊗ F₃} {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄}
    {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆} {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆}
    {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀} {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
    {k₂ : I₅ ⊗ D₁ ⟶ I₅ ⊗ D₁} {k₃ : E₈ ⊗ G₉ ⟶ E₈ ⊗ G₉} {k₄ : F₃ ⊗ H₄ ⟶ F₃ ⊗ H₄}
    {k₄' : J₃ ⊗ H₄ ⟶ J₃ ⊗ H₄} {k₅ : H₆ ⊗ G₉ ⟶ H₆ ⊗ G₉} {k₇ : I₅ ⊗ J₀ ⟶ I₅ ⊗ J₀}
    (h₂ : ∀ R, A₀ ◁ couponFront (m₂ ≫ n₂) R ≫ couponFront (n₇ ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) =
      couponFront (n₇ ≫ (β_ I₀ I₅).inv) (D₁ ⊗ R) ≫ I₀ ◁ couponFront k₂ R)
    (h₃ : ∀ R, couponFront (m₃ ≫ n₃) (A₉ ⊗ R) ≫ E₈ ◁ couponFront (n₅ ≫ (β_ G₉ G₄).inv) R =
      E₈ ◁ couponFront (n₅ ≫ (β_ G₉ G₄).inv) R ≫ couponFront k₃ (G₄ ⊗ R))
    (h₄ : ∀ R, couponFront (m₄ ≫ n₄) (G₄ ⊗ R) ≫ F₃ ◁ couponFront n₆ R =
      F₃ ◁ couponFront n₆ R ≫ couponFront k₄ (H₆ ⊗ R))
    (h₄' : ∀ R, I₀ ◁ couponFront k₄ R ≫ couponFront n₈ (H₄ ⊗ R) =
      couponFront n₈ (H₄ ⊗ R) ≫ J₀ ◁ couponFront k₄' R)
    (h₅ : ∀ R, F₆ ◁ couponFront (m₅ ≫ n₅) R ≫ couponFront n₆ (G₉ ⊗ R) =
      couponFront n₆ (G₉ ⊗ R) ≫ H₄ ◁ couponFront k₅ R)
    (h₇ : ∀ R, couponFront (m₇ ≫ n₇) (F₃ ⊗ R) ≫ I₅ ◁ couponFront n₈ R =
      I₅ ◁ couponFront n₈ R ≫ couponFront k₇ (J₃ ⊗ R))
    {Φ : I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))) ⟶ Z}
    (a₂ : couponFront k₂ _ ≫ Φ = Φ)
    (a₃ : I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ H₆ ◁ Aᵢ ◁ A₂ ◁ couponFront k₃ R ≫ Φ = Φ)
    (a₄ : I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ couponFront k₄' _ ≫ Φ = Φ)
    (a₅ : I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ H₄ ◁ endPast k₅ Aᵢ A₂ E₈ R ≫ Φ = Φ)
    (a₆ : I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ couponFront (m₆ ≫ n₆) _ ≫ Φ = Φ)
    (a₇ : outerPast k₇ D₁ A₇ Aⱼ _ ≫ Φ = Φ)
    (a₈ : I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront (m₈ ≫ n₈) _ ≫ Φ = Φ) :
    flipProgramme (NeutralBraiding.ofBraided C) m₂ m₃ m₄ m₅ m₆ m₇ m₈ trivial trivial trivial trivial
        R ≫
        flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R ≫ Φ = Φ := by
  let t₇ := I₅ ◁ passFront I₀ D₁ _ ≫ I₅ ◁ D₁ ◁ passFront I₀ A₇ _ ≫
    I₅ ◁ D₁ ◁ A₇ ◁ passFront I₀ Aⱼ _ ≫ I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₈ _ ≫ Φ
  let t₆ := couponFront n₇ _ ≫ t₇
  let t₅ := A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ passFront E₈ G₄ _ ≫
    A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ passFront A₂ G₄ _ ≫
    A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ passFront Aᵢ G₄ _ ≫
    A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ couponFront n₆ _ ≫ t₆
  let t₄ := A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ couponFront n₅ R ≫ t₅
  let t₃ := A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₄ _ ≫ t₄
  let t₂ := A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ t₃
  -- what stands behind the fifth object passes the flips at the outer line
  have past : ∀ {Y Y' W : C} (f : Y ⟶ Y') (u : I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (I₀ ⊗ Y')))) ⟶ W),
      A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ f ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
          I₅ ◁ D₁ ◁ passFront I₀ A₇ _ ≫ I₅ ◁ D₁ ◁ A₇ ◁ passFront I₀ Aⱼ Y' ≫ u =
        couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫ I₅ ◁ D₁ ◁ passFront I₀ A₇ _ ≫
          I₅ ◁ D₁ ◁ A₇ ◁ passFront I₀ Aⱼ Y ≫ I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ I₀ ◁ f ≫ u := fun f u => by
    have a := congrArg (I₅ ◁ ·) (whisker_passFront (A := I₀) (B := D₁) (A₇ ◁ Aⱼ ◁ f))
    have b := congrArg (fun t => I₅ ◁ D₁ ◁ t) (whisker_passFront (A := I₀) (B := A₇) (Aⱼ ◁ f))
    have c := congrArg (fun t => I₅ ◁ D₁ ◁ A₇ ◁ t) (whisker_passFront (A := I₀) (B := Aⱼ) f)
    simp only [MonoidalCategory.whiskerLeft_comp] at a b c
    rw [whisker_couponFront_assoc, reassoc_of% a, reassoc_of% b, reassoc_of% c]
  -- and the last flip
  have behind : ∀ {Y Y' W : C} (f : Y ⟶ Y') (u : I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗ Y'))))) ⟶ W),
      I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ I₀ ◁ F₃ ◁ f ≫ I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₈ Y' ≫ u =
        I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront n₈ Y ≫ I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ J₀ ◁ J₃ ◁ f ≫ u := fun f u => by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      whisker_couponFront]
  have e₇ : couponFront (m₇ ≫ n₇) _ ≫ t₇ = t₇ := by
    have e := move_outer h₇ D₁ A₇ Aⱼ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
    simp only [t₇]
    rw [reassoc_of% e, a₇]
  have e₆ : A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ couponFront (m₆ ≫ n₆) _ ≫ t₆ = t₆ := by
    simp only [t₆, t₇]
    rw [past, behind, a₆]
  have e₅ : A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁
      couponFront (m₅ ≫ n₅) R ≫ t₅ = t₅ := by
    have e := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ t) (move_lastSlit h₅ Aᵢ A₂ E₈ R)
    simp only [pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
    simp only [t₅, t₆, t₇]
    rw [reassoc_of% e, past, behind, a₅]
  have e₄ : A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront (m₄ ≫ n₄) _ ≫ t₄ = t₄ := by
    have w : ∀ {Y Y' W : C} (f : Y ⟶ Y')
        (u : A₀ ⊗ (D₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (F₃ ⊗ (F₆ ⊗ Y')))))) ⟶ W),
        A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront (m₄ ≫ n₄) Y ≫
            A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ f ≫ u =
          A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ f ≫
            A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ couponFront (m₄ ≫ n₄) Y' ≫ u := fun f u => by
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        whisker_couponFront]
    have e := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ t) (h₄ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))))
    have e' := congrArg (fun t => I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ t)
      (h₄' (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))
    simp only [MonoidalCategory.whiskerLeft_comp] at e e'
    simp only [t₄, t₅, t₆, t₇]
    rw [w, w, w, w, reassoc_of% e, past, reassoc_of% e', a₄]
  have e₃ : A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront (m₃ ≫ n₃) _ ≫
      t₃ = t₃ := by
    have e := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ t)
      (move_lastGap h₃ R)
    have w := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ t)
      (whisker_couponFront n₄ (Aᵢ ◁ A₂ ◁ couponFront (m₃ ≫ n₃) (A₉ ⊗ R)))
    have p := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ t)
      (((congrArg (F₆ ◁ ·) (whisker_pullTwo (I := Aᵢ) (M := A₂) (X := G₄) (couponFront k₃ R))).trans
        (MonoidalCategory.whiskerLeft_comp _ _ _)))
    simp only [pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc] at e w p
    simp only [t₃, t₄, t₅, t₆, t₇]
    have q := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ t)
      (whisker_couponFront n₆ (Aᵢ ◁ A₂ ◁ couponFront k₃ R))
    simp only [MonoidalCategory.whiskerLeft_comp] at q
    rw [reassoc_of% w, reassoc_of% e, reassoc_of% p, reassoc_of% q, past, behind, a₃]
  have e₂ : A₀ ◁ couponFront (m₂ ≫ n₂) _ ≫ t₂ = t₂ := by
    have w : ∀ {Y Y' W : C} (f : Y ⟶ Y') (u : A₀ ⊗ (D₅ ⊗ (D₁ ⊗ Y')) ⟶ W),
        A₀ ◁ couponFront (m₂ ≫ n₂) Y ≫ A₀ ◁ D₅ ◁ D₁ ◁ f ≫ u =
          A₀ ◁ D₅ ◁ D₁ ◁ f ≫ A₀ ◁ couponFront (m₂ ≫ n₂) Y' ≫ u := fun f u => by
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront]
    have w' : ∀ {Y Y' W : C} (f : Y ⟶ Y') (u : I₅ ⊗ (D₁ ⊗ Y') ⟶ W),
        couponFront k₂ Y ≫ I₅ ◁ D₁ ◁ f ≫ u = I₅ ◁ D₁ ◁ f ≫ couponFront k₂ Y' ≫ u := fun f u => by
      rw [← whisker_couponFront_assoc]
    simp only [t₂, t₃, t₄, t₅, t₆, t₇]
    rw [w, w, w, w, w, w, w, reassoc_of% move_firstGap h₂, w', w', w', a₂]
  have q₂ := congrArg (A₀ ◁ ·) (couponFront_comp m₂ n₂
    (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))))
  have q₃ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ t)
    (couponFront_comp m₃ n₃ (A₉ ⊗ R))
  have q₄ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ t)
    (couponFront_comp m₄ n₄ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (E₄ ⊗ (A₉ ⊗ R))))))
  have q₅ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ E₈ ◁ t)
    (couponFront_comp m₅ n₅ R)
  have pE := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ A₂ ◁ t)
    (passFrontInv_passFront E₈ G₄ (G₉ ⊗ R))
  have p₂ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ Aᵢ ◁ t)
    (passFrontInv_passFront A₂ G₄ (E₈ ⊗ (G₉ ⊗ R)))
  have pᵢ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ F₆ ◁ t)
    (passFrontInv_passFront Aᵢ G₄ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))
  have q₆ := congrArg (fun t => A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ F₃ ◁ t)
    (couponFront_comp m₆ n₆ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))))
  have p₁ := congrArg (I₅ ◁ ·) (passFrontInv_passFront I₀ D₁
    (A₇ ⊗ (Aⱼ ⊗ (F₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))
  have p₇ := congrArg (fun t => I₅ ◁ D₁ ◁ t) (passFrontInv_passFront I₀ A₇
    (Aⱼ ⊗ (F₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))))))))
  have pⱼ := congrArg (fun t => I₅ ◁ D₁ ◁ A₇ ◁ t) (passFrontInv_passFront I₀ Aⱼ
    (F₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))
  have q₈ := congrArg (fun t => I₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ t)
    (couponFront_comp m₈ n₈ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))))))
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_id]
    at q₂ q₃ q₄ q₅ pE p₂ pᵢ q₆ p₁ p₇ pⱼ q₈
  simp only [t₂, t₃, t₄, t₅, t₆, t₇] at e₂ e₃ e₄ e₅ e₆ e₇
  simp only [flipProgramme, flipProgrammeBack, Category.assoc]
  erw [reassoc_of% q₂, e₂, reassoc_of% q₃, e₃, reassoc_of% q₄, e₄, reassoc_of% q₅, e₅,
    reassoc_of% pE, reassoc_of% p₂, reassoc_of% pᵢ, reassoc_of% q₆, e₆, couponFront_comp_assoc,
    e₇, reassoc_of% p₁, reassoc_of% p₇, reassoc_of% pⱼ, reassoc_of% q₈, a₈]

/-- **The two saddles and the two back cancel** in front of the seven flips back. -/
theorem saddleProgramme_back_absorbed
    {m₀ : C₆ ⊗ C₄ ⟶ A₄ ⊗ A₆} {m₁ : B₅ ⊗ B₃ ⟶ A₃ ⊗ A₅} {n₀ : A₄ ⊗ A₆ ⟶ C₆ ⊗ C₄}
    {n₁ : A₃ ⊗ A₅ ⟶ B₅ ⊗ B₃} {n₂ : A₁ ⊗ B₅ ⟶ D₅ ⊗ D₁} {n₃ : C₄ ⊗ A₈ ⟶ E₈ ⊗ E₄}
    {n₄ : C₆ ⊗ B₃ ⟶ F₃ ⊗ F₆} {n₅ : E₄ ⊗ A₉ ⟶ G₄ ⊗ G₉} {n₆ : F₆ ⊗ G₄ ⟶ H₄ ⊗ H₆}
    {n₇ : A₀ ⊗ D₅ ⟶ I₅ ⊗ I₀} {n₈ : I₀ ⊗ F₃ ⟶ J₀ ⊗ J₃}
    {k : C₆ ⊗ E₄ ⟶ C₆ ⊗ E₄} {k' : C₆ ⊗ G₄ ⟶ C₆ ⊗ G₄} {k'' : F₆ ⊗ G₄ ⟶ F₆ ⊗ G₄}
    {l : D₅ ⊗ B₃ ⟶ D₅ ⊗ B₃} {l' : I₀ ⊗ B₃ ⟶ I₀ ⊗ B₃} {l'' : I₀ ⊗ F₃ ⟶ I₀ ⊗ F₃}
    (h₃ : ∀ R, couponFront (m₀ ≫ n₀) (A₈ ⊗ R) ≫ C₆ ◁ couponFront (n₃ ≫ (β_ E₈ E₄).hom) R =
      C₆ ◁ couponFront (n₃ ≫ (β_ E₈ E₄).hom) R ≫ couponFront k (E₈ ⊗ R))
    (h₅ : ∀ R, couponFront k (A₉ ⊗ R) ≫ C₆ ◁ couponFront n₅ R =
      C₆ ◁ couponFront n₅ R ≫ couponFront k' (G₉ ⊗ R))
    (h₄ : ∀ R, B₃ ◁ couponFront k' R ≫ couponFront ((β_ B₃ C₆).hom ≫ n₄) (G₄ ⊗ R) =
      couponFront ((β_ B₃ C₆).hom ≫ n₄) (G₄ ⊗ R) ≫ F₃ ◁ couponFront k'' R)
    (h₆ : ∀ R, couponFront k'' R ≫ couponFront n₆ R = couponFront n₆ R)
    (g₂ : ∀ R, A₁ ◁ couponFront (m₁ ≫ n₁) R ≫ couponFront (n₂ ≫ (β_ D₅ D₁).hom) (B₃ ⊗ R) =
      couponFront (n₂ ≫ (β_ D₅ D₁).hom) (B₃ ⊗ R) ≫ D₁ ◁ couponFront l R)
    (g₇ : ∀ R, A₀ ◁ couponFront l R ≫ couponFront n₇ (B₃ ⊗ R) =
      couponFront n₇ (B₃ ⊗ R) ≫ I₅ ◁ couponFront l' R)
    (g₄ : ∀ R, couponFront l' (C₆ ⊗ R) ≫ I₀ ◁ couponFront ((β_ B₃ C₆).hom ≫ n₄) R =
      I₀ ◁ couponFront ((β_ B₃ C₆).hom ≫ n₄) R ≫ couponFront l'' (F₆ ⊗ R))
    (g₈ : ∀ R, couponFront l'' R ≫ couponFront n₈ R = couponFront n₈ R)
    {W : C} (Φ : I₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ (J₀ ⊗ (J₃ ⊗
      (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R))))))))))) ⟶ W) :
    saddleProgramme (NeutralBraiding.ofBraided C) m₀ m₁ trivial trivial trivial trivial R ≫
        saddleProgrammeBack (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R ≫
          flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial
              trivial trivial R ≫ Φ =
      flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
          trivial R ≫ Φ := by
  let F := F₃ ◁ (F₆ ◁ Aᵢ ◁ A₂ ◁ (E₈ ◁ couponFront n₅ R ≫ passFront E₈ G₄ _) ≫
    F₆ ◁ pullTwo Aᵢ A₂ G₄ _ ≫ couponFront n₆ _)
  let tail : C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R)))))) ⟶
      F₃ ⊗ (H₄ ⊗ (H₆ ⊗ (Aᵢ ⊗ (A₂ ⊗ (E₈ ⊗ (G₉ ⊗ R)))))) :=
    C₆ ◁ B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _ ≫ couponFront n₄ _ ≫ F
  have hf : flipProgrammeBack (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial trivial R =
      A₀ ◁ couponFront n₂ _ ≫ A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ tail ≫
        couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫ I₅ ◁ D₁ ◁ (passFront I₀ A₇ _ ≫
          A₇ ◁ (passFront I₀ Aⱼ _ ≫ Aⱼ ◁ couponFront n₈ _)) := by
    simp only [tail, F, flipProgrammeBack, pullTwo, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hs : saddleProgrammeBack (A₀ := A₀) (A₁ := A₁) (A₇ := A₇) (Aⱼ := Aⱼ) (Aᵢ := Aᵢ) (A₂ := A₂)
      (A₈ := A₈) (A₉ := A₉) (NeutralBraiding.ofBraided C) n₀ n₁ trivial trivial trivial trivial R =
      A₀ ◁ A₁ ◁ (A₃ ◁ Aᵢ ◁ A₂ ◁ passFront A₄ A₅ _ ≫ A₃ ◁ pullTwo Aᵢ A₂ A₅ _ ≫
        couponFront n₁ _ ≫ B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
          Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _)))) := by
    simp only [saddleProgrammeBack, pullFour, pullThree, pullTwo,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- the flip at the crossing
  have e₀ : A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront (m₀ ≫ n₀) _ ≫
      pullThree B₃ Aᵢ A₂ C₆ _) ≫
        flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R =
      A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ pullThree B₃ Aᵢ A₂ C₆ _ ≫
        flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R := by
    have e : (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront (m₀ ≫ n₀) _ ≫ pullThree B₃ Aᵢ A₂ C₆ _) ≫ tail =
        pullThree B₃ Aᵢ A₂ C₆ _ ≫ tail :=
      (Category.assoc _ _ _).trans (cross_absorbed h₃ h₅ h₄ h₆ R)
    have sw : ∀ {Y Y' Z' : C} (f : Y ⟶ Y') (u : A₀ ⊗ (D₅ ⊗ (D₁ ⊗ (A₇ ⊗ (Aⱼ ⊗ Y')))) ⟶ Z'),
        A₀ ◁ A₁ ◁ B₅ ◁ A₇ ◁ Aⱼ ◁ f ≫ A₀ ◁ couponFront n₂ _ ≫ u =
          A₀ ◁ couponFront n₂ _ ≫ A₀ ◁ D₅ ◁ D₁ ◁ A₇ ◁ Aⱼ ◁ f ≫ u := fun f u => by
      simp only [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_couponFront]
    rw [hf, sw, sw]
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, e]
  -- the flip at the saddle
  let rest : B₅ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (A₄ ⊗ (A₇ ⊗ (Aⱼ ⊗ (A₆ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))) ⟶
      B₅ ⊗ (A₇ ⊗ (Aⱼ ⊗ (C₆ ⊗ (B₃ ⊗ (Aᵢ ⊗ (A₂ ⊗ (C₄ ⊗ (A₈ ⊗ (A₉ ⊗ R))))))))) :=
    B₅ ◁ (pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ A₇ ◁ (pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫
      Aⱼ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _)))
  have e₁ : A₀ ◁ A₁ ◁ couponFront (m₁ ≫ n₁) _ ≫ A₀ ◁ A₁ ◁ rest ≫
      flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
          trivial R =
      A₀ ◁ A₁ ◁ rest ≫
        flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R := by
    have reorder : A₀ ◁ A₁ ◁ rest ≫
        flipProgrammeBack (NeutralBraiding.ofBraided C) n₂ n₃ n₄ n₅ n₆ n₇ n₈ trivial trivial trivial
            trivial R =
        A₀ ◁ couponFront n₂ _ ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ _ ≫
          I₅ ◁ D₁ ◁ (I₀ ◁ pullFour B₃ Aᵢ A₂ A₄ A₇ _ ≫ passFront I₀ A₇ _ ≫
            A₇ ◁ (I₀ ◁ pullFour B₃ Aᵢ A₂ A₄ Aⱼ _ ≫ passFront I₀ Aⱼ _ ≫
              Aⱼ ◁ (I₀ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫ tail) ≫
                couponFront n₈ _))) := by
      have deep : ∀ {Y Y' Z' : C} (f : Y ⟶ Y') (u : I₅ ⊗ (D₁ ⊗ (I₀ ⊗ Y')) ⟶ Z'),
          A₀ ◁ D₅ ◁ D₁ ◁ f ≫ couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ Y' ≫ u =
            couponFront n₇ _ ≫ I₅ ◁ passFront I₀ D₁ Y ≫ I₅ ◁ D₁ ◁ I₀ ◁ f ≫ u := fun f u => by
        rw [whisker_couponFront_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc I₅,
          whisker_passFront, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [hf]
      simp only [rest]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc A₀ (A₁ ◁ B₅ ◁ _) (couponFront n₂ _),
        whisker_couponFront, MonoidalCategory.whiskerLeft_comp_assoc, deep, deep]
      simp only [← MonoidalCategory.whiskerLeft_comp I₅, ← MonoidalCategory.whiskerLeft_comp D₁,
        Category.assoc, MonoidalCategory.whiskerLeft_comp I₀]
      rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp A₇]
      rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp A₇]
      simp only [MonoidalCategory.whiskerLeft_comp I₀, Category.assoc]
      rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp Aⱼ]
      rw [whisker_passFront_assoc, ← MonoidalCategory.whiskerLeft_comp Aⱼ]
      simp only [MonoidalCategory.whiskerLeft_comp I₀, Category.assoc]
    have last : couponFront l' _ ≫
        I₀ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫ tail) ≫
          couponFront n₈ _ =
        I₀ ◁ (B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫ tail) ≫
          couponFront n₈ _ := by
      have e : B₃ ◁ Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullThree B₃ Aᵢ A₂ C₆ _ ≫ tail =
          B₃ ◁ (Aᵢ ◁ A₂ ◁ couponFront n₀ _ ≫ pullTwo Aᵢ A₂ C₆ _ ≫
              C₆ ◁ Aᵢ ◁ A₂ ◁ couponFront n₃ _) ≫
            couponFront ((β_ B₃ C₆).hom ≫ n₄) _ ≫ F := by
        simp only [tail, pullThree, ← couponFront_comp, ← passFront_eq,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [whisker_passFront_assoc]
      rw [e]
      simp only [MonoidalCategory.whiskerLeft_comp I₀, Category.assoc]
      rw [← whisker_couponFront_assoc, reassoc_of% g₄]
      simp only [F, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp only [← whisker_couponFront_assoc, g₈]
    rw [reorder, reassoc_of% move_saddle g₂ g₇]
    simp only [← MonoidalCategory.whiskerLeft_comp I₅, ← MonoidalCategory.whiskerLeft_comp D₁]
    rw [reassoc_of% move_passage l' Aᵢ A₂ A₄ A₇, ← MonoidalCategory.whiskerLeft_comp A₇,
      reassoc_of% move_passage l' Aᵢ A₂ A₄ Aⱼ, ← MonoidalCategory.whiskerLeft_comp Aⱼ, last]
  simp only [saddleProgramme, hs, rest, pullTwo, pullThree, pullFour,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at e₀ e₁ ⊢
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    passFrontInv_passFront, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    couponFront_comp_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% e₁]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    passFrontInv_passFront_assoc, passFrontInv_passFront, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, couponFront_comp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% e₀]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    passFrontInv_passFront, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end FieldTheoryResults.Orbifold

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.LetterReduction

/-!
# Endomorphisms of the outer lines pass the four flips of crossing pipes

When endomorphisms of the lines before each of the four flips become endomorphisms of the lines
after another flip, so they do through the four flips with the passages between them.

## Main results

* `FieldTheoryResults.Orbifold.windowCross_natural`: the four squares give one.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open DefectTQFT DefectTQFT.BookCells

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- What happens on the object that passes in front. -/
@[reassoc]
theorem passFront_left {A A' : C} (f : A ⟶ A') (B R : C) :
    f ▷ (B ⊗ R) ≫ passFront A' B R = passFront A B R ≫ B ◁ f ▷ R := by
  rw [passFront_eq, passFront_eq]
  simp only [couponFront, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle]

/-- What happens on the object that is passed. -/
@[reassoc]
theorem passFront_right (A : C) {B B' : C} (f : B ⟶ B') (R : C) :
    A ◁ f ▷ R ≫ passFront A B' R = passFront A B R ≫ f ▷ (A ⊗ R) := by
  rw [passFront_eq, passFront_eq]
  simp only [couponFront, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left]

/-- What happens on the object that is pulled left behind three. -/
@[reassoc]
theorem pullThree_pulled (A I M : C) {X X' : C} (f : X ⟶ X') (R : C) :
    A ◁ I ◁ M ◁ f ▷ R ≫ pullThree A I M X' R =
      pullThree A I M X R ≫ f ▷ (A ⊗ (I ⊗ (M ⊗ R))) := by
  simp only [pullThree, pullTwo, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc A (I ◁ M ◁ f ▷ R) (I ◁ passFront M X' R),
    ← MonoidalCategory.whiskerLeft_comp I, passFront_right, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc A (I ◁ f ▷ (M ⊗ R)), passFront_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, passFront_right]

/-- What happens on the fourth of the objects behind which one is pulled left. -/
@[reassoc]
theorem pullFour_fourth (A I M : C) {D D' : C} (f : D ⟶ D') (X R : C) :
    A ◁ I ◁ M ◁ f ▷ (X ⊗ R) ≫ pullFour A I M D' X R =
      pullFour A I M D X R ≫ X ◁ A ◁ I ◁ M ◁ f ▷ R := by
  simp only [pullFour, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, passFront_left]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_pullThree]

omit [BraidedCategory C] in
/-- Endomorphisms before a coupon become those after it. -/
@[reassoc]
theorem couponFront_square {A B A' B' : C} {f f' : A ⊗ B ⟶ A' ⊗ B'} {u : A ⟶ A} {v : B ⟶ B}
    {u' : A' ⟶ A'} {v' : B' ⟶ B'} (h : (u ⊗ₘ v) ≫ f' = f ≫ (u' ⊗ₘ v')) (R : C) :
    u ▷ (B ⊗ R) ≫ A ◁ v ▷ R ≫ couponFront f' R =
      couponFront f R ≫ u' ▷ (B' ⊗ R) ≫ A' ◁ v' ▷ R := by
  have e : ∀ {X Y : C} (a : X ⟶ X) (b : Y ⟶ Y),
      a ▷ (Y ⊗ R) ≫ X ◁ b ▷ R = couponFront (a ⊗ₘ b) R := fun a b => by
    simp only [couponFront, MonoidalCategory.tensorHom_def]; monoidal
  rw [reassoc_of% e u v, e u' v', couponFront_comp, couponFront_comp, h]

variable {Ea Gc B₅ Za Ga Gc' I₀ Ec Zt Ez Ec' Ga' : C}

/-- **The four squares of the flips give one of the four flips together.** -/
theorem windowCross_natural {fA fA' : Ea ⊗ Gc ⟶ B₅ ⊗ Za} {fL fL' : Ga ⊗ B₅ ⟶ Gc' ⊗ I₀}
    {fB fB' : Za ⊗ Ec ⟶ Zt ⊗ Ez} {fC fC' : I₀ ⊗ Zt ⟶ Ec' ⊗ Ga'}
    {ga : Ga ⟶ Ga} {ea : Ea ⟶ Ea} {gc : Gc ⟶ Gc} {za : Za ⟶ Za} {gc' : Gc' ⟶ Gc'} {i₀ : I₀ ⟶ I₀}
    {zt : Zt ⟶ Zt} {ez : Ez ⟶ Ez} {ga' : Ga' ⟶ Ga'}
    (hA : (ea ⊗ₘ gc) ≫ fA' = fA ≫ (𝟙 B₅ ⊗ₘ za)) (hL : (ga ⊗ₘ 𝟙 B₅) ≫ fL' = fL ≫ (gc' ⊗ₘ i₀))
    (hB : (za ⊗ₘ 𝟙 Ec) ≫ fB' = fB ≫ (zt ⊗ₘ ez))
    (hC : (i₀ ⊗ₘ zt) ≫ fC' = fC ≫ (𝟙 Ec' ⊗ₘ ga'))
    (P₀ Hi Aᵢ A₂ A₇ Aⱼ Hc R : C) :
    P₀ ◁ (ga ▷ _ ≫ Ga ◁ Hi ◁ Aᵢ ◁ A₂ ◁ (ea ▷ _ ≫ Ea ◁ gc ▷ _)) ≫
        windowCross fA' fL' fB' fC' P₀ Hi Aᵢ A₂ A₇ Aⱼ Hc R =
      windowCross fA fL fB fC P₀ Hi Aᵢ A₂ A₇ Aⱼ Hc R ≫
        P₀ ◁ (gc' ▷ _ ≫
          Gc' ◁ A₇ ◁ Aⱼ ◁ Hc ◁ Ec' ◁ (ga' ▷ _ ≫ Ga' ◁ Hi ◁ Aᵢ ◁ A₂ ◁ ez ▷ R)) := by
  have a : ∀ Y : C, Hi ◁ Aᵢ ◁ A₂ ◁ ea ▷ (Gc ⊗ Y) ≫ Hi ◁ Aᵢ ◁ A₂ ◁ Ea ◁ gc ▷ Y ≫
      Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fA' Y ≫ pullThree Hi Aᵢ A₂ B₅ _ =
      (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fA Y ≫ pullThree Hi Aᵢ A₂ B₅ _) ≫
        B₅ ◁ Hi ◁ Aᵢ ◁ A₂ ◁ za ▷ Y := fun Y => by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [couponFront_square hA]
    simp only [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whisker_pullThree]
  have l : ∀ {Y Y' : C} (t : Y ⟶ Y'), ga ▷ (B₅ ⊗ Y) ≫ Ga ◁ B₅ ◁ t ≫ couponFront fL' Y' =
      couponFront fL Y ≫ gc' ▷ (I₀ ⊗ Y) ≫ Gc' ◁ (i₀ ▷ Y ≫ I₀ ◁ t) := fun {Y Y'} t => by
    rw [whisker_couponFront]
    have e := couponFront_square hL Y
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
    rw [reassoc_of% e, MonoidalCategory.whiskerLeft_comp]
  have p : ∀ (X Y : C), i₀ ▷ _ ≫ I₀ ◁ Hi ◁ Aᵢ ◁ A₂ ◁ za ▷ (X ⊗ Y) ≫
      I₀ ◁ pullFour Hi Aᵢ A₂ Za X Y ≫ passFront I₀ X _ =
      (I₀ ◁ pullFour Hi Aᵢ A₂ Za X Y ≫ passFront I₀ X _) ≫
        X ◁ (i₀ ▷ _ ≫ I₀ ◁ Hi ◁ Aᵢ ◁ A₂ ◁ za ▷ Y) := fun X Y => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, pullFour_fourth,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_passFront,
      ← whisker_exchange_assoc, passFront_left_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have b : i₀ ▷ _ ≫ I₀ ◁ Hi ◁ Aᵢ ◁ A₂ ◁ za ▷ (Ec ⊗ R) ≫
      I₀ ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fB' R ≫ pullThree Hi Aᵢ A₂ Zt _) ≫ couponFront fC' _ =
      (I₀ ◁ (Hi ◁ Aᵢ ◁ A₂ ◁ couponFront fB R ≫ pullThree Hi Aᵢ A₂ Zt _) ≫ couponFront fC _) ≫
        Ec' ◁ (ga' ▷ _ ≫ Ga' ◁ Hi ◁ Aᵢ ◁ A₂ ◁ ez ▷ R) := by
    have e := couponFront_square hB R
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
    have e' := couponFront_square hC (Hi ⊗ (Aᵢ ⊗ (A₂ ⊗ (Ez ⊗ R))))
    simp only [id_whiskerRight, Category.id_comp] at e'
    rw [← MonoidalCategory.whiskerLeft_comp_assoc I₀, ← MonoidalCategory.whiskerLeft_comp_assoc Hi,
      ← MonoidalCategory.whiskerLeft_comp Aᵢ, ← MonoidalCategory.whiskerLeft_comp A₂, e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc I₀ (Hi ◁ Aᵢ ◁ A₂ ◁ Zt ◁ ez ▷ R),
      whisker_pullThree, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whisker_couponFront,
      ← MonoidalCategory.whiskerLeft_comp_assoc I₀ (Hi ◁ Aᵢ ◁ A₂ ◁ zt ▷ (Ez ⊗ R)),
      pullThree_pulled, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      whisker_exchange_assoc (g := zt ▷ _), reassoc_of% e']
  simp only [windowCross, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (P₀ ◁ ·) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc Ga (Hi ◁ Aᵢ ◁ A₂ ◁ Ea ◁ _),
    ← MonoidalCategory.whiskerLeft_comp_assoc Ga, ← MonoidalCategory.whiskerLeft_comp_assoc Ga]
  simp only [Category.assoc]
  rw [a]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, reassoc_of% l]
  simp only [← MonoidalCategory.whiskerLeft_comp Gc', ← MonoidalCategory.whiskerLeft_comp_assoc Gc',
    Category.assoc]
  rw [← whisker_exchange]
  refine congrArg (fun t => Ga ◁ _ ≫ Ga ◁ _ ≫ couponFront fL _ ≫ t) ?_
  conv_rhs => rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc]
  refine congrArg (fun t => Gc' ◁ t ≫ _) ?_
  simp only [Category.assoc]
  rw [reassoc_of% p]
  simp only [← MonoidalCategory.whiskerLeft_comp A₇]
  simp only [Category.assoc]
  rw [reassoc_of% p]
  simp only [← MonoidalCategory.whiskerLeft_comp Aⱼ, Category.assoc]
  rw [reassoc_of% p]
  have b' := congrArg (A₇ ◁ Aⱼ ◁ Hc ◁ ·) b
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at b' ⊢
  rw [b']

end FieldTheoryResults.Orbifold

end

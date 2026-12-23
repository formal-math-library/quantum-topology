/-
Two pairs of twisted letters with the positive letters exchanged.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PairContexts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Rotations

/-!
# Two pairs with the positive letters exchanged

The exchange of the first letters of two pairs turns the crossed removal of the pairs into the
separate one and two inserted pairs, one inside the other, into two separate ones. A saddle on the
first pair below this exchange and one above it are each, by these and the zigzags, separate before
the other and crossed after it.

## Main definitions

* `CobordismLow.TwistedComposites.exchangePlus`: the exchange.
* `CobordismLow.TwistedComposites.crossed`: the crossed removal with endomorphisms.

## Main results

* `CobordismLow.TwistedComposites.exchangePlus_crossed`, `doubleCoev_exchangePlus`.
-/

namespace CobordismLow.TwistedComposites

open CategoryTheory MonoidalCategory Canon.MonoidalElbows

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A B : C}

variable (A B) in
/-- The first and the last of three letters change places. -/
def exchangeOuter : (A ⊗ B) ⊗ A ⟶ (A ⊗ B) ⊗ A :=
  (β_ (A ⊗ B) A).hom ≫ A ◁ (β_ A B).hom ≫ (α_ A B A).inv

variable (A B) in
/-- The first letters of two pairs change places. -/
def exchangePlus : (A ⊗ B) ⊗ (A ⊗ B) ⟶ (A ⊗ B) ⊗ (A ⊗ B) :=
  (α_ (A ⊗ B) A B).inv ≫ exchangeOuter A B ▷ B ≫ (α_ (A ⊗ B) A B).hom

/-- The crossed removal of two pairs, with endomorphisms of their first letters. -/
def crossed (e : A ⊗ B ⟶ 𝟙_ C) (f₁ f₂ : A ⟶ A) : (A ⊗ B) ⊗ (A ⊗ B) ⟶ 𝟙_ C :=
  (α_ (A ⊗ B) A B).inv ≫ ((A ⊗ B) ◁ f₂ ≫
    ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ f₁) ▷ B ≫ e

/-- The exchange is an involution. -/
theorem exchangeOuter_exchangeOuter : exchangeOuter A B ≫ exchangeOuter A B = 𝟙 _ := by
  have hA : ∀ {Z : C} (h : A ⊗ A ⊗ B ⟶ Z),
      A ◁ (β_ A B).hom ≫ A ◁ (β_ B A).hom ≫ h = h := fun h ↦ by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [exchangeOuter, BraidedCategory.braiding_tensor_left_hom, Category.assoc,
    Iso.inv_hom_id_assoc, hA, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id]

/-- The exchange of pairs is an involution. -/
theorem exchangePlus_exchangePlus : exchangePlus A B ≫ exchangePlus A B = 𝟙 _ := by
  simp only [exchangePlus, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, exchangeOuter_exchangeOuter, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

/-- An endomorphism of the first of three letters moves to the last. -/
theorem exchangeOuter_naturality (f : A ⟶ A) :
    f ▷ B ▷ A ≫ exchangeOuter A B = exchangeOuter A B ≫ (A ⊗ B) ◁ f := by
  simp only [exchangeOuter, Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right]

/-- An endomorphism of the last of three letters moves to the first. -/
theorem exchangeOuter_naturality' (f : A ⟶ A) :
    (A ⊗ B) ◁ f ≫ exchangeOuter A B = exchangeOuter A B ≫ f ▷ B ▷ A := by
  simp only [exchangeOuter, Category.assoc]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← associator_inv_naturality_left,
    ← whisker_exchange_assoc]

/-- Endomorphisms of the first letters pass the exchange. -/
theorem exchangePlus_naturality (f g : A ⟶ A) :
    (f ▷ B ⊗ₘ g ▷ B) ≫ exchangePlus A B = exchangePlus A B ≫ (g ▷ B ⊗ₘ f ▷ B) := by
  have h : ∀ x y : A ⟶ A, (x ▷ B ⊗ₘ y ▷ B) =
      (α_ (A ⊗ B) A B).inv ≫ (x ▷ B ▷ A ≫ (A ⊗ B) ◁ y) ▷ B ≫ (α_ (A ⊗ B) A B).hom := by
    intro x y
    simp [MonoidalCategory.tensorHom_def]
  have k : (f ▷ B ▷ A ≫ (A ⊗ B) ◁ g) ≫ exchangeOuter A B =
      exchangeOuter A B ≫ (g ▷ B ▷ A ≫ (A ⊗ B) ◁ f) := by
    rw [Category.assoc, exchangeOuter_naturality', reassoc_of% exchangeOuter_naturality f,
      ← whisker_exchange]
  simp only [h, exchangePlus, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, k, comp_whiskerRight_assoc]

variable (e : A ⊗ B ⟶ 𝟙_ C)

/-- The endomorphisms of the crossed removal may be made beforehand. -/
theorem crossed_eq_comp (f₁ f₂ : A ⟶ A) :
    crossed e f₁ f₂ = (f₁ ▷ B ⊗ₘ f₂ ▷ B) ≫ crossed e (𝟙 A) (𝟙 A) := by
  simp only [crossed, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, Category.id_comp, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_inv_naturality_middle_assoc]
  have k : f₁ ▷ B ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom =
      (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom ≫ f₁ := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [← comp_whiskerRight_assoc, k]

/-- The exchange turns the crossed removal into the separate one. -/
theorem exchangePlus_crossed (f g : A ⟶ A) :
    exchangePlus A B ≫ crossed e g f = (f ▷ B ≫ e ⊗ₘ g ▷ B ≫ e) ≫ (λ_ (𝟙_ C)).hom := by
  have h : exchangeOuter A B ≫ (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom =
      e ▷ A ≫ (λ_ A).hom := by
    simp only [exchangeOuter, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry_assoc,
      ← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor]
  rw [crossed_eq_comp, ← Category.assoc, ← exchangePlus_naturality, Category.assoc]
  have h₀ : exchangePlus A B ≫ crossed e (𝟙 A) (𝟙 A) = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C)).hom := by
    simp only [exchangePlus, crossed, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h]
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    monoidal
  rw [h₀, tensorHom_comp_tensorHom_assoc]

/-- The crossed removal is the separate one after the exchange. -/
theorem crossed_eq_exchangePlus (f g : A ⟶ A) :
    crossed e g f = exchangePlus A B ≫ (f ▷ B ≫ e ⊗ₘ g ▷ B ≫ e) ≫ (λ_ (𝟙_ C)).hom := by
  rw [← exchangePlus_crossed e f g, ← Category.assoc, exchangePlus_exchangePlus, Category.id_comp]

variable {e} {c : 𝟙_ C ⟶ A ⊗ B}

/-- Two pairs, one inside the other, become separate by the exchange. -/
theorem doubleCoev_exchangePlus :
    doubleCoev c ≫ exchangePlus A B = (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c) := by
  have h : ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ≫ exchangeOuter A B =
      (λ_ A).inv ≫ c ▷ A := by
    have k : (λ_ A).inv ≫ c ▷ A ≫ exchangeOuter A B =
        (ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv := by
      simp only [exchangeOuter, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]
    rw [← k]
    simp only [Category.assoc, exchangeOuter_exchangeOuter, Category.comp_id]
  simp only [doubleCoev, exchangePlus, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Category.assoc, ← Category.assoc (ρ_ A).inv,
    ← Category.assoc, h]
  simp only [MonoidalCategory.tensorHom_def']
  monoidal

section Zigzag

variable (hz : IsZigzag e c)

include hz in
/-- An endomorphism of the first letter has a mate on the second, at both elbows. -/
theorem exists_mate (x : A ⟶ A) :
    ∃ y : B ⟶ B, c ≫ x ▷ B = c ≫ A ◁ y ∧ x ▷ B ≫ e = A ◁ y ≫ e := by
  obtain ⟨y, hy⟩ := exists_eq_coev hz (c ≫ x ▷ B)
  exact ⟨y, hy, ev_eq_of_coev_eq hz hy⟩

include hz in
/-- The second pair of two inserted ones removed leaves the first with the twists of both. -/
theorem doubleCoev_removeSnd (x : A ⟶ A) :
    doubleCoev c ≫ (A ⊗ B) ◁ (x ▷ B ≫ e) ≫ (ρ_ (A ⊗ B)).hom = c ≫ x ▷ B := by
  obtain ⟨y, hy, hy'⟩ := exists_mate hz x
  rw [hy', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have k : doubleCoev c ≫ (A ⊗ B) ◁ A ◁ y =
      (c ≫ A ◁ y) ≫ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ▷ B ≫
        (α_ (A ⊗ B) A B).hom := by
    simp only [doubleCoev, Category.assoc, ← associator_naturality_right]
    rw [← whisker_exchange_assoc]
  rw [reassoc_of% k, ← reassoc_of% hy]
  have h₀ := hz.doubleCoev_evaluation
  simp only [doubleCoev, Category.assoc] at h₀ ⊢
  have hx : x ▷ B ≫ ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ▷ B =
      ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ▷ B ≫ x ▷ B ▷ A ▷ B := by
    simp only [← comp_whiskerRight]
    congr 1
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% hx, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, reassoc_of% h₀, Iso.inv_hom_id_assoc]

include hz in
/-- The first pair of two inserted ones removed leaves the second. -/
theorem doubleCoev_removeFst :
    doubleCoev c ≫ e ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom = c := by
  calc _ = c ≫ (((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv ≫ e ▷ A ≫
        (λ_ A).hom)) ▷ B := by
        simp only [doubleCoev, Category.assoc]
        monoidal
    _ = _ := by rw [hz.fst, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- An endomorphism of the outer first letter of two inserted pairs is one of their last
letter. -/
theorem doubleCoev_outer (x : A ⟶ A) (y : B ⟶ B) (hy : c ≫ x ▷ B = c ≫ A ◁ y) :
    doubleCoev c ≫ x ▷ B ▷ (A ⊗ B) = doubleCoev c ≫ (A ⊗ B) ◁ A ◁ y := by
  simp only [doubleCoev, Category.assoc, ← associator_naturality_right,
    ← associator_naturality_left]
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc]
  have hx : ((ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv) ≫ x ▷ B ▷ A =
      x ≫ (ρ_ A).inv ≫ A ◁ (c ≫ (β_ A B).hom) ≫ (α_ A B A).inv := by
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  rw [← reassoc_of% hy, ← comp_whiskerRight_assoc, ← hx]

include hz in
/-- The snake on the second letter through a turned evaluation. -/
theorem snake_second :
    (ρ_ B).inv ≫ B ◁ c ≫ (α_ B A B).inv ≫ ((β_ B A).hom ≫ e) ▷ B ≫ (λ_ B).hom = 𝟙 B := by
  let : ExactPairing B A := hz.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  have hη : η_ A B = c := by
    change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
    simp
  have hε : ε_ A B = (β_ B A).hom ≫ e := rfl
  have h := ExactPairing.coevaluation_evaluation (X := A) (Y := B)
  rw [hη, hε] at h
  rw [← cancel_epi (ρ_ B).hom, ← cancel_mono (λ_ B).inv]
  simpa using h

include hz in
/-- The snake on the first letter through a turned evaluation. -/
theorem snake_first :
    (λ_ A).inv ≫ c ▷ A ≫ (α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom = 𝟙 A := by
  let : ExactPairing B A := hz.exactPairing
  let : ExactPairing A B := BraidedCategory.exactPairing_swap B A
  have hη : η_ A B = c := by
    change (c ≫ (β_ A B).hom) ≫ (β_ A B).inv = c
    simp
  have hε : ε_ A B = (β_ B A).hom ≫ e := rfl
  have h := ExactPairing.evaluation_coevaluation (X := A) (Y := B)
  rw [hη, hε] at h
  rw [← cancel_epi (λ_ A).hom, ← cancel_mono (ρ_ A).inv]
  simpa using h

include hz in
/-- A pair inserted before the crossed removal, on the second place, joins the endomorphisms. -/
theorem insertSnd_crossed (g f : A ⟶ A) :
    (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ c ≫ crossed e g f = (g ≫ f) ▷ B ≫ e := by
  obtain ⟨y, hy, hy'⟩ := exists_mate hz f
  calc _ = g ▷ B ≫ (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ (c ≫ f ▷ B) ≫ crossed e (𝟙 A) (𝟙 A) := by
        rw [crossed_eq_comp, MonoidalCategory.tensorHom_def', Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc]
    _ = g ▷ B ≫ A ◁ ((ρ_ B).inv ≫ B ◁ c ≫ (α_ B A B).inv ≫ ((β_ B A).hom ≫ e) ▷ B ≫
          (λ_ B).hom) ≫ A ◁ y ≫ e := by
        rw [hy, crossed]
        simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        monoidal
    _ = _ := by
        rw [snake_second hz, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← hy',
          comp_whiskerRight_assoc]

include hz in
/-- A twisted pair inserted before the crossed removal, on the first place, joins the
endomorphisms. -/
theorem insertFst_crossed (x g f : A ⟶ A) :
    (λ_ (A ⊗ B)).inv ≫ (c ≫ x ▷ B) ▷ (A ⊗ B) ≫ crossed e g f = (f ≫ x ≫ g) ▷ B ≫ e := by
  calc _ = f ▷ B ≫ ((λ_ A).inv ≫ c ▷ A ≫ (α_ A B A).hom ≫
        A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ▷ B ≫ (x ≫ g) ▷ B ≫ e := by
        rw [crossed_eq_comp e g f, MonoidalCategory.tensorHom_def, Category.assoc,
          ← comp_whiskerRight_assoc, Category.assoc, ← comp_whiskerRight,
          ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, comp_whiskerRight c,
          Category.assoc, show (x ≫ g) ▷ B ▷ (A ⊗ B) ≫ crossed e (𝟙 A) (𝟙 A) =
            crossed e (x ≫ g) (𝟙 A) by
              rw [crossed_eq_comp e (x ≫ g), MonoidalCategory.tensorHom_def,
                MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
                Category.comp_id]]
        rw [crossed]
        monoidal
    _ = _ := by
        rw [snake_first hz, MonoidalCategory.id_whiskerRight, Category.id_comp]
        simp

/-! ### The four contexts -/

include hz in
/-- The state of a saddle below the exchange, before the other. -/
theorem lower_state (h g : A ⟶ A) :
    doubleCoev c ≫ (A ⊗ B) ◁ h ▷ B ≫ (A ⊗ B) ◁ (g ▷ B ≫ e) ≫ (ρ_ (A ⊗ B)).hom =
      c ≫ (h ≫ g) ▷ B := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc]
  exact doubleCoev_removeSnd hz _

/-- Above the exchange two inserted pairs are separate. -/
theorem upper_separate (h : A ⟶ A) :
    doubleCoev c ≫ (A ⊗ B) ◁ h ▷ B ≫ exchangePlus A B =
      (λ_ (𝟙_ C)).inv ≫ (c ≫ h ▷ B ⊗ₘ c) := by
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_whiskerRight,
    exchangePlus_naturality, reassoc_of% doubleCoev_exchangePlus (c := c),
    tensorHom_comp_tensorHom, MonoidalCategory.id_whiskerRight, Category.comp_id]

include hz in
/-- A saddle above the exchange after the lower one is crossed. -/
theorem upper_crossed (h r g f : A ⟶ A) :
    ∃ m : A ⊗ B ⟶ A ⊗ B,
      doubleCoev c ≫ (A ⊗ B) ◁ h ▷ B ≫ (e ≫ c ≫ r ▷ B) ▷ (A ⊗ B) ≫ exchangePlus A B =
          doubleCoev c ≫ (A ⊗ B) ◁ m ∧
        (A ⊗ B) ◁ m ≫ crossed e g f = crossed e (g ≫ h) (r ≫ f) := by
  obtain ⟨y, hy, hy'⟩ := exists_mate hz h
  refine ⟨r ▷ B ≫ A ◁ y, ?_, ?_⟩
  · have hl : doubleCoev c ≫ (A ⊗ B) ◁ h ▷ B ≫ (e ≫ c ≫ r ▷ B) ▷ (A ⊗ B) =
        (λ_ (𝟙_ C)).inv ≫ (c ≫ r ▷ B ⊗ₘ c ≫ h ▷ B) := by
      calc _ = (doubleCoev c ≫ e ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom) ≫ h ▷ B ≫
            (λ_ (A ⊗ B)).inv ≫ (c ≫ r ▷ B) ▷ (A ⊗ B) := by
            rw [comp_whiskerRight e, whisker_exchange_assoc]
            monoidal
        _ = _ := by
            rw [doubleCoev_removeFst hz, MonoidalCategory.tensorHom_def']
            monoidal
    rw [reassoc_of% hl, ← tensorHom_comp_tensorHom_assoc, exchangePlus_naturality,
      ← reassoc_of% doubleCoev_exchangePlus (c := c), reassoc_of% exchangePlus_exchangePlus,
      MonoidalCategory.tensorHom_def, reassoc_of% doubleCoev_outer h y hy,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
  · calc _ = (α_ (A ⊗ B) A B).inv ≫ ((A ⊗ B) ◁ (r ≫ f) ≫
          ((α_ A B A).hom ≫ A ◁ ((β_ B A).hom ≫ e) ≫ (ρ_ A).hom) ≫ g) ▷ B ≫ A ◁ y ≫ e := by
          simp only [crossed, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
            whisker_exchange_assoc, comp_whiskerRight]
      _ = _ := by
          rw [← hy', crossed]
          simp

include hz in
/-- A saddle below the exchange after the upper one is crossed. -/
theorem lower_crossed (h r g f : A ⟶ A) :
    (A ⊗ B) ◁ h ▷ B ≫ exchangePlus A B ≫ (e ≫ c ≫ r ▷ B) ▷ (A ⊗ B) ≫ crossed e g f =
      crossed e (f ≫ r ≫ g) h := by
  calc _ = (A ⊗ B) ◁ h ▷ B ≫ exchangePlus A B ≫ e ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom ≫
        ((λ_ (A ⊗ B)).inv ≫ (c ≫ r ▷ B) ▷ (A ⊗ B) ≫ crossed e g f) := by simp
    _ = (A ⊗ B) ◁ h ▷ B ≫ exchangePlus A B ≫
        (𝟙 A ▷ B ≫ e ⊗ₘ (f ≫ r ≫ g) ▷ B ≫ e) ≫ (λ_ (𝟙_ C)).hom := by
        rw [insertFst_crossed hz]
        simp [MonoidalCategory.tensorHom_def]
    _ = _ := by
        rw [← crossed_eq_exchangePlus, crossed_eq_comp e (f ≫ r ≫ g) h,
          crossed_eq_comp e (f ≫ r ≫ g) (𝟙 A), ← MonoidalCategory.id_tensorHom,
          tensorHom_comp_tensorHom_assoc]
        simp

end Zigzag

end CobordismLow.TwistedComposites

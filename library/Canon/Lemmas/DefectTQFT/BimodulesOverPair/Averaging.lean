/-
Averaging two commuting actions of a commutative Δ-separable Frobenius algebra.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Averaging two actions

Let `A` be a Frobenius algebra with `Δ ≫ μ = 𝟙` and let two actions of `A` on an object `X`
commute.  Acting by the two legs of the copairing `η ≫ Δ` gives an endomorphism of `X` after
which the two actions agree and which fixes every morphism out of `X` after which they agree: it
is the projection onto the coequalizer of the two actions.

* `DefectTQFT.averageLeft`, `DefectTQFT.averageRight`: this endomorphism, for actions from the
  left and from the right.
* `DefectTQFT.averageLeft_balanced`, `DefectTQFT.averageLeft_comp`: the two properties.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A : C} [FrobeniusObj A]

/-- Multiplying the first leg of the copairing from the left gives the comultiplication. -/
theorem copairing_mul_left :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = Δ[A] := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul',
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- Multiplying the second leg of the copairing from the right gives the comultiplication. -/
theorem copairing_mul_right :
    (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A] := by
  rw [comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul, MonObj.one_mul_assoc,
    Iso.inv_hom_id_assoc]

/-- The composite `x ↦ a' ·₁ (a'' ·₂ x)` for the copairing `a' ⊗ a''` of `A` and two actions of
`A` from the left. -/
def averageLeft {X : C} (l₁ l₂ : A ⊗ X ⟶ X) : X ⟶ X :=
  (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁

/-- The composite `x ↦ (x ·₁ a') ·₂ a''` for two actions of `A` from the right. -/
def averageRight {X : C} (r₁ r₂ : X ⊗ A ⟶ X) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A)

include hA in
/-- The copairing multiplies to the unit. -/
theorem copairing_mul : (η[A] ≫ Δ[A]) ≫ μ[A] = η[A] := by
  rw [Category.assoc, hA, Category.comp_id]

section Left

variable {X : C} {l₁ l₂ : A ⊗ X ⟶ X} (one₂ : η[A] ▷ X ≫ l₂ = (λ_ X).hom)
  (mul₂ : μ[A] ▷ X ≫ l₂ = (α_ A A X).hom ≫ A ◁ l₂ ≫ l₂)

include hA one₂ mul₂ in
/-- Averaging fixes a morphism after which the actions agree. -/
theorem averageLeft_comp {Z : C} (h : X ⟶ Z) (hh : l₁ ≫ h = l₂ ≫ h) :
    averageLeft l₁ l₂ ≫ h = h := by
  simp only [averageLeft, Category.assoc]
  rw [hh, ← reassoc_of% mul₂, ← comp_whiskerRight_assoc, copairing_mul hA, reassoc_of% one₂,
    Iso.inv_hom_id_assoc]

include hA one₂ mul₂ in
/-- Averaging, whiskered, fixes a morphism after which the whiskered actions agree. -/
theorem averageLeft_whiskerRight_comp {L Z : C} (h : X ⊗ L ⟶ Z)
    (hh : l₁ ▷ L ≫ h = l₂ ▷ L ≫ h) : averageLeft l₁ l₂ ▷ L ≫ h = h := by
  simp only [averageLeft, comp_whiskerRight, Category.assoc]
  rw [hh]
  have e : ((λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₂) = 𝟙 X := by
    rw [← mul₂, ← comp_whiskerRight_assoc, copairing_mul hA, one₂, Iso.inv_hom_id]
  have e' := congrArg (fun t => t ▷ L ≫ h) e
  simpa only [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp] using e'

include hA one₂ mul₂ in
/-- Averaging, whiskered from the left, fixes a morphism after which the whiskered actions
agree. -/
theorem averageLeft_whiskerLeft_comp {L Z : C} (h : L ⊗ X ⟶ Z)
    (hh : L ◁ l₁ ≫ h = L ◁ l₂ ≫ h) : L ◁ averageLeft l₁ l₂ ≫ h = h := by
  simp only [averageLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hh]
  have e : ((λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₂) = 𝟙 X := by
    rw [← mul₂, ← comp_whiskerRight_assoc, copairing_mul hA, one₂, Iso.inv_hom_id]
  have e' := congrArg (fun t => L ◁ t ≫ h) e
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] using e'

include mul₂ in
/-- Acting by the second action before averaging gives the comultiplication. -/
theorem second_comp_averageLeft :
    l₂ ≫ averageLeft l₁ l₂ = Δ[A] ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁ := by
  conv_rhs => rw [← copairing_mul_right (A := A)]
  simp only [averageLeft, comp_whiskerRight, whisker_assoc, Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc A (μ[A] ▷ X), mul₂,
    leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- Acting by the first action after averaging gives the comultiplication. -/
theorem averageLeft_comp_first
    (mul₁ : μ[A] ▷ X ≫ l₁ = (α_ A A X).hom ≫ A ◁ l₁ ≫ l₁) :
    A ◁ averageLeft l₁ l₂ ≫ l₁ = Δ[A] ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁ := by
  have h' : A ◁ l₁ ≫ l₁ = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l₁ := by rw [mul₁, Iso.inv_hom_id_assoc]
  conv_rhs => rw [← copairing_mul_left (A := A)]
  simp only [averageLeft, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, whisker_assoc,
    Category.assoc]
  rw [h', associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

variable [BraidedCategory C] [IsCommMonObj A]

/-- For a commutative algebra the copairing may be multiplied on either side. -/
theorem copairing_mul_braiding :
    (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
      μ[A] ▷ A = Δ[A] := by
  have hm : (β_ A A).inv ▷ A ≫ μ[A] ▷ A = μ[A] ▷ A := by
    rw [← comp_whiskerRight, Iso.inv_comp_eq _ |>.2 (IsCommMonObj.mul_comm A).symm]
  have hb := BraidedCategory.braiding_naturality_left (η[A] ≫ Δ[A]) A
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left, Category.assoc] at hb
  have hb' : (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv =
      (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).inv ▷ A := by
    simp only [← Category.assoc]
    rw [← cancel_mono ((β_ A A).hom ▷ A ≫ (α_ A A A).hom)]
    simp only [Category.assoc] at hb ⊢
    rw [hb]
    simp
  calc _ = (λ_ A).inv ≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫
        (α_ A A A).inv) ≫ μ[A] ▷ A := by simp only [Category.assoc]
    _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      rw [hb']; simp only [Category.assoc]; rw [hm, Iso.inv_hom_id_assoc]
    _ = Δ[A] := copairing_mul_left

/-- Acting by the first action before averaging gives the comultiplication, when the actions
commute. -/
theorem first_comp_averageLeft
    (mul₁ : μ[A] ▷ X ≫ l₁ = (α_ A A X).hom ≫ A ◁ l₁ ≫ l₁)
    (comm : A ◁ l₁ ≫ l₂ = (α_ A A X).inv ≫ (β_ A A).hom ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁) :
    l₁ ≫ averageLeft l₁ l₂ = Δ[A] ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁ := by
  have h' : A ◁ l₁ ≫ l₁ = (α_ A A X).inv ≫ μ[A] ▷ X ≫ l₁ := by rw [mul₁, Iso.inv_hom_id_assoc]
  conv_rhs => rw [← copairing_mul_braiding (A := A)]
  simp only [averageLeft, comp_whiskerRight, whisker_assoc, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (A ◁ l₁), comm]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h', associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

/-- After averaging two commuting actions agree. -/
theorem averageLeft_balanced
    (mul₂ : μ[A] ▷ X ≫ l₂ = (α_ A A X).hom ≫ A ◁ l₂ ≫ l₂)
    (mul₁ : μ[A] ▷ X ≫ l₁ = (α_ A A X).hom ≫ A ◁ l₁ ≫ l₁)
    (comm : A ◁ l₁ ≫ l₂ = (α_ A A X).inv ≫ (β_ A A).hom ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₂ ≫ l₁) :
    l₁ ≫ averageLeft l₁ l₂ = l₂ ≫ averageLeft l₁ l₂ :=
  (first_comp_averageLeft mul₁ comm).trans (second_comp_averageLeft mul₂).symm

end Left

section Right

variable {X : C} {r₁ r₂ : X ⊗ A ⟶ X} (one₁ : X ◁ η[A] ≫ r₁ = (ρ_ X).hom)
  (mul₁ : X ◁ μ[A] ≫ r₁ = (α_ X A A).inv ≫ r₁ ▷ A ≫ r₁)

include hA one₁ mul₁ in
/-- Averaging fixes a morphism after which the actions agree. -/
theorem averageRight_comp {Z : C} (h : X ⟶ Z) (hh : r₁ ≫ h = r₂ ≫ h) :
    averageRight r₁ r₂ ≫ h = h := by
  simp only [averageRight, Category.assoc]
  rw [← hh, ← reassoc_of% mul₁, ← whiskerLeft_comp_assoc, copairing_mul hA, reassoc_of% one₁,
    Iso.inv_hom_id_assoc]

include hA one₁ mul₁ in
/-- Averaging, whiskered, fixes a morphism after which the whiskered actions agree. -/
theorem averageRight_whiskerRight_comp {L Z : C} (h : X ⊗ L ⟶ Z)
    (hh : r₁ ▷ L ≫ h = r₂ ▷ L ≫ h) : averageRight r₁ r₂ ▷ L ≫ h = h := by
  simp only [averageRight, comp_whiskerRight, Category.assoc]
  rw [← hh]
  have e : ((ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₁) = 𝟙 X := by
    rw [← mul₁, ← whiskerLeft_comp_assoc, copairing_mul hA, one₁, Iso.inv_hom_id]
  have e' := congrArg (fun t => t ▷ L ≫ h) e
  simpa only [comp_whiskerRight, Category.assoc, id_whiskerRight, Category.id_comp] using e'

include hA one₁ mul₁ in
/-- Averaging, whiskered from the left, fixes a morphism after which the whiskered actions
agree. -/
theorem averageRight_whiskerLeft_comp {L Z : C} (h : L ⊗ X ⟶ Z)
    (hh : L ◁ r₁ ≫ h = L ◁ r₂ ≫ h) : L ◁ averageRight r₁ r₂ ≫ h = h := by
  simp only [averageRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← hh]
  have e : ((ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₁) = 𝟙 X := by
    rw [← mul₁, ← whiskerLeft_comp_assoc, copairing_mul hA, one₁, Iso.inv_hom_id]
  have e' := congrArg (fun t => L ◁ t ≫ h) e
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] using e'

include mul₁ in
/-- Acting by the first action before averaging gives the comultiplication. -/
theorem first_comp_averageRight :
    r₁ ≫ averageRight r₁ r₂ = X ◁ Δ[A] ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂ := by
  have h' : r₁ ▷ A ≫ r₁ = (α_ X A A).hom ≫ X ◁ μ[A] ≫ r₁ := by rw [mul₁, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← copairing_mul_left (A := A)]
  simp only [averageRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (r₁ ▷ A), h']
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- Acting by the second action after averaging gives the comultiplication. -/
theorem averageRight_comp_second
    (mul₂ : X ◁ μ[A] ≫ r₂ = (α_ X A A).inv ≫ r₂ ▷ A ≫ r₂) :
    averageRight r₁ r₂ ▷ A ≫ r₂ = X ◁ Δ[A] ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂ := by
  have h' : r₂ ▷ A ≫ r₂ = (α_ X A A).hom ≫ X ◁ μ[A] ≫ r₂ := by rw [mul₂, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← copairing_mul_right (A := A)]
  simp only [averageRight, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h', associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

variable [BraidedCategory C] [IsCommMonObj A]

/-- For a commutative algebra the copairing may be multiplied on either side. -/
theorem mul_braiding_copairing :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
      A ◁ μ[A] = Δ[A] := by
  have hm : A ◁ (β_ A A).inv ≫ A ◁ μ[A] = A ◁ μ[A] := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_comp_eq _ |>.2 (IsCommMonObj.mul_comm A).symm]
  have hb := BraidedCategory.braiding_naturality_right A (η[A] ≫ Δ[A])
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right, Category.assoc] at hb
  have hb' : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv := by
    simp only [← Category.assoc]
    rw [← cancel_mono (A ◁ (β_ A A).hom ≫ (α_ A A A).inv)]
    simp only [Category.assoc] at hb ⊢
    rw [hb]
    simp
  calc _ = (ρ_ A).inv ≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
        (α_ A A A).hom) ≫ A ◁ μ[A] := by simp only [Category.assoc]
    _ = (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
      rw [hb']; simp only [Category.assoc]; rw [hm, Iso.inv_hom_id_assoc]
    _ = Δ[A] := copairing_mul_right

/-- Acting by the second action before averaging gives the comultiplication, when the actions
commute. -/
theorem second_comp_averageRight
    (mul₂ : X ◁ μ[A] ≫ r₂ = (α_ X A A).inv ≫ r₂ ▷ A ≫ r₂)
    (comm : r₂ ▷ A ≫ r₁ = (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂) :
    r₂ ≫ averageRight r₁ r₂ = X ◁ Δ[A] ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂ := by
  have h' : r₂ ▷ A ≫ r₂ = (α_ X A A).hom ≫ X ◁ μ[A] ≫ r₂ := by rw [mul₂, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← mul_braiding_copairing (A := A)]
  simp only [averageRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (r₂ ▷ A), comm]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h', associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

/-- After averaging two commuting actions agree. -/
theorem averageRight_balanced
    (mul₁ : X ◁ μ[A] ≫ r₁ = (α_ X A A).inv ≫ r₁ ▷ A ≫ r₁)
    (mul₂ : X ◁ μ[A] ≫ r₂ = (α_ X A A).inv ≫ r₂ ▷ A ≫ r₂)
    (comm : r₂ ▷ A ≫ r₁ = (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂) :
    r₁ ≫ averageRight r₁ r₂ = r₂ ≫ averageRight r₁ r₂ :=
  (first_comp_averageRight mul₁).trans (second_comp_averageRight mul₂ comm).symm

end Right

section Commuting

variable {B X : C}

/-- Averaging from the left commutes with an action from the right that commutes with both
actions. -/
theorem averageLeft_act {l₁ l₂ : A ⊗ X ⟶ X} {r : X ⊗ B ⟶ X}
    (h₁ : l₁ ▷ B ≫ r = (α_ A X B).hom ≫ A ◁ r ≫ l₁)
    (h₂ : l₂ ▷ B ≫ r = (α_ A X B).hom ≫ A ◁ r ≫ l₂) :
    averageLeft l₁ l₂ ▷ B ≫ r = r ≫ averageLeft l₁ l₂ := by
  have h₂' : A ◁ r ≫ l₂ = (α_ A X B).inv ≫ l₂ ▷ B ≫ r := by rw [h₂, Iso.inv_hom_id_assoc]
  simp only [averageLeft, comp_whiskerRight, Category.assoc]
  rw [h₁, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc A (l₂ ▷ B), h₂,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]
  monoidal

/-- Averaging from the right commutes with an action from the left that commutes with both
actions. -/
theorem act_averageRight {S : C} {l : S ⊗ X ⟶ X} {r₁ r₂ : X ⊗ A ⟶ X}
    (h₁ : l ▷ A ≫ r₁ = (α_ S X A).hom ≫ S ◁ r₁ ≫ l)
    (h₂ : l ▷ A ≫ r₂ = (α_ S X A).hom ≫ S ◁ r₂ ≫ l) :
    S ◁ averageRight r₁ r₂ ≫ l = l ≫ averageRight r₁ r₂ := by
  have h₁' : S ◁ r₁ ≫ l = (α_ S X A).inv ≫ l ▷ A ≫ r₁ := by rw [h₁, Iso.inv_hom_id_assoc]
  have h₂' : S ◁ r₂ ≫ l = (α_ S X A).inv ≫ l ▷ A ≫ r₂ := by rw [h₂, Iso.inv_hom_id_assoc]
  simp only [averageRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h₂', associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (S ◁ r₁), h₁',
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
  monoidal

end Commuting

end DefectTQFT

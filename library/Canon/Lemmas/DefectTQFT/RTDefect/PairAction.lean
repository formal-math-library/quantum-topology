import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Two commuting actions and the regular action of two algebras

In a braided category two actions that commute through the braiding form an action of the tensor
product of the two multiplications, and two algebras `A` and `B` act in this way on `A ⊗ B`.
They commute through the other braiding only if the double braiding of `A` and `B` is trivial.

* `DefectTQFT.RTDefect.tensor_action`, `DefectTQFT.RTDefect.comm_of_tensor_action`.
* `DefectTQFT.RTDefect.regular_comm`, `DefectTQFT.RTDefect.monodromy_eq_id_of_regular`.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace DefectTQFT.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The action of the tensor product of two algebras given by two actions. -/
def jointAct {X Y M : B} (aX : X ⊗ M ⟶ M) (aY : Y ⊗ M ⟶ M) : (X ⊗ Y) ⊗ M ⟶ M :=
  (α_ X Y M).hom ≫ X ◁ aY ≫ aX

/-- Actions that commute through the braiding act together as the tensor product. -/
theorem tensor_action {X Y M : B} (mX : X ⊗ X ⟶ X) (mY : Y ⊗ Y ⟶ Y) (aX : X ⊗ M ⟶ M)
    (aY : Y ⊗ M ⟶ M) (hX : mX ▷ M ≫ aX = (α_ X X M).hom ≫ X ◁ aX ≫ aX)
    (hY : mY ▷ M ≫ aY = (α_ Y Y M).hom ≫ Y ◁ aY ≫ aY)
    (hc : Y ◁ aX ≫ aY = (α_ Y X M).inv ≫ (β_ Y X).hom ▷ M ≫ (α_ X Y M).hom ≫ X ◁ aY ≫ aX) :
    (tensorμ X Y X Y ≫ (mX ⊗ₘ mY)) ▷ M ≫ jointAct aX aY =
      (α_ (X ⊗ Y) (X ⊗ Y) M).hom ≫ (X ⊗ Y) ◁ jointAct aX aY ≫ jointAct aX aY := by
  simp only [jointAct]
  calc _ = tensorμ X Y X Y ▷ M ⊗≫ (mX ▷ ((Y ⊗ Y) ⊗ M) ≫ X ◁ (mY ▷ M ≫ aY)) ≫ aX := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = tensorμ X Y X Y ▷ M ⊗≫ (X ⊗ X) ◁ (mY ▷ M ≫ aY) ⊗≫ (mX ▷ M ≫ aX) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((β_ Y X).hom ▷ (Y ⊗ M) ≫ (X ⊗ Y) ◁ aY) ⊗≫ (X ◁ (X ◁ aY ≫ aX) ≫ aX) ⊗≫
          𝟙 _ := by
        rw [hX, hY, tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ aY ⊗≫ ((α_ Y X M).inv ≫ (β_ Y X).hom ▷ M ≫ (α_ X Y M).hom ≫
          X ◁ aY ≫ aX)) ≫ aX := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← hc]; monoidal

/-- An action of the tensor product makes the two actions commute through the braiding. -/
theorem comm_of_tensor_action {X Y M : B} (mX : X ⊗ X ⟶ X) (mY : Y ⊗ Y ⟶ Y) (eX : 𝟙_ B ⟶ X)
    (eY : 𝟙_ B ⟶ Y) (aX : X ⊗ M ⟶ M) (aY : Y ⊗ M ⟶ M) (hX : eX ▷ M ≫ aX = (λ_ M).hom)
    (hY : eY ▷ M ≫ aY = (λ_ M).hom) (mX1 : eX ▷ X ≫ mX = (λ_ X).hom)
    (mY1 : Y ◁ eY ≫ mY = (ρ_ Y).hom)
    (h : (tensorμ X Y X Y ≫ (mX ⊗ₘ mY)) ▷ M ≫ jointAct aX aY =
      (α_ (X ⊗ Y) (X ⊗ Y) M).hom ≫ (X ⊗ Y) ◁ jointAct aX aY ≫ jointAct aX aY) :
    Y ◁ aX ≫ aY = (α_ Y X M).inv ≫ (β_ Y X).hom ▷ M ≫ (α_ X Y M).hom ≫ X ◁ aY ≫ aX := by
  let φ : Y ⊗ X ⟶ (X ⊗ Y) ⊗ (X ⊗ Y) :=
    ((λ_ Y).inv ≫ eX ▷ Y) ⊗ₘ ((ρ_ X).inv ≫ X ◁ eY)
  have hφ : φ ≫ tensorμ X Y X Y ≫ (mX ⊗ₘ mY) = (β_ Y X).hom := by
    calc _ = 𝟙 _ ⊗≫ eX ▷ (Y ⊗ X) ⊗≫ X ◁ ((Y ⊗ X) ◁ eY ≫ (β_ Y X).hom ▷ Y) ⊗≫
          (mX ⊗ₘ mY) := by
          simp only [φ, MonoidalCategory.tensorHom_def, tensorμ]
          monoidal
      _ = 𝟙 _ ⊗≫ (eX ▷ (Y ⊗ X) ≫ X ◁ (β_ Y X).hom) ⊗≫ (X ⊗ X ⊗ Y) ◁ eY ⊗≫
          (mX ⊗ₘ mY) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ B ◁ (β_ Y X).hom ⊗≫ ((eX ▷ X ≫ mX) ⊗ₘ (Y ◁ eY ≫ mY)) := by
          rw [← whisker_exchange, ← tensorHom_comp_tensorHom]
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
      _ = _ := by rw [mX1, mY1, MonoidalCategory.tensorHom_def]; monoidal
  have h' := congrArg (φ ▷ M ≫ ·) h
  rw [← comp_whiskerRight_assoc, hφ] at h'
  symm
  rw [Iso.inv_comp_eq]
  refine (show _ = (β_ Y X).hom ▷ M ≫ jointAct aX aY from rfl).trans (h'.trans ?_)
  simp only [φ, jointAct, MonoidalCategory.tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ eX ▷ ((Y ⊗ X) ⊗ M) ⊗≫
        X ◁ (Y ◁ (X ◁ (eY ▷ M ≫ aY) ≫ aX) ≫ aY) ≫ aX := by monoidal
    _ = 𝟙 _ ⊗≫ (eX ▷ ((Y ⊗ X) ⊗ M) ≫ X ◁ ((α_ Y X M).hom ≫ Y ◁ aX ≫ aY)) ≫ aX := by
        rw [hY]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ Y X M).hom ≫ Y ◁ aX ≫ aY) ⊗≫ (eX ▷ M ≫ aX) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hX]; monoidal

/-- The action of the first algebra on `A ⊗ C`. -/
def regularFst (A C : B) [MonObj A] : A ⊗ (A ⊗ C) ⟶ A ⊗ C :=
  (α_ A A C).inv ≫ μ[A] ▷ C

/-- The action of the second algebra on `A ⊗ C`, moving it past `A` by the braiding. -/
def regularSnd (A C : B) [MonObj C] : C ⊗ (A ⊗ C) ⟶ A ⊗ C :=
  (α_ C A C).inv ≫ (β_ C A).hom ▷ C ≫ (α_ A C C).hom ≫ A ◁ μ[C]

variable (A C : B) [MonObj A] [MonObj C]

omit [BraidedCategory B] [MonObj C] in
theorem regularFst_one : η[A] ▷ (A ⊗ C) ≫ regularFst A C = (λ_ (A ⊗ C)).hom := by
  rw [regularFst, associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
  monoidal

omit [BraidedCategory B] [MonObj C] in
theorem regularFst_mul :
    μ[A] ▷ (A ⊗ C) ≫ regularFst A C =
      (α_ A A (A ⊗ C)).hom ≫ A ◁ regularFst A C ≫ regularFst A C := by
  simp only [regularFst]
  calc _ = (α_ (A ⊗ A) A C).inv ≫ (μ[A] ▷ A ≫ μ[A]) ▷ C := by
        rw [associator_inv_naturality_left_assoc, comp_whiskerRight]
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

omit [MonObj A] in
theorem regularSnd_one : η[C] ▷ (A ⊗ C) ≫ regularSnd A C = (λ_ (A ⊗ C)).hom := by
  simp only [regularSnd]
  calc _ = 𝟙 _ ⊗≫ (η[C] ▷ A ≫ (β_ C A).hom) ▷ C ⊗≫ A ◁ μ[C] := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η[C] ▷ C ≫ μ[C]) := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]; monoidal
    _ = _ := by rw [MonObj.one_mul]; monoidal

omit [MonObj A] in
theorem regularSnd_mul :
    μ[C] ▷ (A ⊗ C) ≫ regularSnd A C =
      (α_ C C (A ⊗ C)).hom ≫ C ◁ regularSnd A C ≫ regularSnd A C := by
  simp only [regularSnd]
  calc _ = 𝟙 _ ⊗≫ (μ[C] ▷ A ≫ (β_ C A).hom) ▷ C ⊗≫ A ◁ μ[C] := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ (C ⊗ C) A).hom ▷ C ⊗≫ A ◁ (μ[C] ▷ C ≫ μ[C]) := by
        rw [BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ C ◁ (β_ C A).hom ▷ C ⊗≫
          ((β_ C A).hom ▷ (C ⊗ C) ≫ (A ⊗ C) ◁ μ[C]) ⊗≫ A ◁ μ[C] := by
        rw [MonObj.mul_assoc, BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The second action commutes with the first through the braiding. -/
theorem regular_comm :
    C ◁ regularFst A C ≫ regularSnd A C = (α_ C A (A ⊗ C)).inv ≫ (β_ C A).hom ▷ (A ⊗ C) ≫
      (α_ A C (A ⊗ C)).hom ≫ A ◁ regularSnd A C ≫ regularFst A C := by
  simp only [regularFst, regularSnd]
  calc _ = 𝟙 _ ⊗≫ (C ◁ μ[A] ≫ (β_ C A).hom) ▷ C ⊗≫ A ◁ μ[C] := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ C A).hom ▷ A ▷ C ⊗≫ A ◁ (β_ C A).hom ▷ C ⊗≫
          (μ[A] ▷ (C ⊗ C) ≫ A ◁ μ[C]) := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- If the first commutes with the second through the braiding, the double braiding is trivial. -/
theorem monodromy_eq_id_of_regular
    (h : A ◁ regularSnd A C ≫ regularFst A C = (α_ A C (A ⊗ C)).inv ≫
      (β_ A C).hom ▷ (A ⊗ C) ≫ (α_ C A (A ⊗ C)).hom ≫ C ◁ regularFst A C ≫ regularSnd A C) :
    (β_ A C).hom ≫ (β_ C A).hom = 𝟙 (A ⊗ C) := by
  let u : 𝟙_ B ⟶ A ⊗ C := (λ_ (𝟙_ B)).inv ≫ (η[A] ⊗ₘ η[C])
  have hA : A ◁ u ≫ regularFst A C = (ρ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[C] := by
    simp only [u, regularFst, MonoidalCategory.tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ A ◁ η[A] ▷ 𝟙_ B ⊗≫ ((A ⊗ A) ◁ η[C] ≫ μ[A] ▷ C) := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ⊗≫ A ◁ η[C] := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  have hC : C ◁ u ≫ regularSnd A C = (ρ_ C).hom ≫ (λ_ C).inv ≫ η[A] ▷ C := by
    simp only [u, regularSnd, MonoidalCategory.tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ C ◁ η[A] ▷ 𝟙_ B ⊗≫ ((C ⊗ A) ◁ η[C] ≫ (β_ C A).hom ▷ C) ⊗≫ A ◁ μ[C] := by
          monoidal
      _ = 𝟙 _ ⊗≫ (C ◁ η[A] ≫ (β_ C A).hom) ⊗≫ A ◁ (C ◁ η[C] ≫ μ[C]) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_right, MonObj.mul_one, braiding_tensorUnit_right]
          monoidal
  have h' := congrArg (A ◁ C ◁ u ≫ ·) h
  have hl : A ◁ C ◁ u ≫ A ◁ regularSnd A C ≫ regularFst A C = A ◁ (ρ_ C).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hC, regularFst]
    calc _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ C := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  have hr : A ◁ C ◁ u ≫ (α_ A C (A ⊗ C)).inv ≫ (β_ A C).hom ▷ (A ⊗ C) ≫
      (α_ C A (A ⊗ C)).hom ≫ C ◁ regularFst A C ≫ regularSnd A C =
      A ◁ (ρ_ C).hom ≫ (β_ A C).hom ≫ (β_ C A).hom := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hA]
    simp only [regularSnd]
    calc _ = 𝟙 _ ⊗≫ (β_ A C).hom ⊗≫ ((C ⊗ A) ◁ η[C] ≫ (β_ C A).hom ▷ C) ⊗≫ A ◁ μ[C] := by
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ A C).hom ⊗≫ (β_ C A).hom ⊗≫ A ◁ (C ◁ η[C] ≫ μ[C]) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  rw [hl, hr] at h'
  exact ((cancel_epi (A ◁ (ρ_ C).hom)).1 (h'.symm.trans (Category.comp_id _).symm))

end DefectTQFT.RTDefect

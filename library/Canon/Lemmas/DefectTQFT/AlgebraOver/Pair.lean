/-
The tensor product of two commutative algebras, both mapped centrally into it.
-/
import Canon.Lemmas.DefectTQFT.AlgebraOver.Central
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DoubleBraiding
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius

/-!
# The tensor product of two algebras over the pair

In the product of `A ⊗ B` used here `A` passes over `B`: the product crosses the middle strands
by the inverse braiding.  Then `A` is central over `A ⊗ B` and `B` under it, and multiplication by
their images is the action on the outer factors.

* `DefectTQFT.pairFrobenius A B`: this Frobenius algebra.
* `DefectTQFT.pairLeft`, `DefectTQFT.pairRight`: the two morphisms into it.
* `DefectTQFT.pairLeft_central`, `DefectTQFT.pairRight_central`: centrality.
* `DefectTQFT.double_braiding_of_pairLeft_central`, `double_braiding_of_pairRight_central`: `A`,
  or `B`, is central on the other side as well only if the two centralize each other.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A B : C)
  [FrobeniusObj A] [FrobeniusObj B]

/-- The Frobenius algebra `A ⊗ B` in which `A` passes over `B`. -/
abbrev pairFrobenius : FrobeniusObj (A ⊗ B) :=
  @tensorFrobenius C _ _ (reverseBraiding C) A B _ _

/-- `A` into `A ⊗ B`. -/
def pairLeft : A ⟶ A ⊗ B :=
  (ρ_ A).inv ≫ A ◁ η[B]

/-- `B` into `A ⊗ B`. -/
def pairRight : B ⟶ A ⊗ B :=
  (λ_ B).inv ≫ η[A] ▷ B

/-- The product of `A ⊗ B` crosses the middle strands by the inverse braiding. -/
theorem pairFrobenius_mul : (pairFrobenius A B).mul =
    ((α_ A B (A ⊗ B)).hom ≫ A ◁ (α_ B A B).inv ≫ A ◁ (β_ A B).inv ▷ B ≫
      A ◁ (α_ A B B).hom ≫ (α_ A A (B ⊗ B)).inv) ≫ (μ[A] ⊗ₘ μ[B]) :=
  rfl

/-- Its underlying algebra; Mathlib's algebra `A ⊗ B` has `B` passing over `A` instead. -/
abbrev pairMon : MonObj (A ⊗ B) :=
  (pairFrobenius A B).toMonObj

attribute [local instance 2000] pairMon

/-- The unit of `A ⊗ B` is the product of the units. -/
theorem pairFrobenius_one : η[A ⊗ B] = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) :=
  rfl

/-- Multiplying by the image of `A` from the left is multiplying in the first factor. -/
theorem pairLeft_mul :
    pairLeft A B ▷ (A ⊗ B) ≫ μ[A ⊗ B] = (α_ A A B).inv ≫ μ[A] ▷ B := by
  change _ ≫ (pairFrobenius A B).mul = _
  rw [pairFrobenius_mul]
  simp only [pairLeft, comp_whiskerRight, Category.assoc, tensorHom_def']
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    associator_inv_naturality_left, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← whiskerLeft_comp_assoc A (η[B] ▷ A ▷ B), ← comp_whiskerRight,
    braiding_inv_naturality_left, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp_assoc A ((A ◁ η[B]) ▷ B), associator_naturality_middle,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (A ⊗ A), MonObj.one_mul, braiding_inv_tensorUnit_right]
  monoidal

/-- Multiplying by the image of `B` from the right is multiplying in the second factor. -/
theorem mul_pairRight :
    (A ⊗ B) ◁ pairRight A B ≫ μ[A ⊗ B] = (α_ A B B).hom ≫ A ◁ μ[B] := by
  change _ ≫ (pairFrobenius A B).mul = _
  rw [pairFrobenius_mul]
  simp only [pairRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (B ◁ η[A] ▷ B),
    associator_inv_naturality_middle, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← whiskerLeft_comp_assoc A ((B ◁ η[A]) ▷ B), ← comp_whiskerRight,
    braiding_inv_naturality_right, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← whiskerLeft_comp_assoc A (η[A] ▷ B ▷ B), associator_naturality_left,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, MonObj.mul_one, braiding_inv_tensorUnit_left]
  monoidal

/-- Multiplying by the image of `A` from the right moves it over the second factor. -/
theorem mul_pairLeft :
    (A ⊗ B) ◁ pairLeft A B ≫ μ[A ⊗ B] =
      (α_ A B A).hom ≫ A ◁ (β_ A B).inv ≫ (α_ A A B).inv ≫ μ[A] ▷ B := by
  change _ ≫ (pairFrobenius A B).mul = _
  rw [pairFrobenius_mul]
  simp only [pairLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def']
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc A (B ◁ A ◁ η[B]),
    associator_inv_naturality_right, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← whiskerLeft_comp_assoc A ((B ⊗ A) ◁ η[B]), whisker_exchange,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← whiskerLeft_comp_assoc A ((A ⊗ B) ◁ η[B]), associator_naturality_right,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (A ⊗ A), MonObj.mul_one]
  monoidal

/-- Multiplying by the image of `B` from the left moves it under the first factor. -/
theorem pairRight_mul :
    pairRight A B ▷ (A ⊗ B) ≫ μ[A ⊗ B] =
      (α_ B A B).inv ≫ (β_ A B).inv ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] := by
  change _ ≫ (pairFrobenius A B).mul = _
  rw [pairFrobenius_mul]
  simp only [pairRight, comp_whiskerRight, Category.assoc, tensorHom_def]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (η[A] ▷ A), MonObj.one_mul]
  monoidal

/-- The image of `A` is central with `A` over `A ⊗ B`. -/
theorem pairLeft_central [IsCommMonObj A] :
    (β_ A (A ⊗ B)).hom ≫ (A ⊗ B) ◁ pairLeft A B ≫ μ[A ⊗ B] =
      pairLeft A B ▷ (A ⊗ B) ≫ μ[A ⊗ B] := by
  rw [mul_pairLeft, pairLeft_mul, braiding_tensor_right_hom]
  simp [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc,
    IsCommMonObj.mul_comm]

/-- The image of `B` is central with `B` under `A ⊗ B`. -/
theorem pairRight_central [IsCommMonObj B] :
    (β_ (A ⊗ B) B).hom ≫ pairRight A B ▷ (A ⊗ B) ≫ μ[A ⊗ B] =
      (A ⊗ B) ◁ pairRight A B ≫ μ[A ⊗ B] := by
  rw [pairRight_mul, mul_pairRight, braiding_tensor_left_hom]
  simp [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
    IsCommMonObj.mul_comm]

instance isMonHom_pairLeft : IsMonHom (pairLeft A B) where
  one_hom := by
    rw [pairFrobenius_one, pairLeft, rightUnitor_inv_naturality_assoc, tensorHom_def,
      unitors_inv_equal]
  mul_hom := by
    rw [tensorHom_def', Category.assoc, pairLeft_mul, pairLeft]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange,
      rightUnitor_inv_naturality_assoc]
    monoidal

instance isMonHom_pairRight : IsMonHom (pairRight A B) where
  one_hom := by
    rw [pairFrobenius_one, pairRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
      unitors_inv_equal]
  mul_hom := by
    rw [tensorHom_def, Category.assoc, mul_pairRight, pairRight]
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
      leftUnitor_inv_naturality_assoc]
    monoidal

/-- If the image of `A` is central for the other crossing as well, `A` centralizes `B`. -/
theorem double_braiding_of_pairLeft_central [IsCommMonObj A]
    (h : (β_ (A ⊗ B) A).inv ≫ (A ⊗ B) ◁ pairLeft A B ≫ μ[A ⊗ B] =
      pairLeft A B ▷ (A ⊗ B) ≫ μ[A ⊗ B]) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  refine double_braiding_of_both_crossings μ[A ⊗ B] (𝟙 _) ?_ ?_ ?_
  · rw [Category.comp_id, pairUnitElement, ← pairFrobenius_one, MonObj.mul_one,
      Iso.inv_hom_id]
  · simpa only [← pairLeft_mul] using centralLeft_mul_braiding _ (pairLeft_central A B)
  · simp only [← pairLeft_mul]
    exact @centralLeft_mul_braiding C _ _ _ _ _ (reverseBraiding C) (pairLeft A B) h

/-- If the image of `A` in the product where `B` passes over is central with `A` over, `A`
centralizes `B`. -/
theorem double_braiding_of_pairLeft_central' [IsCommMonObj A]
    (h : (β_ A (A ⊗ B)).hom ≫ (A ⊗ B) ◁ pairLeft A B ≫ (tensorFrobenius A B).mul =
      pairLeft A B ▷ (A ⊗ B) ≫ (tensorFrobenius A B).mul) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  have hA : @IsCommMonObj C _ _ (reverseBraiding C) A _ :=
    @IsCommMonObj.mk C _ _ (reverseBraiding C) A _
      ((Iso.inv_comp_eq _).2 (IsCommMonObj.mul_comm A).symm)
  have h' := @double_braiding_of_pairLeft_central C _ _ (reverseBraiding C) A B _ _ hA h
  rw [← cancel_epi ((β_ B A).inv ≫ (β_ A B).inv)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact h'.symm

/-- If the image of `B` is central for the other crossing as well, `A` centralizes `B`. -/
theorem double_braiding_of_pairRight_central [IsCommMonObj B]
    (h : (β_ B (A ⊗ B)).hom ≫ (A ⊗ B) ◁ pairRight A B ≫ μ[A ⊗ B] =
      pairRight A B ▷ (A ⊗ B) ≫ μ[A ⊗ B]) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  have hd : ((β_ (A ⊗ B) B).hom ≫ (β_ B (A ⊗ B)).hom) ≫ (α_ A B B).hom ≫ A ◁ μ[B] =
      (α_ A B B).hom ≫ A ◁ μ[B] := by
    rw [← mul_pairRight, Category.assoc, h, pairRight_central]
  have hj : pairLeft A B ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] = 𝟙 (A ⊗ B) := by
    rw [pairLeft, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  have h' := congrArg (fun f => pairLeft A B ▷ B ≫ f) hd
  simp only [Category.assoc] at h'
  rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, hj] at h'
  exact ((Category.comp_id _).symm.trans (Category.assoc _ _ _)).trans h'

end DefectTQFT

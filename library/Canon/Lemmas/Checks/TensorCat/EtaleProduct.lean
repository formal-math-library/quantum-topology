/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.Condensable
import Canon.TensorCat.EtaleAlgebra
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Products of étale algebras

The sum of two algebras of a monoidal category with additive tensor product is an algebra with
the componentwise multiplication.  If both are étale, so is their sum.  In particular the sum of
two copies of the unit object is étale in every braided fusion category, but it is not connected:
the connected étale algebras are those that `TensorCat.IsCompletelyAnisotropic` is about.

## Main results

* `Checks.isEtaleAlgebra_biprod`: the sum of two étale algebras is étale.
* `Checks.isEtaleAlgebra_unit_biprod_unit`, `Checks.not_isCondensable_unit_biprod_unit`: the case
  of two unit objects.
-/

open CategoryTheory Limits MonoidalCategory MonObj TensorCat

universe w v u

namespace Checks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Summand

variable {P X : C} {m : P ⊗ P ⟶ P} [MonObj X] {i : X ⟶ P} {p : P ⟶ X}

/-- A left unit can be read off in a quotient algebra. -/
theorem one_mul_comp {e : 𝟙_ C ⟶ P} (he : e ≫ p = η[X]) (hp : m ≫ p = (p ⊗ₘ p) ≫ μ[X]) :
    (e ▷ P ≫ m) ≫ p = (λ_ P).hom ≫ p := by
  rw [Category.assoc, hp, whiskerRight_comp_tensorHom_assoc, he, tensorHom_def', Category.assoc,
    MonObj.one_mul, leftUnitor_naturality]

/-- A right unit can be read off in a quotient algebra. -/
theorem mul_one_comp {e : 𝟙_ C ⟶ P} (he : e ≫ p = η[X]) (hp : m ≫ p = (p ⊗ₘ p) ≫ μ[X]) :
    (P ◁ e ≫ m) ≫ p = (ρ_ P).hom ≫ p := by
  rw [Category.assoc, hp, whiskerLeft_comp_tensorHom_assoc, he, tensorHom_def, Category.assoc,
    MonObj.mul_one, rightUnitor_naturality]

/-- Associativity of a multiplication can be read off in a quotient algebra. -/
theorem mul_assoc_comp (hp : m ≫ p = (p ⊗ₘ p) ≫ μ[X]) :
    (m ▷ P ≫ m) ≫ p = ((α_ P P P).hom ≫ P ◁ m ≫ m) ≫ p := by
  simp only [Category.assoc, hp]
  rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, hp,
    ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc, MonObj.mul_assoc,
    associator_naturality_assoc]

/-- A section of the multiplication of a summand that is linear on the left over the summand is
linear over the whole algebra. -/
theorem whiskerLeft_summand {s : X ⟶ X ⊗ X} (hp : m ≫ p = (p ⊗ₘ p) ≫ μ[X])
    (hi : P ◁ i ≫ m = p ▷ X ≫ μ[X] ≫ i)
    (hs : X ◁ s ≫ (α_ X X X).inv ≫ μ[X] ▷ X = μ[X] ≫ s) :
    P ◁ (p ≫ s ≫ (i ⊗ₘ i)) ≫ (α_ P P P).inv ≫ m ▷ P = m ≫ p ≫ s ≫ (i ⊗ₘ i) := by
  have h1 : P ◁ (i ⊗ₘ i) ≫ (α_ P P P).inv ≫ m ▷ P =
      p ▷ (X ⊗ X) ≫ (α_ X X X).inv ≫ μ[X] ▷ X ≫ (i ⊗ₘ i) := by
    rw [← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_comp_whiskerRight,
      hi, ← whiskerRight_comp_tensorHom, ← whiskerRight_comp_tensorHom,
      associator_inv_naturality_left_assoc]
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, h1, reassoc_of% hp,
    whisker_exchange_assoc, reassoc_of% hs, tensorHom_def' p p, Category.assoc]

/-- A section of the multiplication of a summand that is linear on the right over the summand is
linear over the whole algebra. -/
theorem whiskerRight_summand {s : X ⟶ X ⊗ X} (hp : m ≫ p = (p ⊗ₘ p) ≫ μ[X])
    (hi : i ▷ P ≫ m = X ◁ p ≫ μ[X] ≫ i)
    (hs : s ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = μ[X] ≫ s) :
    (p ≫ s ≫ (i ⊗ₘ i)) ▷ P ≫ (α_ P P P).hom ≫ P ◁ m = m ≫ p ≫ s ≫ (i ⊗ₘ i) := by
  have h1 : (i ⊗ₘ i) ▷ P ≫ (α_ P P P).hom ≫ P ◁ m =
      (X ⊗ X) ◁ p ≫ (α_ X X X).hom ≫ X ◁ μ[X] ≫ (i ⊗ₘ i) := by
    rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, tensorHom_comp_whiskerLeft,
      hi, ← whiskerLeft_comp_tensorHom, ← whiskerLeft_comp_tensorHom,
      associator_naturality_right_assoc]
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h1, reassoc_of% hp,
    ← whisker_exchange_assoc, reassoc_of% hs, tensorHom_def p p, Category.assoc]

end Summand

section Sum

variable [Preadditive C] (A B : C) [MonObj A] [MonObj B] [HasBinaryBiproduct A B]

/-- The componentwise multiplication on the sum of two algebras. -/
noncomputable def biprodMul : (A ⊞ B) ⊗ (A ⊞ B) ⟶ A ⊞ B :=
  biprod.lift ((biprod.fst ⊗ₘ biprod.fst) ≫ μ[A]) ((biprod.snd ⊗ₘ biprod.snd) ≫ μ[B])

/-- The projection to the first algebra is multiplicative. -/
@[reassoc (attr := simp)]
theorem biprodMul_fst : biprodMul A B ≫ biprod.fst = (biprod.fst ⊗ₘ biprod.fst) ≫ μ[A] :=
  biprod.lift_fst _ _

/-- The projection to the second algebra is multiplicative. -/
@[reassoc (attr := simp)]
theorem biprodMul_snd : biprodMul A B ≫ biprod.snd = (biprod.snd ⊗ₘ biprod.snd) ≫ μ[B] :=
  biprod.lift_snd _ _

/-- The sum of two algebras, an algebra with the componentwise multiplication. -/
noncomputable abbrev biprodAlgebra : MonObj (A ⊞ B) where
  one := biprod.lift η[A] η[B]
  mul := biprodMul A B
  one_mul := biprod.hom_ext _ _ (one_mul_comp (biprod.lift_fst _ _) (biprodMul_fst A B))
    (one_mul_comp (biprod.lift_snd _ _) (biprodMul_snd A B))
  mul_one := biprod.hom_ext _ _ (mul_one_comp (biprod.lift_fst _ _) (biprodMul_fst A B))
    (mul_one_comp (biprod.lift_snd _ _) (biprodMul_snd A B))
  mul_assoc := biprod.hom_ext _ _ (mul_assoc_comp (biprodMul_fst A B))
    (mul_assoc_comp (biprodMul_snd A B))

variable [MonoidalPreadditive C]

/-- The sum of two separable algebras is separable. -/
theorem isSeparableAlgebra_biprod (hA : IsSeparableAlgebra A) (hB : IsSeparableAlgebra B) :
    letI := biprodAlgebra A B
    IsSeparableAlgebra (A ⊞ B) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := hA
  obtain ⟨t, ht1, ht2, ht3⟩ := hB
  have h1 : (A ⊞ B) ◁ biprod.inl ≫ biprodMul A B = biprod.fst ▷ A ≫ μ[A] ≫ biprod.inl := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [whiskerLeft_comp_tensorHom_assoc]
  have h2 : (A ⊞ B) ◁ biprod.inr ≫ biprodMul A B = biprod.snd ▷ B ≫ μ[B] ≫ biprod.inr := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [whiskerLeft_comp_tensorHom_assoc]
  have h3 : biprod.inl ▷ (A ⊞ B) ≫ biprodMul A B = A ◁ biprod.fst ≫ μ[A] ≫ biprod.inl := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [whiskerRight_comp_tensorHom_assoc]
  have h4 : biprod.inr ▷ (A ⊞ B) ≫ biprodMul A B = B ◁ biprod.snd ≫ μ[B] ≫ biprod.inr := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [whiskerRight_comp_tensorHom_assoc]
  refine ⟨biprod.fst ≫ s ≫ (biprod.inl ⊗ₘ biprod.inl) +
    biprod.snd ≫ t ≫ (biprod.inr ⊗ₘ biprod.inr), ?_, ?_, ?_⟩
  · change _ ≫ biprodMul A B = _
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [hs1, ht1]
  · change _ ≫ _ ≫ biprodMul A B ▷ _ = biprodMul A B ≫ _
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      whiskerLeft_summand (biprodMul_fst A B) h1 hs2,
      whiskerLeft_summand (biprodMul_snd A B) h2 ht2]
  · change _ ≫ _ ≫ _ ◁ biprodMul A B = biprodMul A B ≫ _
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      whiskerRight_summand (biprodMul_fst A B) h3 hs3,
      whiskerRight_summand (biprodMul_snd A B) h4 ht3]

/-- The sum of two étale algebras is étale. -/
theorem isEtaleAlgebra_biprod [BraidedCategory C] (hA : IsEtaleAlgebra A) (hB : IsEtaleAlgebra B) :
    letI := biprodAlgebra A B
    IsEtaleAlgebra (A ⊞ B) := by
  have := hA.1
  have := hB.1
  refine ⟨@IsCommMonObj.mk _ _ _ _ _ (biprodAlgebra A B) ?_,
    isSeparableAlgebra_biprod A B hA.2 hB.2⟩
  change _ ≫ biprodMul A B = biprodMul A B
  refine biprod.hom_ext _ _ ?_ ?_ <;> simp [← BraidedCategory.braiding_naturality_assoc]

end Sum

section Unit

variable (C) [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]
  [HasBinaryBiproduct (𝟙_ C) (𝟙_ C)]

/-- The sum of two copies of the unit object, with the componentwise multiplication, is étale. -/
theorem isEtaleAlgebra_unit_biprod_unit :
    letI := biprodAlgebra (𝟙_ C) (𝟙_ C)
    IsEtaleAlgebra (𝟙_ C ⊞ 𝟙_ C) := by
  have h : IsEtaleAlgebra (𝟙_ C) := by
    refine ⟨inferInstance, (λ_ (𝟙_ C)).inv, by simp, ?_, ?_⟩ <;> simp <;> monoidal_coherence
  exact isEtaleAlgebra_biprod _ _ h h

variable (k : Type w) [Field k] [Linear k C]

omit [BraidedCategory C] [MonoidalPreadditive C] in
/-- When the endomorphisms of the unit object are the scalars, the morphisms from the unit object
to the sum of two copies of it form a plane. -/
theorem finrank_hom_unit_biprod_unit (h : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    Module.finrank k (𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C) = 2 := by
  have := FiniteDimensional.of_finrank_eq_succ h
  let e : (𝟙_ C ⟶ 𝟙_ C ⊞ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ 𝟙_ C) × (𝟙_ C ⟶ 𝟙_ C) :=
    { toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      invFun g := biprod.lift g.1 g.2
      left_inv _ := biprod.hom_ext _ _ (by simp) (by simp)
      right_inv _ := by simp }
  rw [e.finrank_eq, Module.finrank_prod, h]

omit [MonoidalPreadditive C] in
/-- The sum of two copies of the unit object is not connected, so not condensable. -/
theorem not_isCondensable_unit_biprod_unit (h : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1)
    [MonObj (𝟙_ C ⊞ 𝟙_ C)] : ¬ IsCondensable k (𝟙_ C ⊞ 𝟙_ C) := fun h' => by
  have := h'.2.2
  rw [finrank_hom_unit_biprod_unit C k h] at this
  exact absurd this (by decide)

end Unit

end Checks

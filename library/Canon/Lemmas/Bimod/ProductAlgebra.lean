/-
The product of two separable algebras.
-/
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The product of two separable algebras

In an additive monoidal category the product of two separable algebras is separable: each factor
is an ideal with a complement, and the sum of the two sections is a section.

* `TensorCat.isSeparableAlgebra_prod`: the product of separable algebras is separable.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

namespace TensorCat

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- A section over a quotient of an algebra by an ideal with a complement commutes with the left
action of the algebra. -/
theorem whiskerLeft_section {P Q : A} [MonObj P] [MonObj Q] (p : P ⟶ Q) [IsMonHom p] (i : Q ⟶ P)
    (hi : P ◁ i ≫ μ[P] = p ▷ Q ≫ μ[Q] ≫ i) (s : Q ⟶ Q ⊗ Q)
    (hs : Q ◁ s ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q = μ[Q] ≫ s) :
    P ◁ (p ≫ s ≫ (i ⊗ₘ i)) ≫ (α_ P P P).inv ≫ μ[P] ▷ P = μ[P] ≫ p ≫ s ≫ (i ⊗ₘ i) := by
  calc P ◁ (p ≫ s ≫ (i ⊗ₘ i)) ≫ (α_ P P P).inv ≫ μ[P] ▷ P
      = P ◁ p ≫ P ◁ s ≫ (α_ P Q Q).inv ≫ (P ◁ i ≫ μ[P]) ▷ Q ≫ P ◁ i := by
        rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
        simp only [Category.assoc]
        rw [associator_inv_naturality_right_assoc, ← whisker_exchange,
          associator_inv_naturality_middle_assoc]
    _ = (p ⊗ₘ p) ≫ (Q ◁ s ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ≫ (i ⊗ₘ i) := by
        rw [hi, MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, comp_whiskerRight,
          comp_whiskerRight]
        simp only [Category.assoc]
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    _ = μ[P] ≫ p ≫ s ≫ (i ⊗ₘ i) := by
        rw [hs, IsMonHom.mul_hom_assoc, Category.assoc]

/-- It commutes with the right action too. -/
theorem whiskerRight_section {P Q : A} [MonObj P] [MonObj Q] (p : P ⟶ Q) [IsMonHom p] (i : Q ⟶ P)
    (hi : i ▷ P ≫ μ[P] = Q ◁ p ≫ μ[Q] ≫ i) (s : Q ⟶ Q ⊗ Q)
    (hs : s ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q] = μ[Q] ≫ s) :
    (p ≫ s ≫ (i ⊗ₘ i)) ▷ P ≫ (α_ P P P).hom ≫ P ◁ μ[P] = μ[P] ≫ p ≫ s ≫ (i ⊗ₘ i) := by
  calc (p ≫ s ≫ (i ⊗ₘ i)) ▷ P ≫ (α_ P P P).hom ≫ P ◁ μ[P]
      = p ▷ P ≫ s ▷ P ≫ (α_ Q Q P).hom ≫ Q ◁ (i ▷ P ≫ μ[P]) ≫ i ▷ P := by
        rw [MonoidalCategory.tensorHom_def', comp_whiskerRight, comp_whiskerRight,
          comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [associator_naturality_left_assoc, whisker_exchange,
          associator_naturality_middle_assoc]
    _ = (p ⊗ₘ p) ≫ (s ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q]) ≫ (i ⊗ₘ i) := by
        rw [hi, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def',
          MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    _ = μ[P] ≫ p ≫ s ≫ (i ⊗ₘ i) := by
        rw [hs, IsMonHom.mul_hom_assoc, Category.assoc]

/-- A product of separable algebras is separable. -/
theorem isSeparableAlgebra_prod [Preadditive A] [MonoidalPreadditive A] [HasBinaryProducts A]
    {S R : Mon A} (hS : IsSeparableAlgebra S.X) (hR : IsSeparableAlgebra R.X) :
    IsSeparableAlgebra (S ⨯ R).X := by
  let p : (S ⨯ R).X ⟶ S.X := (prod.fst : S ⨯ R ⟶ S).hom
  let q : (S ⨯ R).X ⟶ R.X := (prod.snd : S ⨯ R ⟶ R).hom
  have hpq : IsLimit (BinaryFan.mk p q) :=
    isLimitOfHasBinaryProductOfPreservesLimit (Mon.forget A) S R
  have ext {X : A} {f g : X ⟶ (S ⨯ R).X} (h₁ : f ≫ p = g ≫ p) (h₂ : f ≫ q = g ≫ q) : f = g :=
    BinaryFan.IsLimit.hom_ext hpq h₁ h₂
  obtain ⟨i, hip, hiq⟩ := BinaryFan.IsLimit.lift' hpq (𝟙 S.X) 0
  obtain ⟨j, hjp, hjq⟩ := BinaryFan.IsLimit.lift' hpq 0 (𝟙 R.X)
  change i ≫ p = _ at hip
  change i ≫ q = _ at hiq
  change j ≫ p = _ at hjp
  change j ≫ q = _ at hjq
  obtain ⟨s, hs, hsl, hsr⟩ := hS
  obtain ⟨t, ht, htl, htr⟩ := hR
  refine ⟨p ≫ s ≫ (i ⊗ₘ i) + q ≫ t ≫ (j ⊗ₘ j), ext ?_ ?_, ?_, ?_⟩
  · simp [IsMonHom.mul_hom, hip, hjp, hs]
  · simp [IsMonHom.mul_hom, hiq, hjq, ht]
  · rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      whiskerLeft_section p i (ext ?_ ?_) s hsl, whiskerLeft_section q j (ext ?_ ?_) t htl]
    all_goals simp [IsMonHom.mul_hom, hip, hiq, hjp, hjq, whiskerLeft_comp_tensorHom_assoc]
  · rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      whiskerRight_section p i (ext ?_ ?_) s hsr, whiskerRight_section q j (ext ?_ ?_) t htr]
    all_goals simp [IsMonHom.mul_hom, hip, hiq, hjp, hjq, whiskerRight_comp_tensorHom_assoc]

end TensorCat

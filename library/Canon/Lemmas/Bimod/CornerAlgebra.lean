import Canon.TensorCat.SeparableAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Corner algebras

Let `ι : Z ⟶ B` and `π : B ⟶ Z` be morphisms between algebras of a monoidal category such that
`π` commutes with the multiplications by `Z` on both sides, as for the part of degree `1` of a
graded algebra.

* `TensorCat.copairing_of_retract_central`: a central copairing `b` of `B` gives the central
  copairing `b (π ⊗ π)` of `Z`, the corner of `b`; `TensorCat.copairing_of_retract_mul` computes
  the product of its legs.
* `TensorCat.isSeparableAlgebra_of_central_copairing`: an algebra with a central copairing `b`
  with `μ b = η` is separable.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Retraction

variable {B Z : C} [MonObj B] [MonObj Z] (ι : Z ⟶ B) (π : B ⟶ Z)

/-- The product of the two legs of the corner `b (π ⊗ π)` of a copairing `b` of `B`, for a
morphism `π : B ⟶ Z` to an algebra `Z` that commutes with left multiplication by `Z`: it is the
image under `π` of the product of the legs of `b (e ⊗ 1)`, `e = π ≫ ι`. -/
theorem copairing_of_retract_mul (hl : ι ▷ B ≫ μ[B] ≫ π = Z ◁ π ≫ μ[Z])
    (b : 𝟙_ C ⟶ B ⊗ B) : (b ≫ (π ⊗ₘ π)) ≫ μ[Z] = b ≫ (π ≫ ι) ▷ B ≫ μ[B] ≫ π := by
  rw [MonoidalCategory.tensorHom_def π π, Category.assoc, Category.assoc, ← hl,
    comp_whiskerRight, Category.assoc]

omit [MonObj B] [MonObj Z] in
/-- Multiplying the second leg of the corner `b (π ⊗ π)` of a copairing `b` with a factor `Z` on
its right, by a product `m` on `Z`, is applying `π` to both legs of `b` and then `m` to the
second leg and that factor. -/
theorem corner_copairing_left (b : 𝟙_ C ⟶ B ⊗ B) (m : Z ⊗ Z ⟶ Z) :
    (b ≫ (π ⊗ₘ π)) ▷ Z ≫ (α_ Z Z Z).hom ≫ Z ◁ m =
      b ▷ Z ≫ (α_ B B Z).hom ≫ (π ⊗ₘ (π ▷ Z ≫ m)) := by
  monoidal

omit [MonObj B] [MonObj Z] in
/-- For `x` in `Z` and a product `m` on `B`: applying `π` to the two legs of `b' ⊗ b'' ι(x)` is
the same as taking the corner of the copairing `b` multiplied on the right by `ι(x)`. -/
theorem corner_copairing_left' (b : 𝟙_ C ⟶ B ⊗ B) (m : B ⊗ B ⟶ B) :
    (λ_ Z).inv ≫ b ▷ Z ≫ (α_ B B Z).hom ≫ (π ⊗ₘ (B ◁ ι ≫ m ≫ π)) =
      ι ≫ ((λ_ B).inv ≫ b ▷ B ≫ (α_ B B B).hom ≫ B ◁ m) ≫ (π ⊗ₘ π) := by
  rw [tensorHom_def' π π, tensorHom_def' π (B ◁ ι ≫ m ≫ π)]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]

omit [MonObj B] [MonObj Z] in
/-- Multiplying the first leg of the corner `b (π ⊗ π)` of a copairing `b` with a factor `Z` on
its left, by a product `m` on `Z`, is applying `π` to both legs of `b` and then `m` to that
factor and the first leg. -/
theorem corner_copairing_right (b : 𝟙_ C ⟶ B ⊗ B) (m : Z ⊗ Z ⟶ Z) :
    Z ◁ (b ≫ (π ⊗ₘ π)) ≫ (α_ Z Z Z).inv ≫ m ▷ Z =
      Z ◁ b ≫ (α_ Z B B).inv ≫ ((Z ◁ π ≫ m) ⊗ₘ π) := by
  monoidal

omit [MonObj B] [MonObj Z] in
/-- For `x` in `Z` and a product `m` on `B`: applying `π` to the two legs of `ι(x) b' ⊗ b''` is
the same as taking the corner of the copairing `b` multiplied on the left by `ι(x)`. -/
theorem corner_copairing_right' (b : 𝟙_ C ⟶ B ⊗ B) (m : B ⊗ B ⟶ B) :
    (ρ_ Z).inv ≫ Z ◁ b ≫ (α_ Z B B).inv ≫ ((ι ▷ B ≫ m ≫ π) ⊗ₘ π) =
      ι ≫ ((ρ_ B).inv ≫ B ◁ b ≫ (α_ B B B).inv ≫ m ▷ B) ≫ (π ⊗ₘ π) := by
  rw [MonoidalCategory.tensorHom_def π π, MonoidalCategory.tensorHom_def (ι ▷ B ≫ m ≫ π) π]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- Let `ι : Z ⟶ B` and `π : B ⟶ Z` be morphisms between algebras such that `π` commutes with
the multiplications by `Z` on both sides. The corner `b (π ⊗ π)` of a central copairing `b` of
`B` is a central copairing of `Z`. -/
theorem copairing_of_retract_central (hl : ι ▷ B ≫ μ[B] ≫ π = Z ◁ π ≫ μ[Z])
    (hr : B ◁ ι ≫ μ[B] ≫ π = π ▷ Z ≫ μ[Z]) (b : 𝟙_ C ⟶ B ⊗ B)
    (hb : (λ_ B).inv ≫ b ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] =
      (ρ_ B).inv ≫ B ◁ b ≫ (α_ B B B).inv ≫ μ[B] ▷ B) :
    (λ_ Z).inv ≫ (b ≫ (π ⊗ₘ π)) ▷ Z ≫ (α_ Z Z Z).hom ≫ Z ◁ μ[Z] =
      (ρ_ Z).inv ≫ Z ◁ (b ≫ (π ⊗ₘ π)) ≫ (α_ Z Z Z).inv ≫ μ[Z] ▷ Z := by
  rw [corner_copairing_left, ← hr, corner_copairing_left', corner_copairing_right, ← hl,
    corner_copairing_right', hb]

end Retraction

section Separable

variable {A : C} [MonObj A]

/-- An algebra with a central copairing `b` such that `μ b = η` is separable: `a ↦ a b` is a
section of the multiplication by morphisms of bimodules. -/
theorem isSeparableAlgebra_of_central_copairing (b : 𝟙_ C ⟶ A ⊗ A)
    (h3 : (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A) (h4 : b ≫ μ[A] = η[A]) :
    IsSeparableAlgebra A := by
  refine ⟨(ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, mul_assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h4, mul_one, Iso.inv_hom_id]
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, mul_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    monoidal
  · rw [← h3, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, mul_assoc]
    monoidal

end Separable

end TensorCat

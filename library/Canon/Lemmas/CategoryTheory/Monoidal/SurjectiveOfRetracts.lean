/-
Surjectivity of a linear monoidal functor on morphisms between retracts.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Surjectivity on morphisms between retracts

A linear functor that is surjective on the morphisms between two objects is surjective on those
between objects that are retracts of them up to nonzero scalars. If it is monoidal the same holds
for objects that become such retracts after tensoring with retractions of the unit.

* `CategoryTheory.map_surjective_of_retracts`: the first statement.
* `CategoryTheory.map_surjective_of_unit_retracts`: the second.
-/

universe v₁ v₂ u₁ u₂ w

namespace CategoryTheory

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Linear k]

/-- A linear functor surjective on `A ⟶ B` is surjective on the morphisms between retracts of
`A` and `B` up to nonzero scalars. -/
theorem map_surjective_of_retracts {A B X Y : C} {i : X ⟶ A} {r : A ⟶ X} {j : Y ⟶ B}
    {s : B ⟶ Y} {c d : k} (hc : c ≠ 0) (hd : d ≠ 0) (hi : i ≫ r = c • 𝟙 X) (hj : j ≫ s = d • 𝟙 Y)
    (h : Function.Surjective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) :
    Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  intro g
  obtain ⟨f, hf⟩ := h (F.map r ≫ g ≫ F.map j)
  refine ⟨(c * d)⁻¹ • (i ≫ f ≫ s), ?_⟩
  rw [Functor.map_smul, F.map_comp, F.map_comp, hf, Category.assoc, Category.assoc,
    ← F.map_comp_assoc, ← F.map_comp, hi, hj, Functor.map_smul, Functor.map_smul, F.map_id,
    F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hd), one_smul]

variable [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [F.Monoidal]

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- A linear monoidal functor surjective on `P ⊗ A ⟶ Q ⊗ B` is surjective on `A ⟶ B` if the unit
is a retract of `P` and of `Q` up to nonzero scalars. -/
theorem map_surjective_of_unit_retracts {A B P Q : C} {u : 𝟙_ C ⟶ P} {u' : P ⟶ 𝟙_ C}
    {w : 𝟙_ C ⟶ Q} {w' : Q ⟶ 𝟙_ C} {c d : k} (hc : c ≠ 0) (hd : d ≠ 0)
    (hu : u ≫ u' = c • 𝟙 _) (hw : w ≫ w' = d • 𝟙 _)
    (h : Function.Surjective (F.map : (P ⊗ A ⟶ Q ⊗ B) → (F.obj (P ⊗ A) ⟶ F.obj (Q ⊗ B)))) :
    Function.Surjective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
  intro g
  obtain ⟨f, hf⟩ := h (δ F P A ≫ (F.map (u' ≫ w) ⊗ₘ g) ≫ μ F Q B)
  refine ⟨(c * d)⁻¹ • ((λ_ A).inv ≫ (u ▷ A) ≫ f ≫ (w' ▷ B) ≫ (λ_ B).hom), ?_⟩
  have e : F.map ((u ▷ A) ≫ f ≫ (w' ▷ B)) =
      (c * d) • (δ F (𝟙_ C) A ≫ (F.obj (𝟙_ C) ◁ g) ≫ μ F (𝟙_ C) B) := by
    have h1 : F.map u ≫ F.map (u' ≫ w) ≫ F.map w' = (c * d) • 𝟙 (F.obj (𝟙_ C)) := by
      rw [← F.map_comp, ← F.map_comp, Category.assoc, hw, Linear.comp_smul, Category.comp_id,
        Linear.comp_smul, hu, smul_smul, Functor.map_smul, F.map_id, mul_comm]
    rw [F.map_comp, F.map_comp, hf]
    simp only [Category.assoc]
    rw [← δ_natural_left_assoc, ← μ_natural_left, tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, h1]
    simp
  rw [Functor.map_smul, show (λ_ A).inv ≫ (u ▷ A) ≫ f ≫ (w' ▷ B) ≫ (λ_ B).hom =
    (λ_ A).inv ≫ ((u ▷ A) ≫ f ≫ (w' ▷ B)) ≫ (λ_ B).hom by simp only [Category.assoc], F.map_comp,
    F.map_comp ((u ▷ A) ≫ f ≫ (w' ▷ B)), e, Linear.smul_comp, Linear.comp_smul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero hc hd), one_smul]
  rw [Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]
  rw [Functor.Monoidal.μ_δ_assoc, ← whisker_exchange_assoc, ← Functor.LaxMonoidal.left_unitality]
  simp

end CategoryTheory

/-
Duals of direct sums in a monoidal preadditive category: a direct sum of exact pairings is an
exact pairing, and a category with finite biproducts all of whose objects are finite direct
sums of objects with duals is rigid.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

namespace CategoryTheory

open MonoidalCategory

universe v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The first zigzag composite of a coevaluation `η` and an evaluation `ε` transported along
morphisms `f`, `g`, `g'`, `f'`, expressed through the composites of `η` and `ε` themselves. -/
theorem whiskerRight_comp_associator_comp_whiskerLeft {Z W Y D W' Z' : C} (η : 𝟙_ C ⟶ Z ⊗ W)
    (f : Z ⟶ Y) (g : W ⟶ D) (g' : D ⟶ W') (f' : Y ⟶ Z') (ε : W' ⊗ Z' ⟶ 𝟙_ C) :
    (η ≫ f ▷ W ≫ Y ◁ g) ▷ Y ≫ (α_ Y D Y).hom ≫ Y ◁ (g' ▷ Y ≫ W' ◁ f' ≫ ε) =
      𝟙_ C ◁ f' ≫ η ▷ Z' ≫ (α_ Z W Z').hom ≫ Z ◁ ((g ≫ g') ▷ Z' ≫ ε) ≫ f ▷ 𝟙_ C := by
  have h1 : g ▷ Y ≫ g' ▷ Y ≫ W' ◁ f' ≫ ε = W ◁ f' ≫ (g ≫ g') ▷ Z' ≫ ε := by
    rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
  calc (η ≫ f ▷ W ≫ Y ◁ g) ▷ Y ≫ (α_ Y D Y).hom ≫ Y ◁ (g' ▷ Y ≫ W' ◁ f' ≫ ε)
      = η ▷ Y ≫ (α_ Z W Y).hom ≫ f ▷ (W ⊗ Y) ≫ Y ◁ (g ▷ Y ≫ g' ▷ Y ≫ W' ◁ f' ≫ ε) := by
        simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [associator_naturality_middle_assoc, associator_naturality_left_assoc]
    _ = η ▷ Y ≫ (α_ Z W Y).hom ≫ Z ◁ (W ◁ f' ≫ (g ≫ g') ▷ Z' ≫ ε) ≫ f ▷ 𝟙_ C := by
        rw [← whisker_exchange, h1]
    _ = _ := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← associator_naturality_right_assoc, ← whisker_exchange_assoc]

/-- The second zigzag composite of a coevaluation `η` and an evaluation `ε` transported along
morphisms `f`, `g`, `g'`, `f'`, expressed through the composites of `η` and `ε` themselves. -/
theorem whiskerLeft_comp_associator_inv_comp_whiskerRight {Z W Y D W' Z' : C}
    (η : 𝟙_ C ⟶ Z ⊗ W) (f : Z ⟶ Y) (g : W ⟶ D) (g' : D ⟶ W') (f' : Y ⟶ Z')
    (ε : W' ⊗ Z' ⟶ 𝟙_ C) :
    D ◁ (η ≫ Z ◁ g ≫ f ▷ D) ≫ (α_ D Y D).inv ≫ (D ◁ f' ≫ g' ▷ Z' ≫ ε) ▷ D =
      g' ▷ 𝟙_ C ≫ W' ◁ η ≫ (α_ W' Z W).inv ≫ (W' ◁ (f ≫ f') ≫ ε) ▷ W ≫ 𝟙_ C ◁ g := by
  have h1 : D ◁ f ≫ D ◁ f' ≫ g' ▷ Z' ≫ ε = g' ▷ Z ≫ W' ◁ (f ≫ f') ≫ ε := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
  calc D ◁ (η ≫ Z ◁ g ≫ f ▷ D) ≫ (α_ D Y D).inv ≫ (D ◁ f' ≫ g' ▷ Z' ≫ ε) ▷ D
      = D ◁ η ≫ (α_ D Z W).inv ≫ (D ⊗ Z) ◁ g ≫ (D ◁ f ≫ D ◁ f' ≫ g' ▷ Z' ≫ ε) ▷ D := by
        simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc]
    _ = D ◁ η ≫ (α_ D Z W).inv ≫ (g' ▷ Z ≫ W' ◁ (f ≫ f') ≫ ε) ▷ W ≫ 𝟙_ C ◁ g := by
        rw [whisker_exchange, h1]
    _ = _ := by
        rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
          whisker_exchange_assoc]

end Monoidal

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The direct sum of exact pairings: if `Y` is the direct sum of the objects `Z i` and `D` is
the direct sum of the objects `W i`, and `W i` is right dual to `Z i` for every `i`, then `D` is
right dual to `Y`. -/
@[instance_reducible]
def exactPairingOfDecomposition {J : Type*} [Fintype J] {Z W : J → C}
    [∀ i, ExactPairing (Z i) (W i)] {Y D : C} (ι : ∀ i, Z i ⟶ Y) (π : ∀ i, Y ⟶ Z i)
    (ι' : ∀ i, W i ⟶ D) (π' : ∀ i, D ⟶ W i) (h₁ : ∀ i, ι i ≫ π i = 𝟙 (Z i))
    (h₂ : ∀ i j, i ≠ j → ι i ≫ π j = 0) (h₃ : ∑ i, π i ≫ ι i = 𝟙 Y)
    (h₁' : ∀ i, ι' i ≫ π' i = 𝟙 (W i)) (h₂' : ∀ i j, i ≠ j → ι' i ≫ π' j = 0)
    (h₃' : ∑ i, π' i ≫ ι' i = 𝟙 D) : ExactPairing Y D where
  coevaluation' := ∑ i, η_ (Z i) (W i) ≫ ι i ▷ W i ≫ Y ◁ ι' i
  evaluation' := ∑ i, π' i ▷ Y ≫ W i ◁ π i ≫ ε_ (Z i) (W i)
  evaluation_coevaluation' := by
    simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [← Category.comp_id (λ_ Y).hom, ← h₃, Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [whiskerRight_comp_associator_comp_whiskerLeft, h₁', id_whiskerRight, Category.id_comp,
        ExactPairing.evaluation_coevaluation_assoc, leftUnitor_naturality_assoc,
        ← rightUnitor_inv_naturality]
      simp
    · intro j _ hj
      rw [whiskerRight_comp_associator_comp_whiskerLeft, h₂' j i hj]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  coevaluation_evaluation' := by
    simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    rw [← Category.comp_id (ρ_ D).hom, ← h₃', Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [← whisker_exchange (ι i) (ι' i), ← whisker_exchange_assoc (π' i) (π i),
        whiskerLeft_comp_associator_inv_comp_whiskerRight, h₁, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, ExactPairing.coevaluation_evaluation_assoc,
        rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality]
      simp
    · intro j _ hj
      rw [← whisker_exchange (ι j) (ι' j), ← whisker_exchange_assoc (π' i) (π i),
        whiskerLeft_comp_associator_inv_comp_whiskerRight, h₂ j i hj]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi

open Limits

variable [HasFiniteBiproducts C]

/-- A finite direct sum of objects with right duals has a right dual. -/
theorem nonempty_hasRightDual_of_decomposition {J : Type} [Fintype J] {Z : J → C}
    (hZ : ∀ i, Nonempty (HasRightDual (Z i))) {Y : C} (ι : ∀ i, Z i ⟶ Y) (π : ∀ i, Y ⟶ Z i)
    (h₁ : ∀ i, ι i ≫ π i = 𝟙 (Z i)) (h₂ : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (h₃ : ∑ i, π i ≫ ι i = 𝟙 Y) : Nonempty (HasRightDual Y) := by
  classical
  have (i : J) : HasRightDual (Z i) := (hZ i).some
  exact ⟨{ rightDual := ⨁ fun i => (Z i)ᘁ
           exact := exactPairingOfDecomposition ι π (biproduct.ι fun i => (Z i)ᘁ)
             (biproduct.π fun i => (Z i)ᘁ) h₁ h₂ h₃ (fun i => biproduct.ι_π_self _ i)
             (fun i j hij => biproduct.ι_π_ne _ hij) biproduct.total }⟩

/-- A finite direct sum of objects with left duals has a left dual. -/
theorem nonempty_hasLeftDual_of_decomposition {J : Type} [Fintype J] {Z : J → C}
    (hZ : ∀ i, Nonempty (HasLeftDual (Z i))) {Y : C} (ι : ∀ i, Z i ⟶ Y) (π : ∀ i, Y ⟶ Z i)
    (h₁ : ∀ i, ι i ≫ π i = 𝟙 (Z i)) (h₂ : ∀ i j, i ≠ j → ι i ≫ π j = 0)
    (h₃ : ∑ i, π i ≫ ι i = 𝟙 Y) : Nonempty (HasLeftDual Y) := by
  classical
  have (i : J) : HasLeftDual (Z i) := (hZ i).some
  exact ⟨{ leftDual := ⨁ fun i => ᘁ(Z i)
           exact := exactPairingOfDecomposition (biproduct.ι fun i => ᘁ(Z i))
             (biproduct.π fun i => ᘁ(Z i)) ι π (fun i => biproduct.ι_π_self _ i)
             (fun i j hij => biproduct.ι_π_ne _ hij) biproduct.total h₁ h₂ h₃ }⟩

/-- A monoidal preadditive category with finite biproducts is rigid as soon as each of its
objects is a finite direct sum of members of a family of objects that have left and right
duals. -/
theorem nonempty_rigidCategory_of_decomposition {S : Type*} (X : S → C)
    (hr : ∀ s, Nonempty (HasRightDual (X s))) (hl : ∀ s, Nonempty (HasLeftDual (X s)))
    (gen : ∀ Y : C, ∃ (n : ℕ) (l : Fin n → S) (ι : ∀ i, X (l i) ⟶ Y) (π : ∀ i, Y ⟶ X (l i)),
      (∀ i, ι i ≫ π i = 𝟙 (X (l i))) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = 𝟙 Y) : Nonempty (RigidCategory C) := by
  have hR (Y : C) : Nonempty (HasRightDual Y) := by
    obtain ⟨n, l, ι, π, h₁, h₂, h₃⟩ := gen Y
    exact nonempty_hasRightDual_of_decomposition (fun i => hr (l i)) ι π h₁ h₂ h₃
  have hL (Y : C) : Nonempty (HasLeftDual Y) := by
    obtain ⟨n, l, ι, π, h₁, h₂, h₃⟩ := gen Y
    exact nonempty_hasLeftDual_of_decomposition (fun i => hl (l i)) ι π h₁ h₂ h₃
  exact ⟨{ rightDual := fun Y => (hR Y).some, leftDual := fun Y => (hL Y).some }⟩

end Preadditive

end CategoryTheory

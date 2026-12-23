/-
The braiding of a Hopf algebra with itself.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The braiding of a Hopf algebra with itself

The law that the coproduct of a Hopf algebra in a braided monoidal category is multiplicative can be
solved for the braiding.  So product, coproduct and antipode determine the braiding of the Hopf
algebra with itself, and they form no Hopf algebra for the inverse braiding unless the two agree.

## Main results

* `Supplements.braiding_eq_hopfBraiding`: the braiding of a Hopf algebra with itself.
* `Supplements.hasStructureMaps_braiding`: that of a BP Hopf algebra with given structure maps.

## See more

* P. Schauenburg, *On the braiding on a Hopf algebra in a braided category*, New York J. Math. 4
  (1998), 259-263.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The morphism `(μ ⊗ μ) ∘ (S ⊗ (Δ ∘ μ) ⊗ S) ∘ (Δ ⊗ Δ)` of a product, a coproduct and an
antipode. -/
def hopfBraiding (mul : X ⊗ X ⟶ X) (comul : X ⟶ X ⊗ X) (antipode : X ⟶ X) : X ⊗ X ⟶ X ⊗ X :=
  (comul ⊗ₘ comul) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
    (antipode ⊗ₘ ((mul ≫ comul) ⊗ₘ antipode)) ≫
      X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (mul ⊗ₘ mul)

section Fold

variable [MonObj X] [ComonObj X] {Y Z : C}

/-- The morphism `a ⊗ y ↦ s(a₁) g(a₂ ⊗ y)`. -/
def leftFold (s : X ⟶ X) (g : X ⊗ Y ⟶ X ⊗ Z) : X ⊗ Y ⟶ X ⊗ Z :=
  Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ s ▷ (X ⊗ Y) ≫ X ◁ g ≫ (α_ X X Z).inv ≫ μ[X] ▷ Z

/-- The morphism `y ⊗ b ↦ g(y ⊗ b₁) s(b₂)`. -/
def rightFold (s : X ⟶ X) (g : Y ⊗ X ⟶ Z ⊗ X) : Y ⊗ X ⟶ Z ⊗ X :=
  Y ◁ Δ[X] ≫ (α_ Y X X).inv ≫ (Y ⊗ X) ◁ s ≫ g ▷ X ≫ (α_ Z X X).hom ≫ Z ◁ μ[X]

end Fold

section Hopf

variable [BraidedCategory C] [HopfObj X] {Y Z : C}

theorem leftFold_antipode (g : X ⊗ Y ⟶ X ⊗ Z) : leftFold 𝒮[X] (leftFold (𝟙 X) g) = g := by
  calc
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (𝒮[X] ▷ X ≫ X ◁ Δ[X]) ▷ Y ⊗≫ X ◁ X ◁ g ⊗≫
        (X ◁ μ[X] ≫ μ[X]) ▷ Z ⊗≫ 𝟙 _ := by
      simp only [leftFold, id_whiskerRight, Category.id_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ Y ⊗≫ 𝒮[X] ▷ (X ⊗ X ⊗ Y) ⊗≫ X ◁ X ◁ g ⊗≫
        (X ◁ μ[X] ≫ μ[X]) ▷ Z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X) ▷ Y ⊗≫ 𝒮[X] ▷ (X ⊗ X ⊗ Y) ⊗≫
        ((X ⊗ X) ◁ g ≫ μ[X] ▷ (X ⊗ Z)) ⊗≫ μ[X] ▷ Z ⊗≫ 𝟙 _ := by
      rw [ComonObj.comul_assoc_flip, MonObj.mul_assoc_flip]
      monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ▷ (X ⊗ Y) ⊗≫ X ◁ g ⊗≫ μ[X] ▷ Z ⊗≫
        𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ Y ⊗≫ (η[X] ▷ (X ⊗ Y) ≫ X ◁ g) ⊗≫ μ[X] ▷ Z ⊗≫ 𝟙 _ := by
      rw [HopfObj.antipode_left]
      monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ Y ⊗≫ g ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = g := by
      rw [ComonObj.counit_comul, MonObj.one_mul]
      monoidal

theorem rightFold_antipode (g : Y ⊗ X ⟶ Z ⊗ X) : rightFold 𝒮[X] (rightFold (𝟙 X) g) = g := by
  calc
    _ = 𝟙 _ ⊗≫ Y ◁ Δ[X] ⊗≫ Y ◁ (X ◁ 𝒮[X] ≫ Δ[X] ▷ X) ⊗≫ g ▷ X ▷ X ⊗≫
        Z ◁ (μ[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 _ := by
      simp only [rightFold, whiskerLeft_id, Category.id_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Δ[X] ≫ Δ[X] ▷ X) ⊗≫ ((Y ⊗ X) ⊗ X) ◁ 𝒮[X] ⊗≫ g ▷ X ▷ X ⊗≫
        Z ◁ (μ[X] ▷ X ≫ μ[X]) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ ((Y ⊗ X) ⊗ X) ◁ 𝒮[X] ⊗≫
        (g ▷ (X ⊗ X) ≫ (Z ⊗ X) ◁ μ[X]) ⊗≫ Z ◁ μ[X] ⊗≫ 𝟙 _ := by
      rw [ComonObj.comul_assoc, MonObj.mul_assoc]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ Δ[X] ⊗≫ (Y ⊗ X) ◁ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ g ▷ X ⊗≫ Z ◁ μ[X] ⊗≫
        𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ ((Y ⊗ X) ◁ η[X] ≫ g ▷ X) ⊗≫ Z ◁ μ[X] ⊗≫ 𝟙 _ := by
      rw [HopfObj.antipode_right]
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ g ⊗≫ Z ◁ (X ◁ η[X] ≫ μ[X]) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = g := by
      rw [ComonObj.comul_counit, MonObj.mul_one]
      monoidal

/-- The coproduct of a product, with the braiding between two coproducts and two products. -/
theorem mul_comul_eq_fold : μ[X] ≫ Δ[X] = leftFold (𝟙 X) (rightFold (𝟙 X) (β_ X X).hom) := by
  rw [BimonObj.mul_comul, tensorHom_def, tensorHom_def', tensorμ]
  simp only [leftFold, rightFold, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  monoidal

/-- **Schauenburg's formula**: the braiding of a Hopf algebra with itself. -/
theorem braiding_eq_hopfBraiding : (β_ X X).hom = hopfBraiding μ[X] Δ[X] 𝒮[X] := by
  have h := (rightFold_antipode (Y := X) (Z := X) (β_ X X).hom).symm
  rw [← leftFold_antipode (rightFold (𝟙 X) (β_ X X).hom), ← mul_comul_eq_fold] at h
  have e : (𝒮[X] ⊗ₘ ((μ[X] ≫ Δ[X]) ⊗ₘ 𝒮[X])) = X ◁ (X ⊗ X) ◁ 𝒮[X] ≫ 𝒮[X] ▷ ((X ⊗ X) ⊗ X) ≫
      X ◁ (μ[X] ≫ Δ[X]) ▷ X := by
    rw [tensorHom_def', tensorHom_def', whiskerLeft_comp, Category.assoc, whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ Δ[X] ⊗≫ (X ◁ X ◁ 𝒮[X] ≫ Δ[X] ▷ (X ⊗ X)) ⊗≫ 𝒮[X] ▷ ((X ⊗ X) ⊗ X) ⊗≫
        X ◁ (μ[X] ≫ Δ[X]) ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] ⊗≫ 𝟙 _ := by
      rw [h, leftFold, rightFold]
      monoidal
    _ = _ := by
      rw [whisker_exchange, hopfBraiding, e, tensorHom_def', tensorHom_def]
      monoidal

end Hopf

/-- **The braiding of a BP Hopf algebra with itself**, by its structure maps. -/
theorem hasStructureMaps_braiding [BraidedCategory C] {H : BPHopfObj X} {mul unit comul counit
    antipode ribbon integral cointegral}
    (h : H.HasStructureMaps mul unit comul counit antipode ribbon integral cointegral) :
    (β_ X X).hom = hopfBraiding mul comul antipode := by
  let := H.hopf
  obtain ⟨rfl, -, rfl, -, rfl, -⟩ := h
  exact braiding_eq_hopfBraiding

end Supplements

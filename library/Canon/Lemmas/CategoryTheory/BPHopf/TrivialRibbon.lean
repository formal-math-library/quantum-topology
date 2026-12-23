/-
The braiding of a BP Hopf algebra with trivial ribbon morphism.
-/
import Canon.CategoryTheory.Monoidal.BPHopf
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# BP Hopf algebras with trivial ribbon morphism

If the ribbon morphism of a BP Hopf algebra is the identity, its copairing is the product of two
units, so the last axiom says that the braiding is its own inverse.  The ribbon morphism is the
identity as soon as it acts on both factors of the square alike.

## Main results

* `CategoryTheory.BPHopfObj.braiding_eq_inv`: the braiding is an involution.
* `CategoryTheory.BPHopfObj.ribbon_eq_id`: a criterion for trivial ribbon morphisms.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

section Unit

variable (u : 𝟙_ C ⟶ X)

theorem insert_units : ((λ_ X).inv ≫ u ▷ X ⊗ₘ (ρ_ X).inv ≫ X ◁ u) ≫ (α_ X X (X ⊗ X)).hom ≫
    X ◁ (α_ X X X).inv =
      (λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ≫ X ◁ ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u) := by
  rw [tensorHom_def]
  monoidal

/-- A morphism between two units may be made before they are put beside it. -/
theorem units_naturality {u : 𝟙_ C ⟶ X} {S : X ⟶ X} (hS : u ≫ S = u) (b : X ⊗ X ⟶ X ⊗ X) :
    ((λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ≫ X ◁ ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u)) ≫ (S ⊗ₘ b ⊗ₘ S) =
      b ≫ (λ_ (X ⊗ X)).inv ≫ u ▷ (X ⊗ X) ≫ X ◁ ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u) := by
  have h : u ▷ (X ⊗ X) ≫ X ◁ ((ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u) =
      𝟙_ C ◁ (ρ_ (X ⊗ X)).inv ≫ (u ⊗ₘ 𝟙 (X ⊗ X) ⊗ₘ u) := by
    rw [tensorHom_def]
    simp
  have e : (u ⊗ₘ b ⊗ₘ u) = 𝟙_ C ◁ b ▷ 𝟙_ C ≫ (u ⊗ₘ 𝟙 (X ⊗ X) ⊗ₘ u) := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [h]
  simp only [Category.assoc, tensorHom_comp_tensorHom, hS, Category.id_comp]
  rw [e, ← whiskerLeft_comp_assoc, ← rightUnitor_inv_naturality, whiskerLeft_comp_assoc,
    leftUnitor_inv_naturality_assoc]

end Unit

section Copairing

variable [MonObj X]

theorem monodromy_unit : monodromy ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = 𝟙 (X ⊗ X) := by
  have h : insertCopairing ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) =
      ((ρ_ X).inv ≫ X ◁ η[X]) ⊗ₘ ((λ_ X).inv ≫ η[X] ▷ X) := by
    simp [insertCopairing, tensorHom_def]
  rw [monodromy, h]
  simp

theorem leftCoaction_unit : leftCoaction ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) =
    (λ_ X).inv ≫ η[X] ▷ X := by
  have h : X ◁ η[X] ▷ X ≫ X ◁ μ[X] = X ◁ (λ_ X).hom := by
    rw [← whiskerLeft_comp, MonObj.one_mul]
  simp [leftCoaction, tensorHom_def, h]

theorem rightCoaction_unit : rightCoaction ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) =
    (ρ_ X).inv ≫ X ◁ η[X] := by
  have h : X ◁ η[X] ▷ X ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
      (α_ X (𝟙_ C) X).inv ≫ (ρ_ X).hom ▷ X := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  simp [rightCoaction, tensorHom_def', h]

/-- With two units for the copairing the composite of the last axiom is the inverse braiding. -/
theorem braidingComposite_unit [BraidedCategory C] {S : X ⟶ X} (hS : η[X] ≫ S = η[X]) :
    braidingComposite S ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = (β_ X X).inv := by
  have h := congrArg (· ≫ X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]))
    (units_naturality hS (β_ X X).inv)
  simp only [← insert_units] at h
  rw [braidingComposite, leftCoaction_unit, rightCoaction_unit, monodromy_unit, Category.id_comp,
    Category.comp_id]
  simpa using h

end Copairing

/-- **A BP Hopf algebra with trivial ribbon morphism has an involutive braiding.** -/
theorem braiding_eq_inv [BraidedCategory C] (H : BPHopfObj X) (h : H.ribbon.hom = 𝟙 X) :
    (β_ X X).hom = (β_ X X).inv := by
  let := H.hopf
  have hi : H.ribbon.inv = 𝟙 X := by
    rw [← H.ribbon.hom_inv_id, h, Category.id_comp]
  have hc : H.copairing = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
    rw [H.copairing_eq, h, hi, id_tensorHom_id, Category.comp_id, Category.id_comp]
    exact (BimonObj.one_comul X).trans MonObj.tensorObj.one_def
  rw [← H.braiding_eq, hc, braidingComposite_unit (HopfObj.one_antipode X)]

/-- **A ribbon morphism that acts alike on both factors is trivial.** -/
theorem ribbon_eq_id [BraidedCategory C] (H : BPHopfObj X)
    (h : X ◁ H.ribbon.hom = H.ribbon.hom ▷ X) : H.ribbon.hom = 𝟙 X := by
  let := H.hopf
  have e : X ◁ η[X] ≫ X ◁ H.ribbon.hom ≫ X ◁ ε[X] =
      X ◁ η[X] ≫ H.ribbon.hom ▷ X ≫ X ◁ ε[X] := by rw [h]
  rw [← whiskerLeft_comp, H.ribbon_counit, ← whiskerLeft_comp, BimonObj.one_counit,
    ← whisker_exchange, ← whiskerLeft_comp_assoc, BimonObj.one_counit] at e
  exact (cancel_epi (ρ_ X).hom).1 ((cancel_mono (ρ_ X).inv).1 (by simpa using e.symm))

end CategoryTheory.BPHopfObj

/-
Frobenius algebras from nondegenerate forms.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Frobenius algebras from nondegenerate forms

* `DefectTQFT.Walls.FormCopairing e c`: the copairing `c` is inverse to the pairing `μ ≫ e` of an
  algebra with a form `e`.
* `DefectTQFT.Walls.FormCopairing.central`: such a copairing commutes with the algebra.
* `DefectTQFT.Walls.FormCopairing.frobenius`: the Frobenius algebra of the form.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The pairing `μ ≫ e` and the copairing `c` satisfy both zigzag identities. -/
structure FormCopairing (A : C) [MonObj A] (e : A ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ A ⊗ A) : Prop where
  /-- The zigzag with the pairing on the left. -/
  zigzag_right : (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom = 𝟙 A
  /-- The zigzag with the pairing on the right. -/
  zigzag_left : (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom = 𝟙 A

/-- The comultiplication with the copairing on the left. -/
abbrev comulLeft (A : C) [MonObj A] (c : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

/-- The comultiplication with the copairing on the right. -/
abbrev comulRight (A : C) [MonObj A] (c : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A

variable {A : C} [MonObj A] {e : A ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ A ⊗ A}

/-- The copairing of a form commutes with the algebra. -/
theorem FormCopairing.central (h : FormCopairing A e c) : comulLeft A c = comulRight A c := by
  symm
  calc comulRight A c
      = comulRight A c ≫
          ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) ≫ (ρ_ A).hom) ▷ A := by
        rw [h.zigzag_left, id_whiskerRight, Category.comp_id]
    _ = 𝟙 _ ⊗≫ A ◁ c ⊗≫ (𝟙_ C ◁ μ[A] ≫ c ▷ A) ▷ A ⊗≫
          (A ◁ (μ[A] ≫ e)) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (A ◁ c) ≫ c ▷ (A ⊗ (A ⊗ A))) ⊗≫
          A ◁ ((A ◁ μ[A] ≫ μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ A ⊗≫ (A ◁ ((A ⊗ A) ◁ c)) ⊗≫
          A ◁ (((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ A ⊗≫ A ◁ ((A ⊗ A) ◁ c ≫ μ[A] ▷ (A ⊗ A)) ⊗≫
          A ◁ ((μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by monoidal
    _ = comulLeft A c ≫
          A ◁ ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom) := by
        rw [whisker_exchange]; monoidal
    _ = comulLeft A c := by rw [h.zigzag_right, whiskerLeft_id, Category.comp_id]

/-- The comultiplication and the form satisfy the right counit law. -/
theorem FormCopairing.comul_counit (h : FormCopairing A e c) :
    comulLeft A c ≫ A ◁ e = (ρ_ A).inv := by
  rw [← cancel_mono (ρ_ A).hom, Iso.inv_hom_id]
  simpa [comulLeft] using h.zigzag_left

/-- The comultiplication and the form satisfy the left counit law. -/
theorem FormCopairing.counit_comul (h : FormCopairing A e c) :
    comulLeft A c ≫ e ▷ A = (λ_ A).inv := by
  rw [h.central, ← cancel_mono (λ_ A).hom, Iso.inv_hom_id]
  simpa [comulRight] using h.zigzag_right

/-- The comultiplication of a form is coassociative. -/
theorem FormCopairing.comul_assoc (h : FormCopairing A e c) :
    comulLeft A c ≫ A ◁ comulLeft A c =
      comulLeft A c ≫ comulLeft A c ▷ A ≫ (α_ A A A).hom := by
  conv_lhs => arg 2; rw [h.central]
  conv_rhs => arg 1; rw [h.central]
  calc comulLeft A c ≫ A ◁ comulRight A c
      = 𝟙 _ ⊗≫ c ▷ A ⊗≫ A ◁ (μ[A] ▷ 𝟙_ C ≫ A ◁ c) ⊗≫ A ◁ (μ[A] ▷ A) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ (A ⊗ 𝟙_ C) ≫ (A ⊗ A) ◁ (A ◁ c)) ⊗≫
          A ◁ ((μ[A] ▷ A ≫ μ[A]) ▷ A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ c ⊗≫ c ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ ((A ◁ μ[A] ≫ μ[A]) ▷ A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, MonObj.mul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ c ⊗≫ (c ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ[A]) ▷ A ⊗≫
          A ◁ (μ[A] ▷ A) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The Frobenius algebra of a form with a copairing. -/
@[instance_reducible]
def FormCopairing.frobenius (h : FormCopairing A e c) : FrobeniusObj A where
  counit := e
  comul := comulLeft A c
  counit_comul := h.counit_comul
  comul_counit := h.comul_counit
  comul_assoc := h.comul_assoc
  mul_comul := by
    calc μ[A] ≫ comulLeft A c
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[A] ≫ c ▷ A) ⊗≫ A ◁ μ[A] ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ c ▷ (A ⊗ A) ⊗≫ A ◁ (A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ c ▷ (A ⊗ A) ⊗≫ A ◁ ((α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A]) ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
      _ = _ := by monoidal
  mul_comul' := by
    rw [h.central]
    calc μ[A] ≫ comulRight A c
        = 𝟙 _ ⊗≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ c) ⊗≫ μ[A] ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ c ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [MonObj.mul_assoc]; monoidal

end DefectTQFT.Walls

/-
The monad of an algebra in a braided category is a bimonad exactly for bialgebras.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Bimonad
import Mathlib.CategoryTheory.Monoidal.Bimon_

/-!
# Bimonads of bialgebras

The main examples of Bruguières and Virelizier are the endofunctors `A ⊗ ?` of a braided category,
for a bialgebra or Hopf algebra `A`, with the comonoidal structure
`(A ⊗ τ_{A,X} ⊗ Y)(Δ ⊗ X ⊗ Y)` and `ε`. Here `A` is an algebra and a coalgebra, and `A ⊗ ?` is shown
to be a bimonad exactly when `A` is a bialgebra.

## Main statements

* `Checks.HopfMonad.algebraMonad_isBimonad_iff`: `A ⊗ ?` is a bimonad exactly when `A` is a
  bialgebra.
-/

universe v u

namespace Checks.HopfMonad

open CategoryTheory MonoidalCategory Monad

open MonObj (one mul)

open ComonObj (comul counit)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The monad `A ⊗ ?` of an algebra `A`. -/
def algebraMonad (A : C) [MonObj A] : Monad C where
  toFunctor := tensorLeft A
  η :=
    { app := fun X => (λ_ X).inv ≫ one (X := A) ▷ X
      naturality := fun X Y f => by
        dsimp
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc] }
  μ :=
    { app := fun X => (α_ A A X).inv ≫ mul (X := A) ▷ X
      naturality := fun X Y f => by
        dsimp
        rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc] }
  assoc X := by
    dsimp
    calc
      _ = 𝟙 _ ⊗≫ ((α_ A A A).hom ≫ A ◁ mul ≫ mul) ▷ X := by monoidal
      _ = _ := by rw [← MonObj.mul_assoc]; monoidal
  left_unit X := by
    dsimp
    calc
      _ = 𝟙 _ ⊗≫ (one (X := A) ▷ A ≫ mul) ▷ X := by monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  right_unit X := by
    dsimp
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ one (X := A) ≫ mul) ▷ X := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal

variable [BraidedCategory C]

/-- The exchange of the middle factors is natural in the first factor. -/
@[reassoc]
theorem tensorμ_whiskerRight {A B : C} (f : A ⟶ B) (A' X Y : C) :
    f ▷ A' ▷ (X ⊗ Y) ≫ tensorμ B A' X Y = tensorμ A A' X Y ≫ f ▷ X ▷ (A' ⊗ Y) := by
  have h := tensorμ_natural_left f (𝟙 A') X Y
  rwa [tensorHom_id, id_whiskerRight, tensorHom_id] at h

/-- The exchange of the middle factors is natural in the second factor. -/
@[reassoc]
theorem tensorμ_whiskerLeft {A B : C} (f : A ⟶ B) (A' X Y : C) :
    (A' ◁ f) ▷ (X ⊗ Y) ≫ tensorμ A' B X Y = tensorμ A' A X Y ≫ (A' ⊗ X) ◁ f ▷ Y := by
  have h := tensorμ_natural_left (𝟙 A') f X Y
  rwa [id_tensorHom, id_whiskerRight, id_tensorHom] at h

/-- The comonoidal structure of `A ⊗ ?` for an algebra `A` that is a coalgebra:
`(A ⊗ τ_{A,X} ⊗ Y)(Δ ⊗ X ⊗ Y)` and the counit. -/
instance algebraOplaxMonoidal (A : C) [MonObj A] [ComonObj A] :
    (algebraMonad A).toFunctor.OplaxMonoidal where
  η := (ρ_ A).hom ≫ counit
  δ X Y := comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y
  δ_natural_left {X Y} f Z := by
    change (comul ▷ (X ⊗ Z) ≫ tensorμ A A X Z) ≫ (A ◁ f) ▷ (A ⊗ Z) =
      A ◁ (f ▷ Z) ≫ comul ▷ (Y ⊗ Z) ≫ tensorμ A A Y Z
    have h := tensorμ_natural_right A A f (𝟙 Z)
    rw [tensorHom_id, MonoidalCategory.whiskerLeft_id, tensorHom_id] at h
    rw [Category.assoc, ← h, whisker_exchange_assoc]
  δ_natural_right {Y Z} X f := by
    change (comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y) ≫ (A ⊗ X) ◁ (A ◁ f) =
      A ◁ (X ◁ f) ≫ comul ▷ (X ⊗ Z) ≫ tensorμ A A X Z
    have h := tensorμ_natural_right A A (𝟙 X) f
    rw [id_tensorHom, MonoidalCategory.whiskerLeft_id, id_tensorHom] at h
    rw [Category.assoc, ← h, whisker_exchange_assoc]
  oplax_associativity X Y Z := by
    change (comul ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ A A (X ⊗ Y) Z) ≫
        (comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y) ▷ (A ⊗ Z) ≫ (α_ (A ⊗ X) (A ⊗ Y) (A ⊗ Z)).hom =
      A ◁ (α_ X Y Z).hom ≫ (comul ▷ (X ⊗ Y ⊗ Z) ≫ tensorμ A A X (Y ⊗ Z)) ≫
        (A ⊗ X) ◁ (comul ▷ (Y ⊗ Z) ≫ tensorμ A A Y Z)
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← tensorμ_whiskerRight_assoc, ← tensorμ_whiskerLeft_assoc, associator_monoidal,
      whisker_exchange_assoc, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, ComonObj.comul_assoc]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  oplax_left_unitality X := by
    change (λ_ (A ⊗ X)).inv = A ◁ (λ_ X).inv ≫ (comul ▷ (𝟙_ C ⊗ X) ≫ tensorμ A A (𝟙_ C) X) ≫
      ((ρ_ A).hom ≫ counit) ▷ (A ⊗ X)
    have h := leftUnitor_monoidal A X
    rw [← rightUnitor_naturality, comp_whiskerRight, Category.assoc,
      ← tensorμ_whiskerRight_assoc, ← comp_whiskerRight_assoc, ComonObj.counit_comul,
      ← unitors_equal, ← cancel_mono (λ_ (A ⊗ X)).hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [← h, MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
    simp
  oplax_right_unitality X := by
    change (ρ_ (A ⊗ X)).inv = A ◁ (ρ_ X).inv ≫ (comul ▷ (X ⊗ 𝟙_ C) ≫ tensorμ A A X (𝟙_ C)) ≫
      (A ⊗ X) ◁ ((ρ_ A).hom ≫ counit)
    have h := rightUnitor_monoidal A X
    rw [← rightUnitor_naturality, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← tensorμ_whiskerLeft_assoc, ← comp_whiskerRight_assoc, ComonObj.comul_counit,
      ← unitors_equal, ← cancel_mono (ρ_ (A ⊗ X)).hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [← h, MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
    simp

/-- Composites with the exchange of the middle factors are equal only if the morphisms are. -/
theorem cancel_tensorμ {Z X₁ X₂ Y₁ Y₂ : C} {f g : Z ⟶ (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂} :
    f ≫ tensorμ X₁ X₂ Y₁ Y₂ = g ≫ tensorμ X₁ X₂ Y₁ Y₂ ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := eq_whisker h (tensorδ X₁ X₂ Y₁ Y₂)
  simpa using h'

variable (A : C) [MonObj A] [ComonObj A]

/-- The law of the unit and the comultiplication for two objects. -/
theorem unit_δ_iff (X Y : C) :
    (algebraMonad A).η.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ (algebraMonad A).toFunctor X Y =
        (algebraMonad A).η.app X ⊗ₘ (algebraMonad A).η.app Y ↔
      (one (X := A) ≫ comul) ▷ (X ⊗ Y) = ((λ_ (𝟙_ C)).inv ≫ (one ⊗ₘ one)) ▷ (X ⊗ Y) := by
  change ((λ_ (X ⊗ Y)).inv ≫ one ▷ (X ⊗ Y)) ≫ comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y =
    (((λ_ X).inv ≫ one ▷ X) ⊗ₘ ((λ_ Y).inv ≫ one ▷ Y)) ↔ _
  have h : ((λ_ X).inv ⊗ₘ (λ_ Y).inv) =
      (λ_ (X ⊗ Y)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (X ⊗ Y) ≫ tensorμ (𝟙_ C) (𝟙_ C) X Y := by
    rw [Iso.eq_inv_comp, tensor_left_unitality]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [← tensorHom_comp_tensorHom, h]
  simp only [Category.assoc]
  rw [← tensorμ_natural_left, cancel_epi, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    cancel_tensorμ]

/-- The law of the multiplication and the comultiplication for two objects. -/
theorem mul_δ_iff (X Y : C) :
    (algebraMonad A).μ.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ (algebraMonad A).toFunctor X Y =
        (algebraMonad A).map (Functor.OplaxMonoidal.δ (algebraMonad A).toFunctor X Y) ≫
          Functor.OplaxMonoidal.δ (algebraMonad A).toFunctor ((algebraMonad A).obj X)
            ((algebraMonad A).obj Y) ≫
              ((algebraMonad A).μ.app X ⊗ₘ (algebraMonad A).μ.app Y) ↔
      (mul (X := A) ≫ comul) ▷ (X ⊗ Y) =
        ((comul ⊗ₘ comul) ≫ tensorμ A A A A ≫ (mul ⊗ₘ mul)) ▷ (X ⊗ Y) := by
  change ((α_ A A (X ⊗ Y)).inv ≫ mul ▷ (X ⊗ Y)) ≫ comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y =
    A ◁ (comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y) ≫
      (comul ▷ ((A ⊗ X) ⊗ (A ⊗ Y)) ≫ tensorμ A A (A ⊗ X) (A ⊗ Y)) ≫
        (((α_ A A X).inv ≫ mul ▷ X) ⊗ₘ ((α_ A A Y).inv ≫ mul ▷ Y)) ↔ _
  have h : A ◁ (comul ▷ (X ⊗ Y) ≫ tensorμ A A X Y) ≫
        (comul ▷ ((A ⊗ X) ⊗ (A ⊗ Y)) ≫ tensorμ A A (A ⊗ X) (A ⊗ Y)) ≫
          (((α_ A A X).inv ≫ mul ▷ X) ⊗ₘ ((α_ A A Y).inv ≫ mul ▷ Y)) =
      (α_ A A (X ⊗ Y)).inv ≫
        (((comul ⊗ₘ comul) ≫ tensorμ A A A A ≫ (mul ⊗ₘ mul)) ▷ (X ⊗ Y)) ≫ tensorμ A A X Y := by
    have h₁ : (A ⊗ A) ◁ tensorμ A A X Y ≫ tensorμ A A (A ⊗ X) (A ⊗ Y) ≫
        ((α_ A A X).inv ⊗ₘ (α_ A A Y).inv) =
          (α_ (A ⊗ A) (A ⊗ A) (X ⊗ Y)).inv ≫ tensorμ A A A A ▷ (X ⊗ Y) ≫
            tensorμ (A ⊗ A) (A ⊗ A) X Y := by
      rw [Iso.eq_inv_comp, ← tensor_associativity_assoc, tensorHom_comp_tensorHom,
        Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
    have h₂ := tensorμ_natural_left (mul (X := A)) (mul (X := A)) X Y
    rw [← tensorHom_comp_tensorHom]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h₂, whisker_exchange_assoc, reassoc_of% h₁, whisker_exchange_assoc]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]
  rw [h]
  simp only [Category.assoc]
  rw [cancel_epi, ← comp_whiskerRight_assoc, cancel_tensorμ]

/-- The law of the unit and the counit. -/
theorem unit_counit_iff :
    (algebraMonad A).η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η (algebraMonad A).toFunctor = 𝟙 (𝟙_ C) ↔
      one (X := A) ≫ counit = 𝟙 (𝟙_ C) := by
  change ((λ_ (𝟙_ C)).inv ≫ one ▷ 𝟙_ C) ≫ (ρ_ A).hom ≫ counit = 𝟙 (𝟙_ C) ↔ _
  rw [Category.assoc, rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- The law of the multiplication and the counit. -/
theorem mul_counit_iff :
    (algebraMonad A).μ.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η (algebraMonad A).toFunctor =
        (algebraMonad A).map (Functor.OplaxMonoidal.η (algebraMonad A).toFunctor) ≫
          Functor.OplaxMonoidal.η (algebraMonad A).toFunctor ↔
      mul (X := A) ≫ counit = (counit ⊗ₘ counit) ≫ (λ_ (𝟙_ C)).hom := by
  change ((α_ A A (𝟙_ C)).inv ≫ mul ▷ 𝟙_ C) ≫ (ρ_ A).hom ≫ counit =
    A ◁ ((ρ_ A).hom ≫ counit) ≫ (ρ_ A).hom ≫ counit ↔ _
  have h : A ◁ ((ρ_ A).hom ≫ counit) ≫ (ρ_ A).hom ≫ counit =
      (α_ A A (𝟙_ C)).inv ≫ (ρ_ (A ⊗ A)).hom ≫ (counit ⊗ₘ counit) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← rightUnitor_naturality, unitors_equal, tensorHom_def', Category.assoc,
      ← rightUnitor_naturality]
    monoidal
  rw [h, Category.assoc, rightUnitor_naturality_assoc, cancel_epi, cancel_epi]

omit [BraidedCategory C] in
/-- Morphisms are equal if their tensor products with two unit objects are. -/
theorem whiskerRight_unit_unit_iff {X Y : C} {f g : X ⟶ Y} :
    f ▷ (𝟙_ C ⊗ 𝟙_ C) = g ▷ (𝟙_ C ⊗ 𝟙_ C) ↔ f = g := by
  rw [whiskerRight_tensor, whiskerRight_tensor, cancel_epi, cancel_mono, whiskerRight_iff,
    whiskerRight_iff]

/-- **The bimonads `A ⊗ ?`**: an algebra `A` that is a coalgebra gives a bimonad exactly when it is
a bialgebra. -/
theorem algebraMonad_isBimonad_iff :
    (algebraMonad A).IsBimonad ↔
      ∃ b : BimonObj A, b.toMonObj = ‹MonObj A› ∧ b.toComonObj = ‹ComonObj A› := by
  constructor
  · intro h
    refine ⟨{ mul_comul := ?_, one_comul := ?_, mul_counit := ?_, one_counit := ?_ }, rfl, rfl⟩
    · exact whiskerRight_unit_unit_iff.1 ((mul_δ_iff A _ _).1 (h.mul_δ (𝟙_ C) (𝟙_ C)))
    · exact whiskerRight_unit_unit_iff.1 ((unit_δ_iff A _ _).1 (h.unit_δ (𝟙_ C) (𝟙_ C)))
    · exact (mul_counit_iff A).1 h.mul_counit
    · exact (unit_counit_iff A).1 h.unit_counit
  · rintro ⟨b, rfl, rfl⟩
    exact
      { unit_δ := fun X Y => (unit_δ_iff A X Y).2 (by rw [BimonObj.one_comul]; rfl)
        unit_counit := (unit_counit_iff A).2 (BimonObj.one_counit A)
        mul_δ := fun X Y => (mul_δ_iff A X Y).2 (by rw [BimonObj.mul_comul])
        mul_counit := (mul_counit_iff A).2 (BimonObj.mul_counit A) }

end Checks.HopfMonad

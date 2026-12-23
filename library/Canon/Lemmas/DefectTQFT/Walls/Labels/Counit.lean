/-
The counit of a label with values in the product of the two algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bilinear

/-!
# The counit of a label over the pair

The counit of a Frobenius algebra `F` over `(A, B)`, spread by the copairings of `A` and `B`, is a
map of bimodules `F ⟶ A ⊗ B`.

* `DefectTQFT.Walls.labelCounit F`: this map.
* `DefectTQFT.Walls.labelCounit_actLeft`, `DefectTQFT.Walls.labelCounit_actRight`: it is a map of
  bimodules.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B] (F : FrobeniusAlgebraOver A B)

/-- The counit spread by the copairing of `B`: `x ↦ ε (x · b') b''`. -/
def rightCounit : F.obj ⟶ B :=
  (ρ_ F.obj).inv ≫ F.obj ◁ (η[B] ≫ Δ[B]) ≫ (α_ F.obj B B).inv ≫
    (F.bimodule.actRight ≫ ε[F.obj]) ▷ B ≫ (λ_ B).hom

/-- The counit spread by the copairing of `A`: `x ↦ a' ε (a'' · x)`. -/
def leftCounit : F.obj ⟶ A :=
  (λ_ F.obj).inv ≫ (η[A] ≫ Δ[A]) ▷ F.obj ≫ (α_ A A F.obj).hom ≫
    A ◁ (F.bimodule.actLeft ≫ ε[F.obj]) ≫ (ρ_ A).hom

/-- The counit spread by both copairings. -/
def labelCounit : F.obj ⟶ A ⊗ B :=
  (λ_ F.obj).inv ≫ (η[A] ≫ Δ[A]) ▷ F.obj ≫ (α_ A A F.obj).hom ≫
    A ◁ (F.bimodule.actLeft ≫ rightCounit F)

/-- The copairing of `B` may be used first. -/
theorem labelCounit_eq :
    labelCounit F = (ρ_ F.obj).inv ≫ F.obj ◁ (η[B] ≫ Δ[B]) ≫ (α_ F.obj B B).inv ≫
      (F.bimodule.actRight ≫ leftCounit F) ▷ B := by
  unfold labelCounit rightCounit leftCounit
  generalize η[A] ≫ Δ[A] = cA
  generalize η[B] ≫ Δ[B] = cB
  calc _ = 𝟙 _ ⊗≫ cA ▷ F.obj ⊗≫
        A ◁ (F.bimodule.actLeft ▷ 𝟙_ E ≫ F.obj ◁ cB) ⊗≫
          A ◁ ((F.bimodule.actRight ≫ ε[F.obj]) ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (cA ▷ (F.obj ⊗ 𝟙_ E) ≫ (A ⊗ A) ◁ (F.obj ◁ cB)) ⊗≫
          A ◁ ((F.bimodule.actLeft ▷ B ≫ F.bimodule.actRight) ▷ B) ⊗≫
            A ◁ (ε[F.obj] ▷ B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ cB ⊗≫ (cA ▷ (F.obj ⊗ B) ≫ (A ⊗ A) ◁ F.bimodule.actRight) ▷ B ⊗≫
          A ◁ ((F.bimodule.actLeft ≫ ε[F.obj]) ▷ B) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, F.bimodule.actLeft_actRight]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- Spreading by the copairing of `B` respects the action of `B`. -/
theorem rightCounit_actRight :
    F.bimodule.actRight ≫ rightCounit F = rightCounit F ▷ B ≫ μ[B] := by
  calc F.bimodule.actRight ≫ rightCounit F
      = 𝟙 _ ⊗≫ (F.bimodule.actRight ▷ 𝟙_ E ≫ F.obj ◁ (η[B] ≫ Δ[B])) ⊗≫
          (F.bimodule.actRight ≫ ε[F.obj]) ▷ B ⊗≫ 𝟙 _ := by
        unfold rightCounit; monoidal
    _ = 𝟙 _ ⊗≫ (F.obj ⊗ B) ◁ (η[B] ≫ Δ[B]) ⊗≫
          ((F.bimodule.actRight ▷ B ≫ F.bimodule.actRight) ≫ ε[F.obj]) ▷ B ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ ((ρ_ B).inv ≫ B ◁ (η[B] ≫ Δ[B]) ≫ (α_ B B B).inv ≫ μ[B] ▷ B) ⊗≫
          (F.bimodule.actRight ≫ ε[F.obj]) ▷ B ⊗≫ 𝟙 _ := by
        rw [show F.bimodule.actRight ▷ B ≫ F.bimodule.actRight =
            (α_ F.obj B B).hom ≫ F.obj ◁ μ[B] ≫ F.bimodule.actRight by
          rw [F.bimodule.actRight_mul, Iso.hom_inv_id_assoc]]
        monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ ((λ_ B).inv ≫ (η[B] ≫ Δ[B]) ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ⊗≫
          (F.bimodule.actRight ≫ ε[F.obj]) ▷ B ⊗≫ 𝟙 _ := by
        rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 _ ⊗≫ F.obj ◁ ((η[B] ≫ Δ[B]) ▷ B) ⊗≫
          ((F.obj ⊗ B) ◁ μ[B] ≫ (F.bimodule.actRight ≫ ε[F.obj]) ▷ B) ⊗≫ 𝟙 _ := by monoidal
    _ = rightCounit F ▷ B ≫ μ[B] := by
        rw [whisker_exchange]; unfold rightCounit; monoidal

/-- The spread counit respects the action of `A`. -/
theorem labelCounit_actLeft :
    F.bimodule.actLeft ≫ labelCounit F =
      A ◁ labelCounit F ≫ (α_ A A B).inv ≫ μ[A] ▷ B := by
  unfold labelCounit
  generalize rightCounit F = r
  calc _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ F.bimodule.actLeft ≫ (η[A] ≫ Δ[A]) ▷ F.obj) ⊗≫
        A ◁ (F.bimodule.actLeft ≫ r) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ F.obj) ⊗≫
        A ◁ ((α_ A A F.obj).hom ≫ A ◁ F.bimodule.actLeft ≫ F.bimodule.actLeft) ⊗≫
          A ◁ r ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ F.obj ⊗≫
        A ◁ (F.bimodule.actLeft ≫ r) ⊗≫ 𝟙 _ := by rw [← F.bimodule.mul_actLeft]; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ F.obj ⊗≫
        A ◁ (F.bimodule.actLeft ≫ r) ⊗≫ 𝟙 _ := by rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 _ ⊗≫ A ◁ ((η[A] ≫ Δ[A]) ▷ F.obj) ⊗≫
        (μ[A] ▷ (A ⊗ F.obj) ≫ A ◁ (F.bimodule.actLeft ≫ r)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The spread counit respects the action of `B`. -/
theorem labelCounit_actRight :
    F.bimodule.actRight ≫ labelCounit F =
      labelCounit F ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] := by
  unfold labelCounit
  generalize η[A] ≫ Δ[A] = cA
  calc _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ F.bimodule.actRight ≫ cA ▷ F.obj) ⊗≫
        A ◁ (F.bimodule.actLeft ≫ rightCounit F) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cA ▷ (F.obj ⊗ B) ⊗≫
        A ◁ ((α_ A F.obj B).hom ≫ A ◁ F.bimodule.actRight ≫ F.bimodule.actLeft) ⊗≫
          A ◁ rightCounit F ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cA ▷ (F.obj ⊗ B) ⊗≫ A ◁ (F.bimodule.actLeft ▷ B) ⊗≫
          A ◁ (F.bimodule.actRight ≫ rightCounit F) ⊗≫ 𝟙 _ := by
      rw [← F.bimodule.actLeft_actRight]; monoidal
    _ = _ := by rw [rightCounit_actRight]; monoidal

end DefectTQFT.Walls

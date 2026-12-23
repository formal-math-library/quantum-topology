/-
The coactions of a Frobenius algebra that its actions give.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Balanced

/-!
# Coactions from actions

Over a Δ-separable Frobenius algebra an action has a section, the coaction by the copairing.
After the action it gives the contraction with the regular action.

## Main results

* `DefectTQFT.coRight`, `DefectTQFT.coLeft`: the coactions.
* `DefectTQFT.coRight_act`, `DefectTQFT.act_coRight`, `DefectTQFT.coRight_natural` and their
  analogues from the left.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M' N N' : C}

/-- The coaction from the right that a right action gives through the copairing. -/
def coRight [MonObj A] [ComonObj A] (r : M ⊗ A ⟶ M) : M ⟶ M ⊗ A :=
  (ρ_ M).inv ≫ M ◁ (η[A] ≫ Δ[A]) ≫ (α_ M A A).inv ≫ r ▷ A

/-- The coaction from the left that a left action gives through the copairing. -/
def coLeft [MonObj A] [ComonObj A] (l : A ⊗ M ⟶ M) : M ⟶ A ⊗ M :=
  (λ_ M).inv ≫ (η[A] ≫ Δ[A]) ▷ M ≫ (α_ A A M).hom ≫ A ◁ l

section Natural

variable [MonObj A] [ComonObj A]

/-- The coaction is natural in maps linear for the right action. -/
@[reassoc]
theorem coRight_natural {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'} {f : M ⟶ M'}
    (hf : f ▷ A ≫ r' = r ≫ f) : f ≫ coRight r' = coRight r ≫ f ▷ A := by
  simp only [coRight, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, hf, comp_whiskerRight]

/-- The coaction is natural in maps linear for the left action. -/
@[reassoc]
theorem coLeft_natural {l : A ⊗ M ⟶ M} {l' : A ⊗ M' ⟶ M'} {f : M ⟶ M'}
    (hf : A ◁ f ≫ l' = l ≫ f) : f ≫ coLeft l' = coLeft l ≫ A ◁ f := by
  simp only [coLeft, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hf,
    MonoidalCategory.whiskerLeft_comp]

/-- The coaction of the second of two factors. -/
theorem coRight_actSecondRight (r : N ⊗ A ⟶ N) (M : C) :
    coRight (actSecondRight r M) = M ◁ coRight r ≫ (α_ M N A).inv := by
  simp only [coRight, actSecondRight]
  monoidal

/-- The coaction of the first of two factors. -/
theorem coLeft_actFirstLeft (l : A ⊗ M ⟶ M) (N : C) :
    coLeft (actFirstLeft l N) = coLeft l ▷ N ≫ (α_ A M N).hom := by
  simp only [coLeft, actFirstLeft]
  monoidal

variable [BraidedCategory C]

/-- The coaction of the first of two factors past the second. -/
theorem coRight_actFirstRight (ov : Bool) (r : M ⊗ A ⟶ M) (N : C) :
    coRight (actFirstRight ov r N) = coRight r ▷ N ≫ (α_ M A N).hom ≫
      M ◁ (crossLeftwards ov A N).inv ≫ (α_ M N A).inv := by
  have hn : (ρ_ N).inv ≫ N ◁ (η[A] ≫ Δ[A]) ≫ (crossLeftwards ov (A ⊗ A) N).hom =
      (λ_ N).inv ≫ (η[A] ≫ Δ[A]) ▷ N := by
    rw [BraidedCategory.crossLeftwards_naturality, BraidedCategory.crossLeftwards_unit]
    simp
  rw [BraidedCategory.crossLeftwards_tensor] at hn
  have h : (ρ_ N).inv ≫ N ◁ (η[A] ≫ Δ[A]) ≫ (α_ N A A).inv ≫ (crossLeftwards ov A N).hom ▷ A =
      (λ_ N).inv ≫ (η[A] ≫ Δ[A]) ▷ N ≫ (α_ A A N).hom ≫ A ◁ (crossLeftwards ov A N).inv ≫
        (α_ A N A).inv := by
    rw [← cancel_mono ((α_ A N A).hom ≫ A ◁ (crossLeftwards ov A N).hom ≫ (α_ A A N).inv)]
    simp only [Category.assoc]
    rw [hn]
    simp
  simp only [coRight, actFirstRight]
  calc
    _ = 𝟙 (M ⊗ N) ⊗≫ M ◁ ((ρ_ N).inv ≫ N ◁ (η[A] ≫ Δ[A]) ≫ (α_ N A A).inv ≫
          (crossLeftwards ov A N).hom ▷ A) ⊗≫ (r ▷ N) ▷ A := by monoidal
    _ = 𝟙 (M ⊗ N) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ⊗≫
        ((M ⊗ A) ◁ (crossLeftwards ov A N).inv ≫ r ▷ (N ⊗ A)) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Natural

variable [FrobeniusObj A] {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}

/-- Coacting on the left factor and acting on the right one is the contraction. -/
theorem coRight_contraction (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) :
    coRight r ▷ N ≫ (α_ M A N).hom ≫ M ◁ l = contraction r l := (contraction_eq r l).symm

/-- Coacting on the right factor and acting on the left one is the contraction. -/
theorem coLeft_contraction (r : M ⊗ A ⟶ M) (l : A ⊗ N ⟶ N) :
    M ◁ coLeft l ≫ (α_ M A N).inv ≫ r ▷ N = contraction r l := by
  simp only [coLeft, contraction, MonoidalCategory.tensorHom_def']
  monoidal

/-- The coaction is a section of the action. -/
@[reassoc]
theorem coRight_act (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) : coRight r ≫ r = 𝟙 M := by
  simp only [coRight, Category.assoc]
  rw [← mul_r, ← MonoidalCategory.whiskerLeft_comp_assoc, copairing_mul hA, one_r,
    Iso.inv_hom_id]

/-- The coaction from the left is a section of the action. -/
@[reassoc]
theorem coLeft_act (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one_l : η[A] ▷ N ≫ l = (λ_ N).hom)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) : coLeft l ≫ l = 𝟙 N := by
  simp only [coLeft, Category.assoc]
  rw [← mul_l, ← comp_whiskerRight_assoc, copairing_mul hA, one_l, Iso.inv_hom_id]

/-- The action followed by the coaction is the contraction with the multiplication. -/
@[reassoc]
theorem act_coRight (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) :
    r ≫ coRight r = contraction r μ[A] := by
  simp only [coRight, contraction, MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 (M ⊗ A) ⊗≫ (r ▷ 𝟙_ C ≫ M ◁ (η[A] ≫ Δ[A])) ⊗≫ r ▷ A := by monoidal
    _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ A ◁ (η[A] ≫ Δ[A]) ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) ▷ A := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ⊗≫
        r ▷ A := by
      rw [← mul_r]; monoidal
    _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ⊗≫
        r ▷ A := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = _ := by monoidal

/-- The action from the left followed by the coaction is the contraction with the
multiplication. -/
@[reassoc]
theorem act_coLeft (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) :
    l ≫ coLeft l = contraction μ[A] l := by
  simp only [coLeft, contraction, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 (A ⊗ N) ⊗≫ (𝟙_ C ◁ l ≫ (η[A] ≫ Δ[A]) ▷ N) ⊗≫ A ◁ l := by monoidal
    _ = 𝟙 (A ⊗ N) ⊗≫ (η[A] ≫ Δ[A]) ▷ (A ⊗ N) ⊗≫
        A ◁ ((α_ A A N).hom ≫ A ◁ l ≫ l) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (A ⊗ N) ⊗≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ N ⊗≫
        A ◁ l := by
      rw [← mul_l]; monoidal
    _ = 𝟙 (A ⊗ N) ⊗≫ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ N ⊗≫
        A ◁ l := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = _ := by monoidal

/-- A central element between the coaction and the action acts as itself. -/
theorem coLeft_whiskerRight_act (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) {f : A ⟶ A} (hf : IsCentralEnd f) :
    coLeft l ≫ f ▷ N ≫ l = actLeftBy l f := by
  simp only [coLeft, Category.assoc]
  rw [whisker_exchange_assoc]
  calc
    _ = 𝟙 N ⊗≫ ((η[A] ≫ Δ[A]) ≫ f ▷ A) ▷ N ⊗≫ ((α_ A A N).hom ≫ A ◁ l ≫ l) := by monoidal
    _ = 𝟙 N ⊗≫ ((η[A] ≫ Δ[A]) ≫ f ▷ A ≫ μ[A]) ▷ N ≫ l := by rw [← mul_l]; monoidal
    _ = _ := by
      rw [← hf.mul_right, ← Category.assoc (η[A] ≫ Δ[A]), copairing_mul hA, actLeftBy]
      monoidal

end DefectTQFT

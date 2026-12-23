import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The two halves of the universal property of a unit

A 2-morphism `η : 𝟙 a ⟶ f ≫ g` sends a 2-morphism `ψ : g ⟶ h` to `η ≫ f ◁ ψ`.  This map is
injective when some counit makes the zigzag on the side of `g` invertible, and surjective when
some, possibly different, counit makes the zigzag on the side of `f` invertible.  The two
counits may live on further copies of `g` and of `f`.

## Main results

* `CobordismGeneral.Universal.injective_comp_whiskerLeft_of_rightZigzag`
* `CobordismGeneral.Universal.surjective_comp_whiskerLeft_of_leftZigzag`
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismGeneral.Universal

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} {η : 𝟙 a ⟶ f ≫ g}

/-- With an invertible zigzag on the side of `g`, a 2-morphism out of `g` is determined by its
composite with `η`. -/
theorem injective_comp_whiskerLeft_of_rightZigzag {g₀ : b ⟶ a} (ε : g₀ ≫ f ⟶ 𝟙 b)
    [IsIso (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g)] (h : b ⟶ a) :
    Function.Injective fun ψ : g ⟶ h => η ≫ f ◁ ψ := by
  intro ψ ψ' e
  have key : ∀ χ : g ⟶ h, (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g) ≫ 𝟙 b ◁ χ =
      g₀ ◁ (η ≫ f ◁ χ) ≫ (α_ g₀ f h).inv ≫ ε ▷ h := fun χ => by
    calc (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g) ≫ 𝟙 b ◁ χ
        = g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ (ε ▷ g ≫ 𝟙 b ◁ χ) := by simp only [Category.assoc]
      _ = g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ((g₀ ≫ f) ◁ χ ≫ ε ▷ h) := by rw [← whisker_exchange]
      _ = _ := by bicategory
  have h₁ : 𝟙 b ◁ ψ = 𝟙 b ◁ ψ' := by
    rw [← cancel_epi (g₀ ◁ η ≫ (α_ g₀ f g).inv ≫ ε ▷ g), key, key]
    exact congrArg (fun x => g₀ ◁ x ≫ (α_ g₀ f h).inv ≫ ε ▷ h) e
  calc ψ = (λ_ g).inv ≫ 𝟙 b ◁ ψ ≫ (λ_ h).hom := by simp
    _ = ψ' := by rw [h₁]; simp

/-- With an invertible zigzag on the side of `f`, every 2-morphism from the identity into a
composite with `f` factors through `η`. -/
theorem surjective_comp_whiskerLeft_of_leftZigzag {f₁ : a ⟶ b} (ε : g ≫ f₁ ⟶ 𝟙 b)
    [IsIso (η ▷ f₁ ≫ (α_ f g f₁).hom ≫ f ◁ ε)] (h : b ⟶ a) :
    Function.Surjective fun ψ : g ⟶ h => η ≫ f ◁ ψ := by
  intro φ
  let M := η ▷ f₁ ≫ (α_ f g f₁).hom ≫ f ◁ ε
  let φ₁ : 𝟙 a ⟶ f₁ ≫ h := φ ≫ ((ρ_ f).inv ≫ inv M ≫ (λ_ f₁).hom) ▷ h
  refine ⟨(ρ_ g).inv ≫ g ◁ φ₁ ≫ (α_ g f₁ h).inv ≫ ε ▷ h ≫ (λ_ h).hom, ?_⟩
  show η ≫ f ◁ _ = φ
  calc η ≫ f ◁ ((ρ_ g).inv ≫ g ◁ φ₁ ≫ (α_ g f₁ h).inv ≫ ε ▷ h ≫ (λ_ h).hom)
      = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ φ₁) ⊗≫ (f ◁ ε) ▷ h ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ φ₁ ≫ η ▷ (f₁ ≫ h)) ⊗≫ (f ◁ ε) ▷ h ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = φ₁ ≫ ((λ_ f₁).inv ≫ M ≫ (ρ_ f).hom) ▷ h := by simp only [M]; bicategory
    _ = φ := by
      simp only [φ₁, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id_assoc,
        IsIso.inv_hom_id_assoc, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

end CobordismGeneral.Universal

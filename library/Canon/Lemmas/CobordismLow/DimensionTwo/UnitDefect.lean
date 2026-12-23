import Canon.Lemmas.Bicategory.GradedIdEndAction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Units of adjunctions and their counits

For an adjunction `f ⊣ g` with unit `η`, composing `η` with the 2-morphisms `f ⟶ h` gives every
2-morphism `𝟙 a ⟶ h ≫ g` exactly once. A counit with one triangle identity and a counit with the
other one are equal.

## Main results

* `CategoryTheory.Bicategory.Adjunction.unit_comp_whiskerRight_bijective`.
* `CategoryTheory.Bicategory.counit_eq_of_triangles`: two counits for the two triangle identities
  agree.
-/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- Composing the unit with the 2-morphisms out of the left adjoint gives each 2-morphism
`𝟙 a ⟶ h ≫ g` exactly once. -/
theorem unit_comp_whiskerRight_bijective {h : a ⟶ b} :
    Function.Bijective fun φ : f ⟶ h => adj.unit ≫ φ ▷ g := by
  have hb := ((Iso.homFromEquiv (Z := h) (λ_ f).symm).trans
    (adj.homEquiv₂ (g := 𝟙 a) (h := h))).bijective
  convert hb using 2 with φ
  simp [homEquiv₂_apply, Iso.homFromEquiv]

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- A counit with the left triangle identity and a counit with the right one are equal. -/
theorem counit_eq_of_triangles {η : 𝟙 a ⟶ f ≫ g} {ε₁ ε₂ : g ≫ f ⟶ 𝟙 b}
    (h₁ : leftZigzag η ε₁ = (λ_ f).hom ≫ (ρ_ f).inv)
    (h₂ : rightZigzag η ε₂ = (ρ_ g).hom ≫ (λ_ g).inv) : ε₁ = ε₂ := by
  calc
    ε₁ = 𝟙 _ ⊗≫ (rightZigzag η ε₂) ▷ f ⊗≫ ε₁ := by
      rw [h₂]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (ε₂ ▷ (g ≫ f) ≫ 𝟙 b ◁ ε₁) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ ((g ≫ f) ◁ ε₁ ≫ ε₂ ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η ε₁ ⊗≫ ε₂ := by
      bicategory
    _ = ε₂ := by
      rw [h₁]; bicategory

end CategoryTheory.Bicategory

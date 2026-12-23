import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Counits up to isomorphism

A 2-morphism `ε : g ≫ f₁ ⟶ 𝟙 b` whose zigzag with the unit of an adjunction `f ⊣ g` is
invertible is the counit, after an isomorphism of `f₁` with `f`.

## Main results

* `CobordismGeneral.Universal.exists_whiskerLeft_comp_counit_eq`
-/

universe w v u

open CategoryTheory Bicategory

namespace CobordismGeneral.Universal

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f f₁ : a ⟶ b} {g : b ⟶ a}
  (adj : Bicategory.Adjunction f g)

/-- **A 2-morphism with an invertible zigzag is the counit up to isomorphism.** -/
theorem exists_whiskerLeft_comp_counit_eq (ε : g ≫ f₁ ⟶ 𝟙 b)
    [IsIso (adj.unit ▷ f₁ ≫ (α_ f g f₁).hom ≫ f ◁ ε)] :
    ∃ θ : f₁ ⟶ f, IsIso θ ∧ g ◁ θ ≫ adj.counit = ε := by
  let θ : f₁ ⟶ f := (λ_ f₁).inv ≫ (adj.unit ▷ f₁ ≫ (α_ f g f₁).hom ≫ f ◁ ε) ≫ (ρ_ f).hom
  refine ⟨θ, inferInstance, ?_⟩
  calc g ◁ θ ≫ adj.counit
      = 𝟙 _ ⊗≫ (g ◁ adj.unit) ▷ f₁ ⊗≫ ((g ≫ f) ◁ ε ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
        simp only [θ]; bicategory
    _ = 𝟙 _ ⊗≫ (g ◁ adj.unit) ▷ f₁ ⊗≫ (adj.counit ▷ (g ≫ f₁) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ f₁ ⊗≫ ε ⊗≫ 𝟙 _ := by
        rw [rightZigzag]; bicategory
    _ = ε := by rw [adj.right_triangle]; bicategory

end CobordismGeneral.Universal

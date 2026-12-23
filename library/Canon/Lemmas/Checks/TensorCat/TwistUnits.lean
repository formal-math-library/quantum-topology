/-
The unit isomorphisms of a twisted graded monoidal category are determined by its unit object.
-/
import Canon.TensorCat.CocycleTwist

/-!
# The unit isomorphisms of a twist

In a monoidal category with unit object `𝟙` and isomorphism `ι : 𝟙 ⊗ 𝟙 ≅ 𝟙` the unit
isomorphisms `l` and `r` are the solutions of the equations `α ≫ (𝟙 ◁ l) = ι ▷ X` and
`r ▷ 𝟙 = α ≫ (X ◁ ι)`. For the twist of a graded monoidal category `C` by a 3-cocycle, with the
unit object and the isomorphism `ι` of `C` and the twisted associativity isomorphism, these
equations have exactly one solution each, and the solutions are the unit isomorphisms of the
twist, for every 3-cocycle, normalized or not.
-/

namespace Checks.TwistUnits

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading groupCohomology

universe w' w v u

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙` of the twist is that of `C`. -/
theorem twistLeftUnitor_unit (γ : Grading G C) {ω : G → G → G → kˣ} (hω : IsMulCocycle₃B ω) :
    (γ.twistLeftUnitor ω (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := by
  change (λ_ (𝟙_ C)).hom ≫ Twist.scale γ.proj γ.degrees (fun a => (((ω 1 1 a)⁻¹ : kˣ) : k)) _ = _
  rw [Twist.scale_of_proj_eq_id γ.proj γ.degrees (proj_comp_proj γ) (sum_degrees_proj γ) _
    (proj_one_unit γ), hω.map_one_one_one, inv_one, Units.val_one, one_smul, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left unit isomorphism of the twist is the only solution `l` of
`α ≫ (𝟙 ◁ l) = ι ▷ X`, with the twisted associativity isomorphism `α` and the isomorphism
`ι : 𝟙 ⊗ 𝟙 ≅ 𝟙` of `C`. -/
theorem eq_twistLeftUnitor_iff (γ : Grading G C) {ω : G → G → G → kˣ} (hω : IsMulCocycle₃B ω)
    (X : C) (l : 𝟙_ C ⊗ X ⟶ X) :
    l = (γ.twistLeftUnitor ω X).hom ↔
      (γ.twistAssociator ω (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ l = (λ_ (𝟙_ C)).hom ▷ X := by
  have h : (γ.twistAssociator ω (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (γ.twistLeftUnitor ω X).hom =
      (λ_ (𝟙_ C)).hom ▷ X := by
    have h₁ := @MonoidalCategory.triangle C _ (γ.twistMonoidal ω hω) (𝟙_ C) X
    have h₂ := @unitors_equal C _ (γ.twistMonoidal ω hω)
    rw [← twistLeftUnitor_unit γ hω]
    exact h₁.trans (congrArg (fun f => f ▷ X) h₂.symm)
  rw [← h, cancel_epi, whiskerLeft_iff]

/-- The right unit isomorphism of the twist is the only solution `r` of
`r ▷ 𝟙 = α ≫ (X ◁ ι)`, with the twisted associativity isomorphism `α` and the isomorphism
`ι : 𝟙 ⊗ 𝟙 ≅ 𝟙` of `C`. -/
theorem eq_twistRightUnitor_iff (γ : Grading G C) {ω : G → G → G → kˣ} (hω : IsMulCocycle₃B ω)
    (X : C) (r : X ⊗ 𝟙_ C ⟶ X) :
    r = (γ.twistRightUnitor ω X).hom ↔
      r ▷ 𝟙_ C = (γ.twistAssociator ω X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom := by
  have h : (γ.twistRightUnitor ω X).hom ▷ 𝟙_ C =
      (γ.twistAssociator ω X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom := by
    have h₁ := @MonoidalCategory.triangle C _ (γ.twistMonoidal ω hω) X (𝟙_ C)
    rw [← twistLeftUnitor_unit γ hω]
    exact h₁.symm
  rw [← h, whiskerRight_iff]

end Checks.TwistUnits

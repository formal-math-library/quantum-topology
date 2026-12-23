import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Lifts and strongly cocartesian arrows, with explicit hypotheses

Rules for composites of lifts and strongly cocartesian arrows whose bases are only equal.

## Main results

* `CategoryTheory.Functor.IsStronglyCocartesian.existsUnique_comp`: the universal property.
* `CategoryTheory.Functor.IsStronglyCocartesian.hom_ext`: cancellation.
-/

namespace CategoryTheory.Functor

variable {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] {p : 𝒳 ⥤ 𝒮} {R S T : 𝒮} {a b c : 𝒳}
  {f : R ⟶ S} {φ : a ⟶ b} {g : S ⟶ T} {f' : R ⟶ T}

/-- Composites of lifts. -/
theorem IsHomLift.comp_of_eq (h : p.IsHomLift f φ) {ψ : b ⟶ c} (h' : p.IsHomLift g ψ)
    (e : f ≫ g = f') : p.IsHomLift f' (φ ≫ ψ) :=
  e ▸ inferInstance

/-- Lifts of identities do not change the base. -/
theorem IsHomLift.comp_right_id (h : p.IsHomLift f φ) {U : 𝒮} {ψ : b ⟶ c}
    (h' : p.IsHomLift (𝟙 U) ψ) : p.IsHomLift f (φ ≫ ψ) :=
  IsHomLift.comp_lift_id_right' p f φ U ψ

/-- Lifts of identities do not change the base. -/
theorem IsHomLift.comp_left_id (h : p.IsHomLift f φ) {U : 𝒮} {ψ : c ⟶ a}
    (h' : p.IsHomLift (𝟙 U) ψ) : p.IsHomLift f (ψ ≫ φ) :=
  IsHomLift.comp_lift_id_left' p U ψ f φ

/-- Arrows factor through strongly cocartesian ones. -/
theorem IsStronglyCocartesian.existsUnique_comp (h : p.IsStronglyCocartesian f φ) (e : f ≫ g = f')
    {ψ : a ⟶ c} (h' : p.IsHomLift f' ψ) : ∃! χ : b ⟶ c, p.IsHomLift g χ ∧ φ ≫ χ = ψ :=
  IsStronglyCocartesian.universal_property p f φ g f' e.symm ψ

/-- Strongly cocartesian arrows are cancelled. -/
theorem IsStronglyCocartesian.hom_ext (h : p.IsStronglyCocartesian f φ) {ψ ψ' : b ⟶ c}
    (h₁ : p.IsHomLift g ψ) (h₂ : p.IsHomLift g ψ') (e : φ ≫ ψ = φ ≫ ψ') : ψ = ψ' :=
  IsStronglyCocartesian.ext p f φ g e

/-- An arrow whose composite with a strongly cocartesian one is such is strongly cocartesian. -/
theorem IsStronglyCocartesian.of_comp_of_eq (h : p.IsStronglyCocartesian f φ) (e : f ≫ g = f')
    {ψ : b ⟶ c} (h' : p.IsHomLift g ψ) {χ : a ⟶ c} (hχ : p.IsStronglyCocartesian f' χ)
    (e' : φ ≫ ψ = χ) : p.IsStronglyCocartesian g ψ := by
  subst e e'
  exact IsStronglyCocartesian.of_comp p (f := f) (φ := φ)

/-- Composites with strongly cocartesian arrows over identities. -/
theorem IsStronglyCocartesian.comp_right_id (h : p.IsStronglyCocartesian f φ) {U : 𝒮} {ψ : b ⟶ c}
    (h' : p.IsStronglyCocartesian (𝟙 U) ψ) : p.IsStronglyCocartesian f (φ ≫ ψ) := by
  obtain rfl : S = U := (IsHomLift.codomain_eq p f φ).symm.trans (IsHomLift.domain_eq p (𝟙 U) ψ)
  exact Category.comp_id f ▸ IsStronglyCocartesian.comp p

/-- Composites with strongly cocartesian arrows over identities. -/
theorem IsStronglyCocartesian.comp_left_id (h : p.IsStronglyCocartesian f φ) {U : 𝒮} {ψ : c ⟶ a}
    (h' : p.IsStronglyCocartesian (𝟙 U) ψ) : p.IsStronglyCocartesian f (ψ ≫ φ) := by
  obtain rfl : U = R := (IsHomLift.codomain_eq p (𝟙 U) ψ).symm.trans (IsHomLift.domain_eq p f φ)
  exact Category.id_comp f ▸ IsStronglyCocartesian.comp p

end CategoryTheory.Functor

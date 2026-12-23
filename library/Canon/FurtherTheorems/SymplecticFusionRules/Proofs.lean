/-
The classification of braided categories with the fusion rules of a symplectic group: proof.
-/
import Canon.Lemmas.FurtherTheorems.SymplecticFusionRules.Clauses
import Canon.FurtherTheorems.SymplecticFusionRules.Statements

/-!
# Braided categories with the fusion rules of a symplectic group: proof

* `FurtherTheorems.SymplecticFusionRules.classification_proved`: the braided categories with the
  fusion rules of `Sp(N)` and their parameters.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TubaWenzl

universe v u

namespace FurtherTheorems.SymplecticFusionRules

/-- **Classification of the braided categories with the fusion rules of a symplectic group** (Tuba
and Wenzl).

Route: Tuba–Wenzl, Theorem 9.4 and Corollary 9.5. Theorem 8.5, with Theorems 3.5 and 4.8, is
`TubaWenzl.classical_equivalence`; the parameters of Section 7.7 are those of
`TubaWenzl.exists_hasFamilyData_permissibleSymplectic`, written as a pair by
`FurtherTheorems.SymplecticFusionRules.exists_symplectic_parameters`; Propositions 9.1 and 9.2 are
`TubaWenzl.exists_marked_symplectic`; the symmetries of Section 7.8 are
`FurtherTheorems.SymplecticFusionRules.exists_braiding`; Theorem 9.3 is
`FurtherTheorems.SymplecticFusionRules.symplectic_isTensorEquivalent_iff`. Departures: the categories
come from quantum groups and from continuity in `q`, not from tangles; the value `d(X)` is computed
from the eigenvalues, so it is not needed to tell categories apart; the two simple summands of
`X ⊗ X` need no labels, since `FurtherTheorems.SymplecticFusionRules.false_of_exchange` rules out that
their eigenvalues are exchanged. -/
theorem classification_proved (m : ℕ) (hm : 2 ≤ m) :
    let ι := (Matrix.symplecticGroup (Fin m) ℂ).subtype
    let V : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
    let B := GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory
    let isVector : ∀ 𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B, 𝒞.C → Prop :=
      fun 𝒞 X => 𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X
    let eigenvalues : ∀ 𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B, 𝒞.C → ℂˣ → ℤˣ → Prop :=
      fun 𝒞 X q ε =>
        let r : ℂ := -q ^ (2 * m + 1)
        let γ : ℂ := if ε = 1 then 1 else Complex.I
        ∃ Y Z : 𝒞.C, Simple Y ∧ Simple Z ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)) ∧
          (∀ f, rSymbol ℂ X X Y f = (γ * q) • f) ∧
          (∀ f, rSymbol ℂ X X Z f = (-γ * (q : ℂ)⁻¹) • f) ∧
          ∀ f, rSymbol ℂ X X (𝟙_ 𝒞.C) f = (γ * r⁻¹) • f
    let allowed : ℂˣ → Prop := fun q => q = 1 ∨ q = -1 ∨ ¬ IsOfFinOrder q
    let c : ∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (_ : BraidedCategory 𝒞.C) (X : 𝒞.C),
        X ⊗ X ≅ X ⊗ X := fun _ b X => b.braiding X X
    (∀ (𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B) (X : 𝒞.C), isVector 𝒞 X →
      ∃ (q : ℂˣ) (ε : ℤˣ), eigenvalues 𝒞 X q ε ∧
        (¬ IsOfFinOrder q ∨ (q = 1 ∨ q = -1) ∧ ∃ d : ℤ, IsSelfDualityScalar ℂ X (d : ℂ))) ∧
    (∀ (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X : 𝒞.C) (X' : 𝒞'.C) (q : ℂˣ) (ε : ℤˣ),
      isVector 𝒞 X → isVector 𝒞' X' → eigenvalues 𝒞 X q ε → eigenvalues 𝒞' X' q ε →
      (q ^ 4 = 1 → ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided), IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')) ∧
    ∃ 𝒟 : ℂˣ → ℤˣ → BraidedCategorification.{0, 1, v, u} ℂ B,
      (∀ q ε, allowed q → ∃ X, isVector (𝒟 q ε) X ∧ eigenvalues (𝒟 q ε) X q ε) ∧
      ∀ E : Set ℂˣ, (∀ q, ∃! p, p ∈ E ∧ (p = q ∨ p = q⁻¹ ∨ p = -q ∨ p = -q⁻¹)) →
        ∀ 𝒞 : BraidedCategorification.{0, 1, v, u} ℂ B, ∃! p : ℂˣ × ℤˣ,
          (p.1 ∈ E ∧ allowed p.1) ∧ ∃ (b : BraidedCategory 𝒞.C) (X : 𝒞.C), isVector 𝒞 X ∧
            (c 𝒞 b X = c 𝒞 𝒞.braided X ∨ c 𝒞 b X = (c 𝒞 𝒞.braided X).symm ∨
              (c 𝒞 b X).hom = -(c 𝒞 𝒞.braided X).hom ∨
              (c 𝒞 b X).hom = -(c 𝒞 𝒞.braided X).inv) ∧
            IsBraidedEquivalent ℂ ({ 𝒞 with braided := b } : BraidedCategorification ℂ B).C
              (𝒟 p.1 p.2).C := by
  intro ι V B isVector eigenvalues allowed c
  refine ⟨fun 𝒞 X hX => exists_hasParameters hm 𝒞 hX,
    fun 𝒞 𝒞' X X' q ε hX hX' h h' _ => exists_equivalence hm 𝒞 𝒞' hX hX' h h', ?_⟩
  obtain ⟨𝒟, h𝒟⟩ := exists_family.{v, u} hm
  exact ⟨𝒟, h𝒟, fun E hE 𝒞 => existsUnique_parameters hm h𝒟 hE 𝒞⟩

end FurtherTheorems.SymplecticFusionRules

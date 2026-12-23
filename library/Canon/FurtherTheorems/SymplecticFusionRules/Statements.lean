/-
The classification of braided categories with the fusion rules of a symplectic group.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.RSymbol
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Braided categories with the fusion rules of a symplectic group

The part of the classification of Tuba and Wenzl that concerns the groups `Sp(N)`: the braided
tensor categories over the complex numbers with the Grothendieck semiring of `Sp(N)`, their
braiding eigenvalues, and the pairs `(q, ε)` that number them.
-/

open CategoryTheory MonoidalCategory Limits TensorCat TubaWenzl

universe v u

namespace FurtherTheorems.SymplecticFusionRules

/-- **Classification of the braided categories with the fusion rules of a symplectic group** (Tuba
and Wenzl). For `m` at least `2` take the group of symplectic `2m × 2m` matrices, which has rank `m`
and is `Sp(m)` in the source. The categories are the braided categorifications over `ℂ` of its
representation ring: semisimple rigid braided categories with simple unit object and an isomorphism
of Grothendieck rings that matches simple classes. In each of them `X` stands for the object of the
vector representation.

For a non-zero number `q` and a sign `ε` let `r` be `-q ^ (2 * m + 1)` and let `γ` be `1` if `ε` is
`1` and `i` if `ε` is `-1`. A category has the eigenvalues of `(q, ε)` when `X ⊗ X` is the direct
sum of the unit object and two simple objects `Y` and `Z`, and the braiding of `X` with itself acts
on `Y` by `γ * q`, on `Z` by `-γ * q⁻¹` and on the unit object by `γ * r⁻¹`.

1. Every category has the eigenvalues of a pair `(q, ε)` in which `q` is not a root of unity, or
   is `1` or `-1` while `d(X)` is an integer. The braiding need not be replaced for this.
2. Two categories with the eigenvalues of the same pair, and with the same `d(X)` if `q` is `1`,
   `-1`, `i` or `-i`, are braided equivalent, and the equivalence takes `X` to `X'`.
3. Call `q` allowed if it is `1`, `-1` or not a root of unity. For every allowed `q` and both signs
   `ε` there is a category `𝒟 q ε` with the eigenvalues of `(q, ε)`. Let `E` be a fundamental domain
   for `q ↦ q⁻¹` and `q ↦ -q`, a set with exactly one of the numbers `q`, `q⁻¹`, `-q`, `-q⁻¹` for
   each non-zero `q`. Then every category is braided equivalent to `𝒟 q ε` for exactly one pair
   with an allowed `q` in `E`, after its braiding `c` has been replaced by one whose value at `X`,
   `X` is `c`, the inverse of `c`, `-c` or the negative of the inverse.

Convention: the source's Sp(m), with 2m × 2m matrices; m = 1 is set apart by 9.1 (e), as `X ⊗ X` then has two summands and the count, as we formalise it, fails in Lean; categories that differ by the named changes of the braiding count as one, as E demands; semisimple categories are abelian; representations are polynomial.

See more: tuba-wenzl-braided p.29

Catalogue: qt-thm-w-part-tuba-wenzl-bcd-1 -/
theorem classification (m : ℕ) (hm : 2 ≤ m) :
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
  sorry

end FurtherTheorems.SymplecticFusionRules

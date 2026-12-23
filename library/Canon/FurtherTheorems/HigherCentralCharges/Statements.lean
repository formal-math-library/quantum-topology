import Canon.FrobeniusSchur.Indicator
import Canon.StandardForms.GaloisSignature
import Canon.TensorCat.DimensionSignature
import Canon.TensorCat.HigherGaussSum
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SuperWittGroup
import Canon.TensorCat.TwistPivotal
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Signatures of slightly degenerate categories and higher central charges: statements

The signature of the square root of the categorical dimension as a homomorphism on the super Witt
group, and the formula for the higher central charges of a modular category that need not be
pseudounitary.  The field of algebraic numbers is `algebraicClosure ℚ ℂ`.
-/

universe v u u₁

namespace FurtherTheorems.HigherCentralCharges

open CategoryTheory MonoidalCategory TensorCat StandardForms.GaloisSignature

/-- **The dimension signature on the super Witt group.**  For an automorphism `σ` of the algebraic
numbers let `ε_σ(C)` be the sign of `σ(√dim C)`.  The dimension of `sVec` is `2`, and the slightly
degenerate braided fusion categories are those with a braided embedding of `sVec` onto the Müger
centre.  There is exactly one homomorphism `I'` from the super Witt group to the group of
`±1`-valued functions on the Galois group with `I'([C])(σ) = ε_σ(C) ε_σ(sVec)` for every slightly
degenerate `C`; this is the sign of `σ(√dim C)` times that of `σ(√2)`.  So this product of signs
is the same for categories that are Witt equivalent over `sVec`, and it is multiplicative for the
tensor product over `sVec`.

Convention: a slightly degenerate category has a class for each embedding of `sVec` onto its Müger centre; morphisms form types in the universe of `ℂ` and the objects of the classified categories in the next one; the duals of `sVec` are any choice.

Catalogue: qt-thm-w-part-higher-central-charges-witt-1 -/
theorem existsUnique_superWittGroup_monoidHom_dimensionSignature :
    Nonempty (RightRigidCategory (SuperVec ℂ).1) ∧ ∀ [RightRigidCategory (SuperVec ℂ).1],
    globalDim ℂ (SuperVec ℂ).1 = 2 ∧
    (∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [IsFusion ℂ C], IsSlightlyDegenerate ℂ C ↔
        ∃ (e : (SuperVec ℂ).1 ⥤ C) (_ : e.Braided), IsBraidedFusionOver ℂ e) ∧
    (∃! I : SuperWittGroup.{0, 0} ℂ →* (Gal(algebraicClosure ℚ ℂ/ℚ) → ℤˣ),
      ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] (e : (SuperVec ℂ).1 ⥤ C)
        [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
        (he : e.essImage = mugerCenter C) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
        I (superWittClass ℂ e he) σ =
            dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 ∧
          I (superWittClass ℂ e he) σ =
            dimensionSignature σ C * algebraicSignature σ (Real.sqrt 2 : ℝ)) ∧
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] (e : (SuperVec ℂ).1 ⥤ C)
      [e.Braided] [e.Additive] [e.Linear ℂ] [e.Full] [e.Faithful]
      (D : Type 1) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] (f : (SuperVec ℂ).1 ⥤ D)
      [f.Braided] [f.Additive] [f.Linear ℂ] [f.Full] [f.Faithful]
      (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
      (IsSuperWittEquivalent ℂ e f →
        dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 =
          dimensionSignature σ D * dimensionSignature σ (SuperVec ℂ).1) ∧
      ∀ (P : Type u₁) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
        [BraidedCategory P] [RightRigidCategory P], IsSuperTensorProduct ℂ e f P →
        dimensionSignature σ P * dimensionSignature σ (SuperVec ℂ).1 =
          dimensionSignature σ C * dimensionSignature σ (SuperVec ℂ).1 *
            (dimensionSignature σ D * dimensionSignature σ (SuperVec ℂ).1) :=
  sorry

/-- **Higher central charges of a modular category.**  Let `C` be a modular category, with the
spherical structure of its ribbon structure `θ`, let `N` be its Frobenius–Schur exponent and `ζ` a
primitive `N`-th root of unity.  Let `n` be prime to `N`, and let `σ` be an automorphism of the
algebraic numbers with `σ⁻¹(ζ) = ζ^n`.  Then `τ_n ≠ 0`, and with `D > 0` the square root of
`dim C = ∑ d_X²` one has `ξ_n = sgn(σ(D)) σ(ξ_1) γ^n / σ²(γ^n)` for every complex cube root `γ` of
`ξ_1`.

Convention: a spherical structure on the braided category is given by its ribbon structure `θ`, and the pivotal structure of the exponent is `u ∘ θ`.

Catalogue: qt-thm-w-part-higher-central-charges-witt-2 -/
theorem higherCentralCharge_eq_algebraicSignature_mul {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular ℂ θ)
    (N : ℕ) (hN : letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
      N = FrobeniusSchur.exponent ℂ C)
    (ζ : algebraicClosure ℚ ℂ) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) (hn : IsCoprime n (N : ℤ))
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (hσ : σ⁻¹ ζ = ζ ^ n) :
    higherGaussSum ℂ θ n ≠ 0 ∧
    ∃ D : ℝ, 0 < D ∧ (D : ℂ) ^ 2 = premodularDim ℂ θ ∧
      ∃ hξ : higherCentralCharge θ 1 ∈ algebraicClosure ℚ ℂ,
        ∀ γ : ℂ, γ ^ 3 = higherCentralCharge θ 1 → ∃ hγ : γ ∈ algebraicClosure ℚ ℂ,
          higherCentralCharge θ n =
            ((algebraicSignature σ D : ℤ) : ℂ) * (σ ⟨_, hξ⟩ : algebraicClosure ℚ ℂ) *
              (γ ^ n / (σ (σ (⟨γ, hγ⟩ ^ n)) : algebraicClosure ℚ ℂ)) :=
  sorry

end FurtherTheorems.HigherCentralCharges

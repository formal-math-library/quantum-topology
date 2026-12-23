/-
The Alexander module of a tame knot carries a nonsingular Hermitian pairing.
-/
import Canon.Lemmas.Alexander.Blanchfield.KnotModule
import Canon.Lemmas.Alexander.Blanchfield.SeifertPairing

/-!
# The pairing of the Alexander module of a tame knot

The Alexander module of a tame knot is presented by `T V - Vᵀ` with `det (V - Vᵀ) = ± 1`.  So
`1 - T` is bijective on it, it has no additive torsion, and it carries a nonsingular Hermitian
pairing with values in the rational functions modulo the Laurent polynomials.

## Main results

* `LaurentPolynomial.exists_fractionRing_invert`: the involution of the rational functions.
* `Alexander.Module.exists_hermitian_pairing_of_isTameKnot`: the pairing.
-/

open LaurentPolynomial Metric

/-- The substitution `T ↦ T⁻¹` extends to the field of fractions of the Laurent polynomials. -/
theorem LaurentPolynomial.exists_fractionRing_invert {K : Type*} [Field K]
    [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] :
    ∃ σ : K →+* K, ∀ f, σ (algebraMap ℤ[T;T⁻¹] K f) = algebraMap ℤ[T;T⁻¹] K (invert f) :=
  ⟨(IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
      (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv).toRingHom,
    fun f => IsFractionRing.ringEquivOfRingEquiv_algebraMap
      (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv f⟩

namespace Alexander

/-- The Alexander module of a tame knot has no additive torsion. -/
theorem Module.eq_zero_of_zsmul_eq_zero_of_isTameKnot
    {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hZ : Knot.IsTameKnot Z) (x : ↥Zᶜ)
    (φ : FundamentalGroup ↥Zᶜ x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    {n : ℤ} (hn : n ≠ 0) {a : Alexander.Module φ hφ} (ha : n • a = 0) : a = 0 := by
  obtain ⟨r, V, hV, hP⟩ := Module.exists_seifert_presentation_of_isTameKnot hZ x φ hφ
  exact eq_zero_of_zsmul_eq_zero_of_seifertMatrix V hP hV hn ha

/-- **The pairing of the Alexander module of a tame knot.**  It is linear in the first variable,
Hermitian for the involution `σ` extending `T ↦ T⁻¹`, and its adjoint is a bijection onto the
conjugate-linear maps into the rational functions modulo the Laurent polynomials. -/
theorem Module.exists_hermitian_pairing_of_isTameKnot
    {Z : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hZ : Knot.IsTameKnot Z) (x : ↥Zᶜ)
    (φ : FundamentalGroup ↥Zᶜ x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] (σ : K →+* K)
    (hσ : ∀ f, σ (algebraMap ℤ[T;T⁻¹] K f) = algebraMap ℤ[T;T⁻¹] K (invert f)) :
    ∃ β : Alexander.Module φ hφ → Alexander.Module φ hφ → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
      (∀ a a' b, β (a + a') b = β a b + β a' b) ∧
      (∀ (f : ℤ[T;T⁻¹]) a b, β (f • a) b = f • β a b) ∧
      (∀ a b v, β a b = Submodule.mkQ _ v → β b a = Submodule.mkQ _ (σ v)) ∧
      (∀ a, (∀ b, β a b = 0) → a = 0) ∧
      ∀ ψ : Alexander.Module φ hφ → K ⧸ (1 : Submodule ℤ[T;T⁻¹] K),
        (∀ b b', ψ (b + b') = ψ b + ψ b') → (∀ (f : ℤ[T;T⁻¹]) b, ψ (f • b) = invert f • ψ b) →
          ∃ a, ∀ b, β a b = ψ b := by
  obtain ⟨r, V, hV, hP⟩ := Module.exists_seifert_presentation_of_isTameKnot hZ x φ hφ
  exact exists_hermitian_pairing_of_seifertMatrix V hP σ hσ hV

end Alexander

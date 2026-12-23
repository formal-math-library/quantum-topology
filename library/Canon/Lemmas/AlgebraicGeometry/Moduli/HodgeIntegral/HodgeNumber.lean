/-
The numbers of the recursions for polynomials in the Chern classes of the Hodge bundle.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Recursion
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The numbers of the recursions for the Chern classes of the Hodge bundle

The Chern classes `λ_j` of the Hodge bundle are polynomials in its Chern characters, so the numbers
of Mumford's recursion give a number for every polynomial in the `λ_j`.  That it is the Hodge
integral can be checked over the spaces of stable curves:
`GromovWitten.hodgeIntegral_eq_hodgeNumber_of_integral` in
`Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus`.

## Main definitions

* `GromovWitten.hodgeNumber`: the number for a polynomial in the `λ_j` against `∏ ψ_i^{d_i}`.

## Main results

* `GromovWitten.hodgeNumberLinear`: linearity in the polynomial.
* `GromovWitten.map_hodgeNumber`: naturality in the coefficients.
-/

noncomputable section

open Finset

namespace GromovWitten

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The number for a polynomial** `P(λ_1, λ_2, …)` against `∏_i ψ_i^{d_i}`, from those for the Chern
characters. -/
def hodgeNumber (g : ℕ) (d : Multiset ℕ) (P : MvPolynomial ℕ R) : R :=
  let Q := MvPolynomial.eval₂ MvPolynomial.C
    (fun j => MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)) P
  ∑ s ∈ Q.support, Q.coeff s * algebraMap ℚ R (hodgeCharNumber g (Finsupp.toMultiset s) d)

/-- The number as a linear form on polynomials in the Chern classes. -/
def hodgeNumberLinear (g : ℕ) (d : Multiset ℕ) : MvPolynomial ℕ R →ₗ[R] R :=
  (MvPolynomial.basisMonomials ℕ R).constr R
      (fun s => algebraMap ℚ R (hodgeCharNumber g (Finsupp.toMultiset s) d)) ∘ₗ
    (MvPolynomial.aeval (R := R)
      fun j => MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)).toLinearMap

/-- **The number is linear** in the polynomial. -/
theorem hodgeNumberLinear_apply (g : ℕ) (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    hodgeNumberLinear g d P = hodgeNumber g d P := by
  rw [hodgeNumberLinear, LinearMap.comp_apply, Module.Basis.constr_apply]
  simp only [AlgHom.toLinearMap_apply, MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
    hodgeNumber, smul_eq_mul]
  rfl

/-- The numbers add. -/
theorem hodgeNumber_add (g : ℕ) (d : Multiset ℕ) (P P' : MvPolynomial ℕ R) :
    hodgeNumber g d (P + P') = hodgeNumber g d P + hodgeNumber g d P' := by
  simp only [← hodgeNumberLinear_apply, map_add]

/-- The numbers of multiples. -/
theorem hodgeNumber_smul (g : ℕ) (d : Multiset ℕ) (x : R) (P : MvPolynomial ℕ R) :
    hodgeNumber g d (x • P) = x * hodgeNumber g d P := by
  simp only [← hodgeNumberLinear_apply, map_smul, smul_eq_mul]

/-- The numbers of products with a constant. -/
theorem hodgeNumber_C_mul (g : ℕ) (d : Multiset ℕ) (x : R) (P : MvPolynomial ℕ R) :
    hodgeNumber g d (MvPolynomial.C x * P) = x * hodgeNumber g d P := by
  rw [MvPolynomial.C_mul', hodgeNumber_smul]

/-- The numbers of finite sums. -/
theorem hodgeNumber_sum {ι : Type*} (g : ℕ) (d : Multiset ℕ) (s : Finset ι)
    (P : ι → MvPolynomial ℕ R) :
    hodgeNumber g d (∑ i ∈ s, P i) = ∑ i ∈ s, hodgeNumber g d (P i) := by
  simp only [← hodgeNumberLinear_apply, map_sum]

/-- The number of `1` is that of Witten and Kontsevich. -/
theorem hodgeNumber_one (g : ℕ) (d : Multiset ℕ) :
    hodgeNumber g d (1 : MvPolynomial ℕ R) = algebraMap ℚ R (psiNumber g d) := by
  have h : (MvPolynomial.basisMonomials ℕ R) 0 = (1 : MvPolynomial ℕ R) := by simp
  rw [← hodgeNumberLinear_apply, hodgeNumberLinear, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_one, ← h, Module.Basis.constr_basis, Finsupp.toMultiset_zero,
    hodgeCharNumber_zero]

/-- **A homomorphism carries a number to that of the image of the polynomial.** -/
theorem map_hodgeNumber {S : Type*} [CommRing S] [Algebra ℚ S] (φ : R →+* S) (g : ℕ)
    (d : Multiset ℕ) (P : MvPolynomial ℕ R) :
    φ (hodgeNumber g d P) = hodgeNumber g d (MvPolynomial.map φ P) := by
  classical
  have hφ : ∀ x : ℚ, φ (algebraMap ℚ R x) = algebraMap ℚ S x := fun x =>
    RingHom.congr_fun (RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) x
  have hsub : MvPolynomial.eval₂ MvPolynomial.C
      (fun j => MvPolynomial.map (algebraMap ℚ S) (chernClassPolynomial j))
      (MvPolynomial.map φ P) = MvPolynomial.map φ (MvPolynomial.eval₂ MvPolynomial.C
        (fun j => MvPolynomial.map (algebraMap ℚ R) (chernClassPolynomial j)) P) := by
    rw [MvPolynomial.eval₂_map]
    refine ((MvPolynomial.eval₂_comp_left (MvPolynomial.map φ) MvPolynomial.C _ P).trans ?_).symm
    congr 1
    · ext x : 1
      simp
    · funext j
      rw [Function.comp_apply, MvPolynomial.map_map,
        RingHom.ext_rat (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)]
  simp only [hodgeNumber, hsub]
  rw [Finset.sum_subset (MvPolynomial.support_map_subset φ _) fun s _ hs => by
    rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul], map_sum]
  simp only [MvPolynomial.coeff_map, map_mul, hφ]

end GromovWitten

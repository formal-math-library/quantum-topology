/-
Hodge integrals as integrals over the moduli spaces of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.HodgeIntegral

/-!
# Hodge integrals over the spaces of stable curves

The Hodge integral is linear in its polynomial, and for complex coefficients it is the integral over
`M̄_{g,n}` of the value of the polynomial at the Chern classes of the Hodge bundle, times the powers of
the classes `ψ_i`.

## Main results

* `GromovWitten.hodgeIntegralLinear`: linearity.
* `GromovWitten.psiIntegral_eq_integral`: the integral of powers of the classes `ψ_i`.
* `GromovWitten.hodgeIntegral_prod_eq_integral`: products of classes `λ_j`.
* `GromovWitten.hodgeIntegral_eq_integral`: polynomials in these classes.
-/

open Finset FurtherTheory MvPolynomial StableMappingClass.Moduli StableNodalCurve

noncomputable section

namespace GromovWitten

section Linear

variable {R : Type*} [CommRing R] [Algebra ℚ R] (g : ℕ) (d : Multiset ℕ)

/-- The Hodge integral as a linear form on polynomials in the Chern classes. -/
def hodgeIntegralLinear : MvPolynomial ℕ R →ₗ[R] R :=
  (basisMonomials ℕ R).constr R fun s => algebraMap ℚ R (monomialIntegral g s.toMultiset d)

/-- **The Hodge integral is linear** in its polynomial. -/
theorem hodgeIntegralLinear_apply (P : MvPolynomial ℕ R) :
    hodgeIntegralLinear g d P = hodgeIntegral g d P := by
  rw [hodgeIntegralLinear, Module.Basis.constr_apply]
  rfl

/-- Hodge integrals add. -/
theorem hodgeIntegral_add (P P' : MvPolynomial ℕ R) :
    hodgeIntegral g d (P + P') = hodgeIntegral g d P + hodgeIntegral g d P' := by
  simp only [← hodgeIntegralLinear_apply, map_add]

/-- Hodge integrals of multiples. -/
theorem hodgeIntegral_smul (x : R) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (x • P) = x * hodgeIntegral g d P := by
  simp only [← hodgeIntegralLinear_apply, map_smul, smul_eq_mul]

/-- Hodge integrals of products with a constant. -/
theorem hodgeIntegral_C_mul (x : R) (P : MvPolynomial ℕ R) :
    hodgeIntegral g d (C x * P) = x * hodgeIntegral g d P := by
  rw [C_mul', hodgeIntegral_smul]

/-- Hodge integrals of finite sums. -/
theorem hodgeIntegral_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial ℕ R) :
    hodgeIntegral g d (∑ i ∈ s, P i) = ∑ i ∈ s, hodgeIntegral g d (P i) := by
  simp only [← hodgeIntegralLinear_apply, map_sum]

/-- The Hodge integral of a monomial. -/
theorem hodgeIntegral_monomial (s : ℕ →₀ ℕ) (x : R) :
    hodgeIntegral g d (monomial s x) = x * algebraMap ℚ R (monomialIntegral g s.toMultiset d) := by
  have h : monomial s x = x • basisMonomials ℕ R s := by simp [smul_monomial]
  rw [h, hodgeIntegral_smul, ← hodgeIntegralLinear_apply, hodgeIntegralLinear,
    Module.Basis.constr_basis]

/-- The integral of `1` is an intersection number. -/
theorem hodgeIntegral_one :
    hodgeIntegral g d (1 : MvPolynomial ℕ R) = algebraMap ℚ R (psiIntegral g d) := by
  rw [← C_1, C_apply, hodgeIntegral_monomial, one_mul, Finsupp.toMultiset_zero, psiIntegral]

end Linear

variable {g n : ℕ}

/-- **The intersection numbers** are the integrals over `M̄_{g,n}` of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem psiIntegral_eq_integral (k : Fin n → ℕ) :
    (psiIntegral g (univ.val.map k) : ℂ) =
      DeligneMumford.integral g n (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod := by
  have := monomialIntegral_eq_integral (isHodgeClasses_hodgeClass g n) [] k
  rwa [List.map_nil, List.prod_nil, one_mul] at this

/-- A product of variables as a monomial. -/
theorem prod_map_X_eq_monomial {R : Type*} [CommSemiring R] (l : List ℕ) :
    (l.map X).prod = (monomial (Multiset.toFinsupp (l : Multiset ℕ)) 1 : MvPolynomial ℕ R) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, X, monomial_mul, one_mul, ← Multiset.cons_coe,
      ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

/-- **The Hodge integral of a product of classes** `λ_j` is the integral over `M̄_{g,n}` of these
Chern classes of the Hodge bundle and of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem hodgeIntegral_prod_eq_integral {c : ℕ → ComplexCohomology (Moduli g n)}
    (hc : IsHodgeClasses c) (l : List ℕ) (k : Fin n → ℕ) :
    hodgeIntegral g (univ.val.map k) (l.map X).prod = DeligneMumford.integral g n
      ((l.map c).prod * (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  rw [prod_map_X_eq_monomial, hodgeIntegral_monomial, one_mul, Multiset.toFinsupp_toMultiset,
    ← monomialIntegral_eq_integral hc, eq_ratCast]

/-- **The Hodge integral of a polynomial** in the classes `λ_j` is the integral over `M̄_{g,n}` of
this polynomial in the Chern classes of the Hodge bundle and of `ψ_1^{k_1} ⋯ ψ_n^{k_n}`. -/
theorem hodgeIntegral_eq_integral (P : MvPolynomial ℕ ℂ) (k : Fin n → ℕ) :
    hodgeIntegral g (univ.val.map k) P = DeligneMumford.integral g n
      ((aeval (hodgeClass g n) P : evenRing (Moduli g n)).1 *
        (List.ofFn fun i => DeligneMumford.psi i ^ k i).prod) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s x =>
    obtain ⟨l, hl⟩ := Quot.exists_rep s.toMultiset
    have hs : monomial s x = C x * (l.map X).prod := by
      rw [prod_map_X_eq_monomial, C_mul_monomial, mul_one]
      exact congrArg (monomial · x) ((Finsupp.toMultiset_toFinsupp s).symm.trans
        (congrArg _ hl.symm))
    have hP : (aeval (hodgeClass g n) (monomial s x) : evenRing (Moduli g n)).1 =
        x • (l.map fun j => (hodgeClass g n j).1).prod := by
      rw [hs, map_mul, ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def, Subalgebra.coe_smul,
        map_list_prod, List.map_map, SubmonoidClass.coe_list_prod, List.map_map]
      simp only [Function.comp_def, aeval_X]
    rw [hP, smul_mul_assoc, map_smul, hs, hodgeIntegral_C_mul,
      hodgeIntegral_prod_eq_integral (isHodgeClasses_hodgeClass g n), smul_eq_mul]
  | add P Q hP hQ =>
    rw [hodgeIntegral_add, hP, hQ, map_add, Subalgebra.coe_add, add_mul, map_add]

end GromovWitten

/-
Divisibility by constants in Laurent polynomial rings.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Constants dividing a product with `1 - u T²`

If a constant `ρ` divides every coefficient of `(1 - u T²) f`, it divides every coefficient of
`f`.  So in a free module over the Laurent polynomials a vector which `T - T⁻¹` moves into the
multiples of a constant is itself such a multiple.

* `DAHA.RankOne.C_dvd_of_C_dvd_one_sub_mul`
* `DAHA.RankOne.exists_C_smul_eq_of_sub_smul`
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

namespace DAHA.RankOne

variable {R : Type*} [CommRing R]

/-- A constant dividing `(1 - u T²) f` divides `f`. -/
theorem C_dvd_of_C_dvd_one_sub_mul {ρ u : R} {f : R[T;T⁻¹]}
    (h : C ρ ∣ (1 - C u * T 2) * f) : C ρ ∣ f := by
  let π : R →+* R ⧸ Ideal.span {ρ} := Ideal.Quotient.mk _
  obtain ⟨g, hg⟩ := h
  have hcoef : ∀ i : ℤ, π (f.coeff i) = π u * π (f.coeff (i - 2)) := fun i => by
    have h1 := congrArg (fun x : R[T;T⁻¹] => π (x.coeff i)) hg
    have e1 : ((1 - C u * T 2) * f).coeff i = f.coeff i - u * f.coeff (i - 2) := by
      rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (i - 2) (fun _ _ => by omega)]
    have e2 : (C ρ * g).coeff i = ρ * g.coeff i := by
      rw [← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff i (fun _ _ => by omega)]
    have hρ : π ρ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ρ)
    simp only [e1, e2, map_sub, map_mul, hρ, zero_mul] at h1
    exact sub_eq_zero.1 h1
  obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, ∀ i < lo, f.coeff i = 0 := by
    refine ⟨-((f.coeff.support.sup fun i => (-i).toNat : ℕ) : ℤ), fun i hi => ?_⟩
    by_contra hne
    have := Finset.le_sup (f := fun i : ℤ => (-i).toNat) (Finsupp.mem_support_iff.2 hne)
    omega
  have hzero : ∀ (n : ℕ) (i : ℤ), i < lo + n → π (f.coeff i) = 0 := fun n => by
    induction n with
    | zero => exact fun i hi => by rw [hlo i (by omega), map_zero]
    | succ n ih =>
      intro i hi
      rw [hcoef i, ih (i - 2) (by omega), mul_zero]
  have hdvd : ∀ i, ρ ∣ f.coeff i := fun i => Ideal.mem_span_singleton.1 <|
    Ideal.Quotient.eq_zero_iff_mem.1 (hzero ((i - lo).toNat + 1) i (by omega))
  choose w hw using hdvd
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Finset.dvd_sum fun i _ => ⟨C (w i) * T i, ?_⟩
  rw [LaurentPolynomial.single_eq_C_mul_T, ← mul_assoc, ← map_mul, ← hw]

/-- In a free module a vector moved by `T - T⁻¹` into the multiples of a constant is one. -/
theorem exists_C_smul_eq_of_sub_smul {V : Type*} [AddCommGroup V] [Module R[T;T⁻¹] V]
    [Module.Free R[T;T⁻¹] V] {ρ : R} {v v' : V}
    (h : (T 1 - T (-1) : R[T;T⁻¹]) • v = (C ρ : R[T;T⁻¹]) • v') :
    ∃ w : V, (C ρ : R[T;T⁻¹]) • w = v := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := R[T;T⁻¹]) (M := V)
  have hdvd : ∀ i, C ρ ∣ b.repr v i := fun i => by
    refine C_dvd_of_C_dvd_one_sub_mul (u := 1) ⟨-(T 1) * b.repr v' i, ?_⟩
    have h1 := congrArg (fun x => b.repr x i) h
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    have hT : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← LaurentPolynomial.T_add]; simp
    rw [show (T 2 : R[T;T⁻¹]) = T 1 * T 1 by rw [← LaurentPolynomial.T_add]; rfl, map_one]
    linear_combination (-T 1) * h1 - b.repr v i * hT
  choose w hw using hdvd
  refine ⟨∑ i ∈ (b.repr v).support, w i • b i, ?_⟩
  conv_rhs => rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← hw]

end DAHA.RankOne

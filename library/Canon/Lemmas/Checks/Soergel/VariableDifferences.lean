import Canon.Lemmas.Checks.UniversalFactorization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Products of differences of variables

Over any commutative ring a difference of two variables is no zero divisor, and a polynomial that
is divisible by several such differences, none of which begins with the last variable of another,
is divisible by their product.  So it vanishes if it is homogeneous of smaller degree.

## Main results

* `Checks.VariableDifferences.prod_X_sub_X_dvd`.
* `Checks.VariableDifferences.eq_zero_of_prod_X_sub_X_dvd`.
-/

open MvPolynomial

namespace Checks.VariableDifferences

variable {k σ : Type*} [CommRing k]

/-- A difference of two variables is no zero divisor. -/
theorem X_sub_X_mem_nonZeroDivisors {s t : σ} (h : s ≠ t) :
    (X s - X t : MvPolynomial σ k) ∈ nonZeroDivisors (MvPolynomial σ k) := by
  refine mem_nonZeroDivisors_iff_left.mpr fun p hp => ?_
  have hmem : p ∈ coeffsIn σ (⊥ : Submodule k k) :=
    UniversalFactorization.mem_coeffsIn_of_sub_mul h.symm (hp ▸ zero_mem _)
  exact MvPolynomial.ext _ _ fun m => by simpa using hmem m

/-- A polynomial that vanishes when one variable is replaced by another is a multiple of their
difference. -/
theorem X_sub_X_dvd [DecidableEq σ] {s t : σ} {F : MvPolynomial σ k}
    (h : aeval (fun u => if u = s then (X t : MvPolynomial σ k) else X u) F = 0) :
    X s - X t ∣ F := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span {(X s - X t : MvPolynomial σ k)})
  have hst : π (X t) = π (X s) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      (neg_sub (X s) (X t : MvPolynomial σ k) ▸ neg_mem (Ideal.mem_span_singleton_self _))
  have hπ : π.comp (aeval fun u => if u = s then (X t : MvPolynomial σ k) else X u) = π :=
    algHom_ext fun u => by
      rw [AlgHom.comp_apply, aeval_X]
      split_ifs with hu
      · rw [hu, hst]
      · rfl
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun hπ F).symm.trans ((congrArg π h).trans (map_zero π))

/-- A common multiple of differences of variables is a multiple of their product. -/
theorem prod_X_sub_X_dvd [DecidableEq σ] {Q : Finset (σ × σ)} {F : MvPolynomial σ k}
    (hQ : ∀ q ∈ Q, ∀ q' ∈ Q, q.1 ≠ q'.2) (h : ∀ q ∈ Q, X q.1 - X q.2 ∣ F) :
    ∏ q ∈ Q, (X q.1 - X q.2) ∣ F := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q hq ih =>
    obtain ⟨G, hG⟩ := ih (fun q hq q' hq' => hQ q (Finset.mem_insert_of_mem hq) q'
      (Finset.mem_insert_of_mem hq')) fun q hq => h q (Finset.mem_insert_of_mem hq)
    let π : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := aeval fun u => if u = q.1 then X q.2 else X u
    have hF : π F = 0 := by
      obtain ⟨H, hH⟩ := h q (Finset.mem_insert_self q Q)
      rw [hH, map_mul, map_sub, aeval_X, aeval_X, if_pos rfl,
        if_neg (hQ q (Finset.mem_insert_self q Q) q (Finset.mem_insert_self q Q)).symm, sub_self,
        zero_mul]
    rw [hG, map_mul, map_prod] at hF
    have hG' : π G = 0 := by
      refine (mul_left_mem_nonZeroDivisors_eq_zero_iff (prod_mem fun q' hq' => ?_)).mp hF
      have h1 := hQ q (Finset.mem_insert_self q Q) q' (Finset.mem_insert_of_mem hq')
      have h2 := hQ q' (Finset.mem_insert_of_mem hq') q' (Finset.mem_insert_of_mem hq')
      rw [map_sub, aeval_X, aeval_X, if_neg h1.symm]
      split_ifs with h3
      · exact X_sub_X_mem_nonZeroDivisors fun h4 => hq (by rwa [Prod.ext h3.symm h4])
      · exact X_sub_X_mem_nonZeroDivisors h2
    rw [Finset.prod_insert hq, hG, mul_comm (X q.1 - X q.2)]
    exact mul_dvd_mul_left _ (X_sub_X_dvd hG')

/-- A product of differences of variables is homogeneous. -/
theorem isWeightedHomogeneous_prod_X_sub_X (Q : Finset (σ × σ)) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (∏ q ∈ Q, (X q.1 - X q.2 : MvPolynomial σ k))
      (2 * Q.card) := by
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact IsWeightedHomogeneous.prod _ _ _ fun q _ =>
    (isWeightedHomogeneous_X k _ _).sub (isWeightedHomogeneous_X k _ _)

/-- A homogeneous polynomial of at most the degree of a product of differences of variables that
divides it is a scalar multiple of the product. -/
theorem exists_eq_C_mul_of_prod_X_sub_X_dvd {Q : Finset (σ × σ)} {F : MvPolynomial σ k} {d : ℤ}
    (hF : F.IsWeightedHomogeneous (fun _ => (2 : ℤ)) d) (hd : d ≤ 2 * Q.card)
    (h : ∏ q ∈ Q, (X q.1 - X q.2) ∣ F) : ∃ c, F = C c * ∏ q ∈ Q, (X q.1 - X q.2) := by
  classical
  obtain ⟨G, hG⟩ := h
  have hQ := isWeightedHomogeneous_prod_X_sub_X (k := k) Q
  refine ⟨G.coeff 0, sub_eq_zero.mp ?_⟩
  by_contra hne
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hne
  have hm' : Finsupp.weight (fun _ => (2 : ℤ)) m ≤ 2 * Q.card := by
    by_cases h1 : F.coeff m = 0
    · rw [coeff_sub, h1, coeff_C_mul, zero_sub, neg_ne_zero] at hm
      exact (hQ (right_ne_zero_of_mul hm)).le
    · exact (hF h1).trans_le hd
  rw [hG, mul_comm (C _), ← mul_sub, coeff_mul] at hm
  obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [← Finset.mem_antidiagonal.mp hx, map_add, hQ (left_ne_zero_of_mul hx')] at hm'
  have h0 : x.2 = 0 := by
    by_contra h0
    obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp h0
    have h1 : (2 : ℤ) ≤ Finsupp.weight (fun _ => (2 : ℤ)) x.2 := by
      rw [Finsupp.weight_apply]
      refine le_trans ?_ (Finset.single_le_sum (f := fun s => x.2 s • (2 : ℤ))
        (fun s _ => nsmul_nonneg (by norm_num) _) (Finsupp.mem_support_iff.mpr hs))
      rw [nsmul_eq_mul]
      have : 1 ≤ x.2 s := Nat.one_le_iff_ne_zero.mpr hs
      omega
    omega
  exact right_ne_zero_of_mul hx' (by rw [h0, coeff_sub, coeff_zero_C, sub_self])

/-- A homogeneous polynomial of smaller degree than a product of differences of variables that
divides it is zero. -/
theorem eq_zero_of_prod_X_sub_X_dvd {Q : Finset (σ × σ)} {F : MvPolynomial σ k} {d : ℤ}
    (hF : F.IsWeightedHomogeneous (fun _ => (2 : ℤ)) d) (hd : d < 2 * Q.card)
    (h : ∏ q ∈ Q, (X q.1 - X q.2) ∣ F) : F = 0 := by
  obtain ⟨c, rfl⟩ := exists_eq_C_mul_of_prod_X_sub_X_dvd hF hd.le h
  by_contra hne
  have h1 := (isWeightedHomogeneous_C (fun _ : σ => (2 : ℤ)) c).mul
    (isWeightedHomogeneous_prod_X_sub_X (k := k) Q)
  have := hF.inj_right hne h1
  omega

end Checks.VariableDifferences

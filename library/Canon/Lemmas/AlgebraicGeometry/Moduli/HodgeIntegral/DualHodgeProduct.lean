/-
Integrals of products of dual Hodge polynomials.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Dimension
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Vanishing

/-!
# Products of dual Hodge polynomials

If `u v = 1` then `Λ^∨(u) = u^g ∑_{i ≤ g} (-v)^i λ_i`, and in the integrals the sum may run over
all `i`, the classes above the genus vanishing.  So the integral of a product of dual Hodge
polynomials is the product of the `u^g` times the part of the right degree of one exponential of
Chern characters, whose weights are the sums of those of the factors.

## Main results

* `GromovWitten.hodgeNumber_prod_dualHodgePolynomial_eq_taylorPart`.
-/

noncomputable section

open Finset MvPolynomial SplitProduct
open scoped Nat

namespace GromovWitten

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
/-- The constant sequence is exponential along zero. -/
theorem isExponentialSequence_one :
    IsExponentialSequence (fun _ => (0 : A)) fun j => if j = 0 then 1 else 0 where
  zero := if_pos rfl
  recursion M := by
    simp only [map_zero, zero_mul, sum_const_zero]
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    · simp [hM]

/-- Too high a degree integrates to zero against any class. -/
theorem hodgeNumber_mul_eq_zero (g : ℕ) (d : Multiset ℕ) {P : MvPolynomial ℕ A} {k : ℕ}
    (hP : IsWeightedHomogeneous (id : ℕ → ℕ) P k) (h : 3 * g + d.card < d.sum + k + 3)
    (Q : MvPolynomial ℕ A) : hodgeNumber g d (P * Q) = 0 := by
  rw [Q.as_sum, mul_sum, hodgeNumber_sum]
  exact sum_eq_zero fun s _ => hodgeNumber_eq_zero g d
    (hP.mul (isWeightedHomogeneous_monomial (id : ℕ → ℕ) s _ rfl)) (by omega)

/-- A dual Hodge polynomial as a sum up to any degree, the classes above the genus vanishing. -/
theorem hodgeNumber_dualHodgePolynomial_mul
    (h : ∀ g i d, g < i → hodgeNumber g d (X i : MvPolynomial ℕ ℚ) = 0)
    {u v : A} (huv : u * v = 1) {g N : ℕ} (hN : g ≤ N) (d : Multiset ℕ) (Q : MvPolynomial ℕ A) :
    hodgeNumber g d (dualHodgePolynomial g u * Q) =
      u ^ g * hodgeNumber g d ((∑ i ∈ range (N + 1), C ((-v) ^ i) * X i) * Q) := by
  rw [dualHodgePolynomial, sum_mul, hodgeNumber_sum, sum_mul, hodgeNumber_sum,
    ← sum_subset (range_mono (by omega : g + 1 ≤ N + 1)) fun i _ hi => by
      rw [mul_assoc, hodgeNumber_C_mul,
        hodgeNumber_X_mul_eq_zero_of_single h (by simpa using hi) d Q, mul_zero], mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc, hodgeNumber_C_mul]
  rw [← mul_assoc, ← mul_assoc (u ^ g)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  congr 1
  rw [Nat.add_sub_cancel_left, pow_add, neg_pow v,
    show u ^ i * u ^ j * ((-1) ^ i * v ^ i) = (-1) ^ i * u ^ j * (u * v) ^ i by ring, huv, one_pow,
    mul_one]

/-- **A product of dual Hodge polynomials** integrates to one Taylor part of the Chern characters. -/
theorem hodgeNumber_prod_dualHodgePolynomial_eq_taylorPart
    (h : ∀ g i d, g < i → hodgeNumber g d (X i : MvPolynomial ℕ ℚ) = 0)
    {ι : Type*} (s : Finset ι) {u v : ι → A} (huv : ∀ i ∈ s, u i * v i = 1) (g : ℕ)
    (d : Multiset ℕ) {M : ℕ} (hM : d.sum + M + 3 = 3 * g + d.card) :
    hodgeNumber g d (∏ i ∈ s, dualHodgePolynomial g (u i)) =
      (∏ i ∈ s, u i) ^ g * taylorPart (fun p => ∑ i ∈ s, (-v i) ^ (2 * p + 1) *
          (((2 * p + 1)! : ℕ) : A)) M
        fun c => algebraMap ℚ A (hodgeCharNumber g c d) := by
  classical
  set ev := eval₂Hom (C : A →+* MvPolynomial ℕ A)
    fun j => MvPolynomial.map (algebraMap ℚ A) (chernClassPolynomial j) with hev
  set N := 3 * g + d.card with hNdef
  obtain ⟨P, hP, hexp, hint⟩ : ∃ P : ℕ → MvPolynomial ℕ A,
      (∀ k, IsWeightedHomogeneous (id : ℕ → ℕ) (P k) k) ∧
      IsExponentialSequence
        (fun p => ∑ i ∈ s, (-v i) ^ (2 * p + 1) * (((2 * p + 1)! : ℕ) : A)) (fun k => ev (P k)) ∧
      ∀ Q, hodgeNumber g d ((∏ i ∈ s, dualHodgePolynomial g (u i)) * Q) =
        (∏ i ∈ s, u i) ^ g * hodgeNumber g d ((∑ k ∈ range (N + 1), P k) * Q) := by
    clear hM
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun k => if k = 0 then 1 else 0, fun k => ?_, ?_, fun Q => by simp⟩
      · dsimp only
        split_ifs with hk
        · exact hk ▸ isWeightedHomogeneous_one A _
        · exact isWeightedHomogeneous_zero A _ _
      · simpa [apply_ite ev] using isExponentialSequence_one (A := A)
    | insert j s hj ih =>
      obtain ⟨P, hP, hexp, hint⟩ := ih fun i hi => huv i (mem_insert_of_mem hi)
      set L : ℕ → MvPolynomial ℕ A := fun k => C ((-v j) ^ k) * X k with hL
      have hLh : ∀ k, IsWeightedHomogeneous (id : ℕ → ℕ) (L k) k := fun k =>
        (isWeightedHomogeneous_X A (id : ℕ → ℕ) k).C_mul _
      refine ⟨fun k => ∑ i ∈ range (k + 1), L i * P (k - i), fun k => ?_, ?_, fun Q => ?_⟩
      · refine IsWeightedHomogeneous.sum _ _ k fun i hi => ?_
        have hd := (hLh i).mul (hP (k - i))
        rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at hd
      · have hs := (isExponentialSequence_chernClassPolynomial (A := A)).scale (-v j)
        simpa [sum_insert hj, hev, hL, map_sum] using hs.mul hexp
      · rw [prod_insert hj, prod_insert hj, mul_pow,
          show dualHodgePolynomial g (u j) * (∏ i ∈ s, dualHodgePolynomial g (u i)) * Q =
            (∏ i ∈ s, dualHodgePolynomial g (u i)) * (dualHodgePolynomial g (u j) * Q) by ring,
          hint,
          show (∑ k ∈ range (N + 1), P k) * (dualHodgePolynomial g (u j) * Q) =
            dualHodgePolynomial g (u j) * ((∑ k ∈ range (N + 1), P k) * Q) by ring,
          hodgeNumber_dualHodgePolynomial_mul h (huv j (mem_insert_self j s)) (N := N) (by omega),
          ← mul_assoc ((∏ i ∈ s, u i) ^ g), mul_comm ((∏ i ∈ s, u i) ^ g)]
        congr 1
        rw [← mul_assoc (∑ i ∈ range (N + 1), _), sum_mul_sum, ← sum_product']
        rw [← sum_filter_add_sum_filter_not (range (N + 1) ×ˢ range (N + 1))
          fun p : ℕ × ℕ => p.1 + p.2 ≤ N, add_mul, hodgeNumber_add]
        have hhigh : hodgeNumber g d
            ((∑ p ∈ range (N + 1) ×ˢ range (N + 1) with ¬p.1 + p.2 ≤ N, L p.1 * P p.2) * Q) = 0 := by
          rw [sum_mul, hodgeNumber_sum]
          refine sum_eq_zero fun p hp => hodgeNumber_mul_eq_zero g d ((hLh p.1).mul (hP p.2)) ?_ Q
          have := (mem_filter.1 hp).2
          omega
        rw [hhigh, add_zero]
        congr 2
        rw [sum_sigma']
        refine sum_bij' (fun p _ => (⟨p.1 + p.2, p.1⟩ : (_ : ℕ) × ℕ))
          (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range, mem_sigma] at hp ⊢
          omega
        · intro q hq
          simp only [mem_filter, mem_product, mem_range, mem_sigma] at hq ⊢
          omega
        · intro p _
          simp
        · intro q hq
          simp only [mem_sigma, mem_range] at hq
          simp [Nat.add_sub_cancel' (by omega : q.2 ≤ q.1)]
        · intro p _
          simp [hL]
  have h1 := hint 1
  rw [mul_one, mul_one] at h1
  rw [h1, hodgeNumber_sum, sum_eq_single M (fun k _ hk => hodgeNumber_eq_zero g d (hP k)
      (by omega)) (fun hk => absurd (mem_range.2 (by omega)) hk),
    hodgeNumber_eq_evalMonomials, ← coe_eval₂Hom, hexp.evalMonomials_eq]

end GromovWitten

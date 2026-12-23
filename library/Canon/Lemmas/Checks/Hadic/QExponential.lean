/-
The addition formula for the h-adic q-exponential.
-/
import Canon.Lemmas.Hadic.Exp

/-!
# The addition formula for `q`-exponentials

Let `A` be a complete algebra over `k⟦X⟧` and `p` a power series whose numbers `(m)_p!` are units.
If `y x = p x y` in `A`, then `exp_p (h (x + y)) = exp_p (h x) exp_p (h y)`, where `h = X`.

## Main results

* `Checks.HadicQExp.sum_antidiagonal_eq`: the binomial formula
  `(x + y)ⁿ / (n)_p! = ∑ xⁱ / (i)_p! · yʲ / (j)_p!`, the sum over `i + j = n`.
* `Checks.HadicQExp.qExp_smul_add`
-/

open PowerSeries Hadic Finset

namespace Checks.HadicQExp

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {p : k⟦X⟧}

/-- The sum `hsum` of the terms `hⁿ bₙ` is their sum in the `h`-adic topology. -/
theorem hasSum_hsum [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (b : ℕ → A) :
    HasSum k (fun n => (X ^ n : k⟦X⟧) • b n) (hsum (X : k⟦X⟧) b) := fun n => by
  refine ⟨range n, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hsum_spec (X : k⟦X⟧) b n
  obtain ⟨z, hz⟩ := exists_sum_eq_smul k (n := n) (x := fun i => (X ^ i : k⟦X⟧) • b i) (G \ range n)
    fun i hi => ⟨(X ^ (i - n) : k⟦X⟧) • b i, by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by simpa using (mem_sdiff.1 hi).2)]⟩
  exact ⟨y - z, by rw [smul_sub, ← hy, ← hz, ← sum_sdiff hG]; abel⟩

variable (p) in
/-- The inverse of the number `(m)_p! = (1)_p ⋯ (m)_p`, where `(n)_p = 1 + p + ⋯ + p ^ (n - 1)`. -/
noncomputable def invFactorial (m : ℕ) : k⟦X⟧ :=
  Ring.inverse (∏ j ∈ range m, ∑ l ∈ range (j + 1), p ^ l)

variable (hp : ∀ n : ℕ, IsUnit (∑ l ∈ range (n + 1), p ^ l))

include hp

/-- The inverses of the factorials satisfy `(m + 1)_p / (m + 1)_p! = 1 / (m)_p!`. -/
theorem sum_mul_invFactorial_succ (m : ℕ) :
    (∑ l ∈ range (m + 1), p ^ l) * invFactorial p (m + 1) = invFactorial p m := by
  rw [invFactorial, prod_range_succ, Ring.mul_inverse_rev, ← mul_assoc,
    Ring.mul_inverse_cancel _ (hp m), one_mul, invFactorial]

variable {x y : A} (hxy : y * x = p • (x * y))

omit hp in
include hxy in
/-- If `y x = p x y` then `y xⁱ = pⁱ xⁱ y`. -/
theorem mul_pow_eq (i : ℕ) : y * x ^ i = p ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hxy, mul_smul_comm, smul_smul,
      ← pow_succ, ← mul_assoc]

include hxy

/-- The right-hand side of the binomial formula for `n + 1`, times `(n + 1)_p`, is `x + y` times
that for `n`. -/
theorem sum_smul_sum_antidiagonal (n : ℕ) :
    (∑ l ∈ range (n + 1), p ^ l) • ∑ q ∈ antidiagonal (n + 1),
        (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) =
      (x + y) * ∑ q ∈ antidiagonal n,
        (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) := by
  have h1 : ∀ q ∈ antidiagonal (n + 1), (∑ l ∈ range (n + 1), p ^ l) •
      (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) =
      (∑ l ∈ range q.1, p ^ l) •
        (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) +
      (p ^ q.1 * ∑ l ∈ range q.2, p ^ l) •
        (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) := fun q hq => by
    rw [← add_smul, ← mem_antidiagonal.1 hq, sum_range_add, mul_sum]
    simp only [pow_add]
  rw [smul_sum, sum_congr rfl h1, sum_add_distrib, Nat.sum_antidiagonal_succ,
    Nat.sum_antidiagonal_succ', range_zero, sum_empty, zero_smul, zero_add, mul_zero, zero_smul,
    zero_add, add_mul, mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun q _ => ?_) (sum_congr rfl fun q _ => ?_)
  · rw [smul_smul, ← mul_assoc, sum_mul_invFactorial_succ hp, mul_smul_comm, pow_succ', mul_assoc]
  · rw [smul_smul, mul_mul_mul_comm, sum_mul_invFactorial_succ hp, mul_smul_comm, ← mul_assoc,
      mul_pow_eq hxy, smul_mul_assoc, smul_smul, pow_succ', mul_assoc, mul_comm (p ^ q.1),
      mul_right_comm, mul_assoc _ y]

/-- The binomial formula for two elements with `y x = p x y`. -/
theorem sum_antidiagonal_eq (n : ℕ) :
    ∑ q ∈ antidiagonal n, (invFactorial p q.1 * invFactorial p q.2) • (x ^ q.1 * y ^ q.2) =
      invFactorial p n • (x + y) ^ n := by
  induction n with
  | zero => simp [invFactorial]
  | succ n ih =>
    have h := sum_smul_sum_antidiagonal hp hxy n
    rw [ih, mul_smul_comm, ← pow_succ', ← sum_mul_invFactorial_succ hp, mul_smul] at h
    exact (hp n).smul_left_cancel.1 h

/-- The addition formula for `q`-exponentials: `exp_p (h (x + y)) = exp_p (h x) exp_p (h y)` when
`y x = p x y`. -/
theorem qExp_smul_add [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] :
    qExp k p ((X : k⟦X⟧) • (x + y)) = qExp k p ((X : k⟦X⟧) • x) * qExp k p ((X : k⟦X⟧) • y) := by
  have h : ∀ z : A, qExp k p ((X : k⟦X⟧) • z) =
      hsum (X : k⟦X⟧) fun n => invFactorial p n • z ^ n := fun z => by
    rw [qExp_eq_tsum_smul k p (isUnit_prod_sum_range_pow_of_forall hp)]
    refine tsum_eq_of_hasSum k ?_
    convert hasSum_hsum (k := k) fun n => invFactorial p n • z ^ n using 2 with n
    rw [smul_pow, smul_comm, invFactorial]
  rw [h, h, h, hsum_mul_hsum]
  refine hsum_congr _ fun n => ?_
  rw [← sum_antidiagonal_eq hp hxy]
  exact sum_congr rfl fun q _ => (smul_mul_smul_comm _ _ _ _).symm

end Checks.HadicQExp

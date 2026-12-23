import Canon.Lemmas.MelvinMorton.WeightShift
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Chebyshev polynomials of a sum of two `q`-oscillator variables

Let `U`, `V` be elements of an algebra over a field `k` with `U V = p V U + (1 - p)`.  For
instance `U` is invertible and `V = U⁻¹ + E` with `U E = p E U`; the diagonal entries of a
quantum `SL₂` matrix are of this kind.  If `p` is a primitive `N`-th root of unity, `N ≥ 1`, then

`T_N (U + V) = U ^ N + V ^ N`

for the Chebyshev polynomial `T_N` normalised by `T_N (z + z⁻¹) = z ^ N + z ^ (-N)`
(`Polynomial.Chebyshev.C`).

The proof goes through the polynomials `h_n` with `h_0 = 1`, `h_1 = X` and
`h_(n+2) = X h_(n+1) - (1 - p ^ (n+1)) h_n` (the continuous `q`-Hermite polynomials, up to
normalisation).  For every `n` one has `h_n (U + V) = ∑ i + j = n, [n choose i]_p V ^ i U ^ j`;
at a primitive `N`-th root of unity the inner Gaussian binomial coefficients `[N choose i]_p`
vanish, so `h_N (U + V) = U ^ N + V ^ N`.  Applied to `U = μ`, `V = μ⁻¹` in an algebraic
closure of `k` this shows `h_N = T_N`.

The Gaussian binomial coefficients are `MelvinMorton.gaussBinom`.

## Main results

* `QOscillator.gaussBinom_eq_zero_of_isPrimitiveRoot`: `[N choose i]_p = 0` for `0 < i < N` at a
  primitive `N`-th root of unity of a domain.
* `QOscillator.add_pow_of_isPrimitiveRoot`: `(x + y) ^ N = x ^ N + y ^ N` when `y x = p x y`.
* `QOscillator.aeval_qHermite`: the value of `h_n` at `U + V`.
* `QOscillator.qHermite_eq_chebyshev_C`: `h_N = T_N` at a primitive `N`-th root of unity.
* `QOscillator.aeval_chebyshev_C_add`: `T_N (U + V) = U ^ N + V ^ N`.
* `QOscillator.aeval_chebyshev_C_add_inv_add`: `T_N (K + K⁻¹ + E) = K ^ N + K ^ (-N) + E ^ N`
  when `K E = p E K`.
-/

noncomputable section

namespace QOscillator

open Polynomial MelvinMorton

section Binomial

variable {R : Type*} [CommRing R] (p : R)

/-- The Pascal rule by which the Gaussian binomial coefficients are defined:
`[n+1 choose i+1] = [n choose i] + p^(i+1) [n choose i+1]`. -/
theorem gaussBinom_succ_succ (n i : ℕ) :
    gaussBinom p (n + 1) (i + 1) = gaussBinom p n i + p ^ (i + 1) * gaussBinom p n (i + 1) :=
  rfl

/-- The Gaussian binomial coefficient `[n choose 0]` is `1`. -/
theorem gaussBinom_zero (n : ℕ) : gaussBinom p n 0 = 1 := by
  cases n <;> rfl

/-- The absorption rule `(1 - p^(i+1)) [n+1 choose i+1] = (1 - p^(n+1)) [n choose i]` of the
Gaussian binomial coefficients, for all `n` and `i`. -/
theorem one_sub_pow_mul_gaussBinom (n i : ℕ) :
    (1 - p ^ (i + 1)) * gaussBinom p (n + 1) (i + 1) = (1 - p ^ (n + 1)) * gaussBinom p n i := by
  rcases Nat.lt_or_ge n i with h | h
  · rw [gaussBinom_eq_zero_of_lt p h, gaussBinom_eq_zero_of_lt p (by omega : n + 1 < i + 1)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + i := ⟨n - i, by omega⟩
    linear_combination (gaussBinom_absorb p m i).2

/-- At a primitive `N`-th root of unity `p` of a domain, the Gaussian binomial coefficients
`[N choose i]_p` with `0 < i < N` vanish. -/
theorem gaussBinom_eq_zero_of_isPrimitiveRoot [IsDomain R] {p : R} {N i : ℕ}
    (hp : IsPrimitiveRoot p N) (h0 : 0 < i) (hi : i < N) : gaussBinom p N i = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h := one_sub_pow_mul_gaussBinom p n j
  rw [hp.pow_eq_one, sub_self, zero_mul] at h
  refine (mul_eq_zero.mp h).resolve_left fun h1 => ?_
  exact hp.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero j) hi (sub_eq_zero.mp h1).symm

end Binomial

variable {k : Type*} [Field k] {p : k} {B : Type*} [Ring B] [Algebra k B]

/-- If `y x = p x y`, then `y x^i = p^i x^i y`. -/
theorem mul_pow_of_mul_eq_smul {x y : B} (h : y * x = p • (x * y)) (i : ℕ) :
    y * x ^ i = p ^ i • (x ^ i * y) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

/-- The `q`-binomial theorem: if `y x = p x y`, then
`(x + y)^n = ∑ i + j = n, [n choose i]_p x^i y^j`. -/
theorem add_pow_eq_sum {x y : B} (h : y * x = p • (x * y)) (n : ℕ) :
    (x + y) ^ n = ∑ ij ∈ Finset.antidiagonal n, gaussBinom p n ij.1 • (x ^ ij.1 * y ^ ij.2) := by
  induction n with
  | zero => simp [gaussBinom_zero]
  | succ n ih =>
    have h1 : (x + y) * ∑ ij ∈ Finset.antidiagonal n, gaussBinom p n ij.1 • (x ^ ij.1 * y ^ ij.2) =
        ∑ ij ∈ Finset.antidiagonal n, gaussBinom p n ij.1 • (x ^ (ij.1 + 1) * y ^ ij.2) +
          ∑ ij ∈ Finset.antidiagonal n,
            (p ^ ij.1 * gaussBinom p n ij.1) • (x ^ ij.1 * y ^ (ij.2 + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [mul_smul_comm, add_mul, ← mul_assoc, ← pow_succ', ← mul_assoc,
        mul_pow_of_mul_eq_smul h, smul_mul_assoc, mul_assoc, ← pow_succ', smul_add, smul_smul,
        mul_comm (gaussBinom p n ij.1)]
    have h2 : ∑ ij ∈ Finset.antidiagonal n,
        (p ^ ij.1 * gaussBinom p n ij.1) • (x ^ ij.1 * y ^ (ij.2 + 1)) =
          y ^ (n + 1) + ∑ ij ∈ Finset.antidiagonal n,
            (p ^ (ij.1 + 1) * gaussBinom p n (ij.1 + 1)) • (x ^ (ij.1 + 1) * y ^ ij.2) := by
      have e := Finset.Nat.sum_antidiagonal_succ' (n := n)
        (f := fun ij => (p ^ ij.1 * gaussBinom p n ij.1) • (x ^ ij.1 * y ^ ij.2))
      simp only [gaussBinom_eq_zero_of_lt p (Nat.lt_succ_self n), mul_zero, zero_smul,
        zero_add] at e
      rw [← e, Finset.Nat.sum_antidiagonal_succ]
      simp [gaussBinom_zero]
    rw [pow_succ', ih, h1, h2, Finset.Nat.sum_antidiagonal_succ, add_left_comm,
      ← Finset.sum_add_distrib]
    congr 1
    · simp [gaussBinom_zero]
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [gaussBinom_succ_succ, add_smul]

/-- If `y x = p x y` and `p` is a primitive `N`-th root of unity, `N ≥ 1`, then
`(x + y)^N = x^N + y^N`. -/
theorem add_pow_of_isPrimitiveRoot {x y : B} (h : y * x = p • (x * y)) {N : ℕ}
    (hp : IsPrimitiveRoot p N) (hN : 0 < N) : (x + y) ^ N = x ^ N + y ^ N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [add_pow_eq_sum h, Finset.Nat.sum_antidiagonal_succ, add_comm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussBinom_self, gaussBinom_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_zero, add_zero]
    · simp [gaussBinom_self, gaussBinom_zero]
    · intro ij hij
      have hle : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
      rw [gaussBinom_eq_zero_of_isPrimitiveRoot hp (Nat.succ_pos _) (by omega), zero_smul]

variable (p) in
/-- The polynomials `h_n` with `h_0 = 1`, `h_1 = X` and
`h_(n+2) = X h_(n+1) - (1 - p^(n+1)) h_n`: the continuous `q`-Hermite polynomials in the
normalisation `h_n (z + z⁻¹) = ∑ i, [n choose i]_p z^(n - 2i)`. -/
def qHermite : ℕ → k[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * qHermite (n + 1) - C (1 - p ^ (n + 1)) * qHermite n

/-- The three-term recurrence of the polynomials `h_n`. -/
theorem qHermite_add_two (n : ℕ) :
    qHermite p (n + 2) = X * qHermite p (n + 1) - C (1 - p ^ (n + 1)) * qHermite p n := rfl

/-- If `U V = p V U + (1 - p)`, then `U V^(i+1) = p^(i+1) V^(i+1) U + (1 - p^(i+1)) V^i`. -/
theorem oscillator_mul_pow {U V : B} (h : U * V = p • (V * U) + (1 - p) • (1 : B)) (i : ℕ) :
    U * V ^ (i + 1) = p ^ (i + 1) • (V ^ (i + 1) * U) + (1 - p ^ (i + 1)) • V ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ V (i + 1), ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc, h, mul_add,
      mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, ← pow_succ, smul_add, smul_smul,
      smul_smul, ← mul_assoc, ← pow_succ V (i + 1), add_assoc, ← add_smul, ← pow_succ]
    congr 2
    ring

variable (p) in
/-- The normally ordered sum `∑ i + j = n, [n choose i]_p V^i U^j`. -/
def normalSum (U V : B) (n : ℕ) : B :=
  ∑ ij ∈ Finset.antidiagonal n, gaussBinom p n ij.1 • (V ^ ij.1 * U ^ ij.2)

/-- If `U V = p V U + (1 - p)`, the normally ordered sums `S_n = ∑ [n choose i]_p V^i U^(n-i)`
satisfy `(U + V) S_(n+1) = S_(n+2) + (1 - p^(n+1)) S_n`. -/
theorem add_mul_normalSum {U V : B} (h : U * V = p • (V * U) + (1 - p) • (1 : B)) (n : ℕ) :
    (U + V) * normalSum p U V (n + 1) =
      normalSum p U V (n + 2) + (1 - p ^ (n + 1)) • normalSum p U V n := by
  have hterm : ∀ i j : ℕ, gaussBinom p (n + 1) (i + 1) • ((U + V) * (V ^ (i + 1) * U ^ j)) =
      (p ^ (i + 1) * gaussBinom p (n + 1) (i + 1)) • (V ^ (i + 1) * U ^ (j + 1)) +
        ((1 - p ^ (n + 1)) * gaussBinom p n i) • (V ^ i * U ^ j) +
          gaussBinom p (n + 1) (i + 1) • (V ^ (i + 1 + 1) * U ^ j) := by
    intro i j
    rw [← one_sub_pow_mul_gaussBinom, add_mul, ← mul_assoc, oscillator_mul_pow h, add_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, ← pow_succ', ← mul_assoc V, ← pow_succ']
    simp only [smul_add, smul_smul]
    rw [mul_comm (gaussBinom p (n + 1) (i + 1)) (p ^ (i + 1)),
      mul_comm (gaussBinom p (n + 1) (i + 1)) (1 - p ^ (i + 1))]
  have hL : (U + V) * normalSum p U V (n + 1) =
      (U ^ (n + 2) + V * U ^ (n + 1)) +
        ∑ ij ∈ Finset.antidiagonal n,
          ((p ^ (ij.1 + 1) * gaussBinom p (n + 1) (ij.1 + 1)) •
              (V ^ (ij.1 + 1) * U ^ (ij.2 + 1)) +
            ((1 - p ^ (n + 1)) * gaussBinom p n ij.1) • (V ^ ij.1 * U ^ ij.2) +
              gaussBinom p (n + 1) (ij.1 + 1) • (V ^ (ij.1 + 1 + 1) * U ^ ij.2)) := by
    rw [normalSum, Finset.mul_sum, Finset.Nat.sum_antidiagonal_succ]
    congr 1
    · simp [add_mul, ← pow_succ', gaussBinom_zero]
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [mul_smul_comm]
      exact hterm ij.1 ij.2
  have hR : normalSum p U V (n + 2) =
      (U ^ (n + 2) + V * U ^ (n + 1)) +
        ∑ ij ∈ Finset.antidiagonal n,
          ((p ^ (ij.1 + 1) * gaussBinom p (n + 1) (ij.1 + 1)) •
              (V ^ (ij.1 + 1) * U ^ (ij.2 + 1)) +
            gaussBinom p (n + 1) (ij.1 + 1) • (V ^ (ij.1 + 1 + 1) * U ^ ij.2)) := by
    have h1 : normalSum p U V (n + 2) = U ^ (n + 2) +
        (∑ ij ∈ Finset.antidiagonal (n + 1),
            gaussBinom p (n + 1) ij.1 • (V ^ (ij.1 + 1) * U ^ ij.2) +
          ∑ ij ∈ Finset.antidiagonal (n + 1),
            (p ^ (ij.1 + 1) * gaussBinom p (n + 1) (ij.1 + 1)) •
              (V ^ (ij.1 + 1) * U ^ ij.2)) := by
      rw [normalSum, Finset.Nat.sum_antidiagonal_succ, ← Finset.sum_add_distrib]
      congr 1
      · simp [gaussBinom_zero]
      · refine Finset.sum_congr rfl fun ij _ => ?_
        rw [← add_smul, ← gaussBinom_succ_succ]
    have h2 : ∑ ij ∈ Finset.antidiagonal (n + 1),
        gaussBinom p (n + 1) ij.1 • (V ^ (ij.1 + 1) * U ^ ij.2) =
          V * U ^ (n + 1) + ∑ ij ∈ Finset.antidiagonal n,
            gaussBinom p (n + 1) (ij.1 + 1) • (V ^ (ij.1 + 1 + 1) * U ^ ij.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [gaussBinom_zero]
    have h3 : ∑ ij ∈ Finset.antidiagonal (n + 1),
        (p ^ (ij.1 + 1) * gaussBinom p (n + 1) (ij.1 + 1)) • (V ^ (ij.1 + 1) * U ^ ij.2) =
          ∑ ij ∈ Finset.antidiagonal n,
            (p ^ (ij.1 + 1) * gaussBinom p (n + 1) (ij.1 + 1)) •
              (V ^ (ij.1 + 1) * U ^ (ij.2 + 1)) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [gaussBinom_eq_zero_of_lt p (Nat.lt_succ_self (n + 1))]
    rw [h1, h2, h3, Finset.sum_add_distrib]
    abel
  rw [hL, hR, normalSum, Finset.smul_sum, add_assoc (U ^ (n + 2) + V * U ^ (n + 1)),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [smul_smul]
  abel

/-- If `U V = p V U + (1 - p)`, then `h_n (U + V) = ∑ i + j = n, [n choose i]_p V^i U^j`. -/
theorem aeval_qHermite {U V : B} (h : U * V = p • (V * U) + (1 - p) • (1 : B)) (n : ℕ) :
    aeval (U + V) (qHermite p n) = normalSum p U V n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [normalSum, qHermite, gaussBinom_zero]
  | one =>
    rw [normalSum, Finset.Nat.sum_antidiagonal_succ]
    simp [gaussBinom_self, qHermite, gaussBinom_zero]
  | more n ih1 ih2 =>
    rw [qHermite_add_two, map_sub, map_mul, map_mul, aeval_X, aeval_C, ih2, ih1,
      add_mul_normalSum h, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    abel

/-- At a primitive `N`-th root of unity `p`, `N ≥ 1`, the normally ordered sum
`∑ i + j = N, [N choose i]_p V^i U^j` is `U^N + V^N`. -/
theorem normalSum_of_isPrimitiveRoot {N : ℕ} (hp : IsPrimitiveRoot p N) (hN : 0 < N) (U V : B) :
    normalSum p U V N = U ^ N + V ^ N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [normalSum, Finset.Nat.sum_antidiagonal_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussBinom_self, gaussBinom_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_zero, add_zero]
    · simp [gaussBinom_self, gaussBinom_zero]
    · intro ij hij
      have hle : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
      rw [gaussBinom_eq_zero_of_isPrimitiveRoot hp (Nat.succ_pos _) (by omega), zero_smul]

/-- At a primitive `N`-th root of unity `p`, `N ≥ 1`, the polynomial `h_N` is the Chebyshev
polynomial `T_N` with `T_N (z + z⁻¹) = z^N + z^(-N)`. -/
theorem qHermite_eq_chebyshev_C {N : ℕ} (hp : IsPrimitiveRoot p N) (hN : 0 < N) :
    qHermite p N = Polynomial.Chebyshev.C k N := by
  apply Polynomial.map_injective (algebraMap k (AlgebraicClosure k))
    (algebraMap k (AlgebraicClosure k)).injective
  apply Polynomial.funext
  intro t
  obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : AlgebraicClosure k, μ ≠ 0 ∧ μ + μ⁻¹ = t := by
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root
      (C (1 : AlgebraicClosure k) * X ^ 2 + C (-t) * X + C 1)
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    rw [IsRoot.def] at hμ
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hμ
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      simp at hμ
    refine ⟨μ, hμ0, ?_⟩
    field_simp
    linear_combination hμ
  rw [eval_map_algebraMap, eval_map_algebraMap, ← hμ,
    Polynomial.Chebyshev.aeval_C_add_of_mul_eq_one (mul_inv_cancel₀ hμ0) (inv_mul_cancel₀ hμ0),
    aeval_qHermite, normalSum_of_isPrimitiveRoot hp hN]
  rw [mul_inv_cancel₀ hμ0, inv_mul_cancel₀ hμ0, ← add_smul]
  simp

/-- **Chebyshev polynomial of a sum of two `q`-oscillator variables.**  If
`U V = p V U + (1 - p)` in an algebra over a field and `p` is a primitive `N`-th root of unity,
`N ≥ 1`, then `T_N (U + V) = U^N + V^N`, for the Chebyshev polynomial `T_N` with
`T_N (z + z⁻¹) = z^N + z^(-N)`. -/
theorem aeval_chebyshev_C_add {N : ℕ} (hp : IsPrimitiveRoot p N) (hN : 0 < N) {U V : B}
    (h : U * V = p • (V * U) + (1 - p) • (1 : B)) :
    aeval (U + V) (Polynomial.Chebyshev.C k N) = U ^ N + V ^ N := by
  rw [← qHermite_eq_chebyshev_C hp hN, aeval_qHermite h, normalSum_of_isPrimitiveRoot hp hN]

/-- If `K` is invertible with inverse `K'`, `K E = p E K` and `p` is a primitive `N`-th root of
unity, `N ≥ 1`, then `T_N (K + K' + E) = K^N + K'^N + E^N`. -/
theorem aeval_chebyshev_C_add_inv_add {N : ℕ} (hp : IsPrimitiveRoot p N) (hN : 0 < N)
    {K K' E : B} (h1 : K * K' = 1) (h2 : K' * K = 1) (hE : K * E = p • (E * K)) :
    aeval (K + K' + E) (Polynomial.Chebyshev.C k N) = K ^ N + K' ^ N + E ^ N := by
  have hV : E * K' = p • (K' * E) := by
    have : K' * (K * E) * K' = K' * (p • (E * K)) * K' := by rw [hE]
    rw [← mul_assoc, h2, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, h1,
      mul_one] at this
    exact this
  have h : K * (K' + E) = p • ((K' + E) * K) + (1 - p) • (1 : B) := by
    rw [mul_add, add_mul, h1, h2, hE, smul_add, sub_smul, one_smul]
    abel
  rw [add_assoc, aeval_chebyshev_C_add hp hN h, add_pow_of_isPrimitiveRoot hV hp hN, add_assoc]

end QOscillator

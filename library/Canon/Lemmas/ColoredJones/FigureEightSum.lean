import Canon.Lemmas.ColoredJones.FigureEightFunction
import Canon.Lemmas.ColoredJones.FigureEightStateSum
import Canon.Lemmas.ColoredJones.StateSum
import Canon.Lemmas.MelvinMorton.WeightShift
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# The coloured Jones polynomials of the figure-eight knot: Habiro's formula

The figure-eight knot is the closure of the braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands.  The
state sum `ColoredJones.normalized N 3 w` of that word is a double sum over the labels of the two
closed strands (`ColoredJones.normalized_figureEight_eq_doubleSum`).  This file turns the double
sum into the single sum of Habiro and Lê:
`J_N = ∑_{k < N} ∏_{i = 1}^{k} (T^(4N) + T^(-4N) - T^(4i) - T^(-4i))`, with `T⁴ = q`.

The proof has two parts.

* Identities of `q`-series over an arbitrary commutative ring, for the Gaussian binomial
  coefficients `MelvinMorton.gaussBinom` and the products `MelvinMorton.gammaProd`: the second
  Pascal rule, the symmetry, the `q`-trinomial identity, the `q`-binomial theorem
  (`MelvinMorton.qPoch_eq_sum`), the expansion of a power in the `q`-Pochhammer products
  (`MelvinMorton.pow_eq_sum_qPoch`) and a terminating `q`-Chu–Vandermonde sum.
* The double sum is a single sum (`MelvinMorton.sum_figureEight`): one of the two equal
  `q`-Pochhammer factors of the summand is expanded by the `q`-binomial theorem, the inner sum is
  a `q`-Chu–Vandermonde sum, and after regrouping the `q`-binomial theorem sums the remaining
  inner sum.

## Main results

* `ColoredJones.normalized_figureEight_eq_sum`: Habiro's formula for the state sum.
* `ColoredJones.wordFunction_figureEight`: the function `ColoredJones.wordFunction` of the word
  is the sequence `QHolonomic.figureEightSeq`.
-/

open LaurentPolynomial MelvinMorton

namespace MelvinMorton

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficient `[n, 0]` is `1`. -/
theorem gaussBinom_zero_right (q : R) (n : ℕ) : gaussBinom q n 0 = 1 := by
  cases n <;> rfl

/-- The second Pascal rule of the Gaussian binomial coefficients:
`[m + k + 1, k + 1] = [m + k, k + 1] + q ^ m * [m + k, k]`. -/
theorem gaussBinom_succ_add (q : R) (m k : ℕ) :
    gaussBinom q (m + k + 1) (k + 1) =
      gaussBinom q (m + k) (k + 1) + q ^ m * gaussBinom q (m + k) k := by
  cases m with
  | zero =>
    rw [zero_add, gaussBinom_self, gaussBinom_self, gaussBinom_eq_zero_of_lt q (Nat.lt_succ_self k)]
    simp
  | succ m =>
    obtain ⟨h1, h2⟩ := gaussBinom_absorb q m k
    have e0 : m + 1 + k = m + k + 1 := by omega
    have e : gaussBinom q (m + k + 1 + 1) (k + 1) =
        gaussBinom q (m + k + 1) k + q ^ (k + 1) * gaussBinom q (m + k + 1) (k + 1) := rfl
    rw [e0, e]
    linear_combination h1 - h2

/-- The Gaussian binomial coefficients are symmetric: `[a + c, a] = [a + c, c]`. -/
theorem gaussBinom_symm (q : R) (a c : ℕ) : gaussBinom q (a + c) a = gaussBinom q (a + c) c := by
  suffices H : ∀ s a c : ℕ, a + c = s → gaussBinom q (a + c) a = gaussBinom q (a + c) c from
    H _ a c rfl
  intro s
  induction s with
  | zero =>
    intro a c h
    obtain rfl : a = 0 := by omega
    obtain rfl : c = 0 := by omega
    rfl
  | succ s ih =>
    intro a c h
    cases a with
    | zero => rw [zero_add, gaussBinom_self, gaussBinom_zero_right]
    | succ a =>
      cases c with
      | zero => rw [add_zero, gaussBinom_self, gaussBinom_zero_right]
      | succ c =>
        have h1 := ih a (c + 1) (by omega)
        have h2 := ih (a + 1) c (by omega)
        have e1 : gaussBinom q (a + 1 + (c + 1)) (a + 1) =
            gaussBinom q (a + 1 + c) a + q ^ (a + 1) * gaussBinom q (a + 1 + c) (a + 1) := rfl
        have e2 : gaussBinom q (a + 1 + (c + 1)) (c + 1) =
            gaussBinom q (a + 1 + c) (c + 1) + q ^ (a + 1) * gaussBinom q (a + 1 + c) c :=
          gaussBinom_succ_add q (a + 1) c
        have e3 : a + 1 + c = a + (c + 1) := by omega
        rw [e1, e2, h2, e3, h1]


/-- Splitting the product `gammaProd` at `c` factors. -/
theorem gammaProd_add (q : R) (a c e : ℕ) :
    gammaProd q (a + c) e = gammaProd q c e * gammaProd q a (e + c) := by
  rw [gammaProd, add_comm a c, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  omega

/-- The Gaussian binomial coefficient `[N + n, n]` as a quotient of products `gammaProd`. -/
theorem gaussBinom_mul_gammaProd_zero (q : R) (N n : ℕ) :
    gaussBinom q (N + n) n * gammaProd q N 0 = gammaProd q N n := by
  have h := gaussBinom_mul_gammaProd q N 0 n
  simpa [gaussBinom_self] using h

/-- The Gaussian binomial coefficient `[N + n, n]` times the `q`-factorials of `N` and `n` is the
`q`-factorial of `N + n`. -/
theorem gaussBinom_mul_gammaProd_mul (q : R) (N n : ℕ) :
    gaussBinom q (N + n) n * gammaProd q N 0 * gammaProd q n 0 = gammaProd q (N + n) 0 := by
  rw [gaussBinom_mul_gammaProd_zero, gammaProd_add, zero_add, mul_comm]

/-- Over the integer polynomials the products `gammaProd` in the variable do not vanish. -/
theorem gammaProd_X_ne_zero (N j : ℕ) : gammaProd (Polynomial.X : Polynomial ℤ) N j ≠ 0 := by
  rw [gammaProd, Finset.prod_ne_zero_iff]
  intro i _ h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- The two ways of writing a `q`-trinomial coefficient as a product of Gaussian binomial
coefficients. -/
theorem gaussBinom_mul_gaussBinom (q : R) (a j d : ℕ) :
    gaussBinom q (a + j + d) (j + d) * gaussBinom q (j + d) d =
      gaussBinom q (a + j) j * gaussBinom q (a + j + d) d := by
  have key : gaussBinom (Polynomial.X : Polynomial ℤ) (a + j + d) (j + d) *
        gaussBinom Polynomial.X (j + d) d =
      gaussBinom Polynomial.X (a + j) j * gaussBinom Polynomial.X (a + j + d) d := by
    have h0 : gammaProd (Polynomial.X : Polynomial ℤ) a 0 * gammaProd Polynomial.X j 0 *
        gammaProd Polynomial.X d 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (gammaProd_X_ne_zero _ _) (gammaProd_X_ne_zero _ _))
        (gammaProd_X_ne_zero _ _)
    apply mul_right_cancel₀ h0
    have h1 := gaussBinom_mul_gammaProd_mul (Polynomial.X : Polynomial ℤ) j d
    have h2 := gaussBinom_mul_gammaProd_mul (Polynomial.X : Polynomial ℤ) a (j + d)
    have h3 := gaussBinom_mul_gammaProd_mul (Polynomial.X : Polynomial ℤ) a j
    have h4 := gaussBinom_mul_gammaProd_mul (Polynomial.X : Polynomial ℤ) (a + j) d
    rw [← add_assoc] at h2
    linear_combination
      (gaussBinom Polynomial.X (a + j + d) (j + d) * gammaProd Polynomial.X a 0) * h1 + h2 -
        (gaussBinom Polynomial.X (a + j + d) d * gammaProd Polynomial.X d 0) * h3 - h4
  have hX : Polynomial.eval₂RingHom (Int.castRingHom R) q Polynomial.X = q :=
    Polynomial.eval₂_X _ _
  have := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) q) key
  simpa only [map_mul, map_gaussBinom, hX] using this

/-- The `q`-Pochhammer product `(z; q)_k = (1 - z) (1 - z q) ⋯ (1 - z q ^ (k - 1))`. -/
def qPoch (q z : R) (k : ℕ) : R := ∏ i ∈ Finset.range k, (1 - z * q ^ i)

/-- The last factor of a `q`-Pochhammer product. -/
theorem qPoch_succ (q z : R) (k : ℕ) : qPoch q z (k + 1) = qPoch q z k * (1 - z * q ^ k) :=
  Finset.prod_range_succ _ _

/-- The first factor of a `q`-Pochhammer product. -/
theorem qPoch_succ' (q z : R) (k : ℕ) : qPoch q z (k + 1) = (1 - z) * qPoch q (z * q) k := by
  rw [qPoch, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

/-- The product `gammaProd q k r` is the `q`-Pochhammer product `(q ^ (r + 1); q)_k`. -/
theorem qPoch_pow_succ (q : R) (r k : ℕ) : qPoch q (q ^ (r + 1)) k = gammaProd q k r := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]
  congr 2
  omega

/-- The `q`-binomial theorem: `(z; q)_s = ∑ k, [s, k] (-1) ^ k q ^ (k (k - 1) / 2) z ^ k`. -/
theorem qPoch_eq_sum (q z : R) (s : ℕ) :
    qPoch q z s =
      ∑ k ∈ Finset.range (s + 1), gaussBinom q s k * ((-1) ^ k * q ^ k.choose 2 * z ^ k) := by
  induction s generalizing z with
  | zero => simp [qPoch, gaussBinom]
  | succ s ih =>
    set g : ℕ → R := fun k => gaussBinom q s k * ((-1) ^ k * q ^ (k.choose 2 + k) * z ^ k) with hg
    have ha : qPoch q (z * q) s = ∑ k ∈ Finset.range (s + 1), g k := by
      rw [ih]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hg]
      ring
    have hc : ∀ k, gaussBinom q (s + 1) (k + 1) *
        ((-1) ^ (k + 1) * q ^ (k + 1).choose 2 * z ^ (k + 1)) = g (k + 1) - z * g k := by
      intro k
      have h2 : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      simp only [hg, gaussBinom, h2]
      ring
    have hg0 : g 0 = 1 := by simp [hg, gaussBinom_zero_right]
    have hgs : g (s + 1) = 0 := by simp [hg, gaussBinom_eq_zero_of_lt q (Nat.lt_succ_self s)]
    rw [qPoch_succ', ha, Finset.sum_range_succ' _ (s + 1)]
    simp only [hc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_range_succ (fun k => g (k + 1)) s, hgs, Finset.sum_range_succ' g s, hg0]
    simp [gaussBinom_zero_right]
    ring


/-- The powers of `z` in the basis of the `q`-Pochhammer products `(z; q)_d`:
`q ^ (M ^ 2) z ^ M = ∑ d, (-1) ^ d q ^ (M (M - d) + d (d + 1) / 2) [M, d] (z; q)_d`. -/
theorem pow_eq_sum_qPoch (q z : R) (M : ℕ) :
    q ^ (M * M) * z ^ M = ∑ d ∈ Finset.range (M + 1),
      (-1) ^ d * q ^ (M * (M - d) + (d + 1).choose 2) * gaussBinom q M d * qPoch q z d := by
  induction M with
  | zero => simp [gaussBinom, qPoch]
  | succ M ih =>
    set P : ℕ → R := fun d => qPoch q z d with hP
    set u : ℕ → R := fun d =>
      (-1) ^ d * q ^ (M * (M - d) + (d + 1).choose 2 + (2 * M + 1 - d)) * gaussBinom q M d with hu
    have hzP : ∀ d, z * q ^ d * P d = P d - P (d + 1) := fun d => by
      simp only [hP, qPoch_succ]
      ring
    have h1 : q ^ ((M + 1) * (M + 1)) * z ^ (M + 1) =
        ∑ d ∈ Finset.range (M + 1), u d * (P d - P (d + 1)) := by
      have h : q ^ ((M + 1) * (M + 1)) * z ^ (M + 1) =
          q ^ (2 * M + 1) * z * (q ^ (M * M) * z ^ M) := by ring
      rw [h, ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' : d ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have h' : q ^ (2 * M + 1) = q ^ (2 * M + 1 - d) * q ^ d := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hzP d, h']
      simp only [hu]
      ring
    have hch : ∀ d : ℕ, (d + 1 + 1).choose 2 = (d + 1).choose 2 + (d + 1) := fun d => by
      rw [Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, add_comm]
    have e0 : u 0 = q ^ ((M + 1) * (M + 1 - 0) + (0 + 1).choose 2) := by
      simp only [hu, gaussBinom_zero_right]
      simp
      congr 1
      ring
    have eM : -u M = (-1) ^ (M + 1) * q ^ ((M + 1) * (M + 1 - (M + 1)) + (M + 1 + 1).choose 2) := by
      simp only [hu, gaussBinom_self, hch]
      have h2 : 2 * M + 1 - M = M + 1 := by omega
      simp [h2]
      ring
    have emid : ∀ d ∈ Finset.range M, u (d + 1) - u d =
        (-1) ^ (d + 1) * q ^ ((M + 1) * (M + 1 - (d + 1)) + (d + 1 + 1).choose 2) *
          gaussBinom q (M + 1) (d + 1) := by
      intro d hd
      obtain ⟨e, rfl⟩ : ∃ e, M = e + 1 + d := ⟨M - 1 - d, by have := Finset.mem_range.mp hd; omega⟩
      have p := gaussBinom_succ_add q (e + 1) d
      have h2 : e + 1 + d - (d + 1) = e := by omega
      have h3 : e + 1 + d - d = e + 1 := by omega
      have h4 : 2 * (e + 1 + d) + 1 - (d + 1) = 2 * e + d + 2 := by omega
      have h5 : 2 * (e + 1 + d) + 1 - d = 2 * e + d + 3 := by omega
      have h6 : e + 1 + d + 1 - (d + 1) = e + 1 := by omega
      simp only [hu, h2, h3, h4, h5, h6, hch, p]
      ring
    rw [h1]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' (fun d => u d * P d) M,
      Finset.sum_range_succ (fun d => u d * P (d + 1)) M,
      Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ _ M]
    have hsum : ∑ d ∈ Finset.range M, (-1) ^ (d + 1) *
          q ^ ((M + 1) * (M + 1 - (d + 1)) + (d + 1 + 1).choose 2) *
          gaussBinom q (M + 1) (d + 1) * qPoch q z (d + 1) =
        ∑ d ∈ Finset.range M, (u (d + 1) * P (d + 1) - u d * P (d + 1)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← emid d hd]
      simp only [hP]
      ring
    rw [hsum, Finset.sum_sub_distrib, gaussBinom_self, gaussBinom_zero_right, ← eM, e0]
    simp only [hP]
    ring


/-- Exchanging the lower indices of a Gaussian binomial coefficient and a product `gammaProd`:
both sides are `(q)_(r + d) (q)_(d + e) / ((q)_r (q)_d (q)_e)`. -/
theorem gaussBinom_mul_gammaProd_comm (q : R) (r d e : ℕ) :
    gaussBinom q (r + d) d * gammaProd q d e = gaussBinom q (d + e) d * gammaProd q d r := by
  rw [← gaussBinom_mul_gammaProd_zero q d e, ← gaussBinom_mul_gammaProd_zero q d r, add_comm r d,
    gaussBinom_symm q d e, gaussBinom_symm q d r]
  ring

/-- A terminating `q`-Chu–Vandermonde sum:
`∑ d, (-1) ^ d q ^ (M (M - d) + d (d + 1) / 2) [r + d, d] (q ^ (M - d + 1); q)_d =
  q ^ (M (M + r + 1))`. -/
theorem sum_gaussBinom_mul_gammaProd (q : R) (r M : ℕ) :
    ∑ d ∈ Finset.range (M + 1), (-1) ^ d * q ^ (M * (M - d) + (d + 1).choose 2) *
      gaussBinom q (r + d) d * gammaProd q d (M - d) = q ^ (M * (M + r + 1)) := by
  have h := pow_eq_sum_qPoch q (q ^ (r + 1)) M
  have h' : q ^ (M * (M + r + 1)) = q ^ (M * M) * (q ^ (r + 1)) ^ M := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [h', h]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, M = d + e := ⟨M - d, by have := Finset.mem_range.mp hd; omega⟩
  rw [qPoch_pow_succ, Nat.add_sub_cancel_left, mul_assoc, mul_assoc _ (gaussBinom q (d + e) d),
    gaussBinom_mul_gammaProd_comm]

/-- Summing over a triangle along its diagonals. -/
theorem sum_range_succ_sum_range_succ (f : ℕ → ℕ → R) (m : ℕ) :
    ∑ c ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (c + 1), f c d =
      ∑ j ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (m - j + 1), f (j + d) d := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 - x.2, x.2⟩) (fun x _ => ⟨x.1 + x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨j, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨j, d⟩ h
    simp
  · rintro ⟨c, d⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only
    congr 1
    omega

/-- Summing over a triangle along its antidiagonals. -/
theorem sum_range_succ_sum_range_sub (g : ℕ → ℕ → R) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - a + 1), g a j =
      ∑ s ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (s + 1), g a (s - a) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 + x.2, x.1⟩) (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨a, j⟩ h
    simp
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨a, j⟩ h
    simp

/-- The inner sum of the state sum of the figure-eight knot: a sum with two products
`(q ^ (m - c + 1); q)_c` against a sum with one. -/
theorem sum_sq_gammaProd (q : R) (a m : ℕ) :
    ∑ c ∈ Finset.range (m + 1), q ^ ((m - c) * (m - c)) * gaussBinom q (a + c) c *
        gammaProd q c (m - c) * gammaProd q c (m - c) =
      ∑ j ∈ Finset.range (m + 1),
        q ^ ((m + a + 1) * (m - j)) * gammaProd q j (m - j) * gaussBinom q (a + j) j := by
  have step1 : ∀ c ∈ Finset.range (m + 1), q ^ ((m - c) * (m - c)) * gaussBinom q (a + c) c *
        gammaProd q c (m - c) * gammaProd q c (m - c) =
      ∑ d ∈ Finset.range (c + 1), q ^ ((m - c) * (m - c)) * gaussBinom q (a + c) c *
        gammaProd q c (m - c) *
          (gaussBinom q c d * ((-1) ^ d * q ^ d.choose 2 * (q ^ (m - c + 1)) ^ d)) := by
    intro c _
    rw [← Finset.mul_sum, ← qPoch_eq_sum, qPoch_pow_succ]
  rw [Finset.sum_congr rfl step1,
    sum_range_succ_sum_range_succ (fun c d => q ^ ((m - c) * (m - c)) * gaussBinom q (a + c) c *
        gammaProd q c (m - c) *
          (gaussBinom q c d * ((-1) ^ d * q ^ d.choose 2 * (q ^ (m - c + 1)) ^ d)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨M, rfl⟩ : ∃ M, m = j + M := ⟨m - j, by have := Finset.mem_range.mp hj; omega⟩
  have hpow : q ^ ((j + M + a + 1) * (j + M - j)) = q ^ (M * (M + (a + j) + 1)) := by
    congr 1
    rw [Nat.add_sub_cancel_left]
    ring
  rw [hpow, ← sum_gaussBinom_mul_gammaProd q (a + j) M, Finset.sum_mul, Finset.sum_mul,
    Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ : ∃ e, M = d + e := ⟨M - d, by have := Finset.mem_range.mp hd; omega⟩
  have h1 : j + (d + e) - (j + d) = e := by omega
  have hch : (d + 1).choose 2 = d.choose 2 + d := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have t := gaussBinom_mul_gaussBinom q a j d
  rw [h1, Nat.add_sub_cancel_left, ← add_assoc a j d, gammaProd_add q j d e, add_comm e d, hch]
  linear_combination (q ^ (e * e) * gammaProd q d e * gammaProd q j (d + e) * (-1) ^ d *
    q ^ d.choose 2 * (q ^ (e + 1)) ^ d) * t

/-- The double sum of the state sum of the figure-eight knot is a single sum. -/
theorem sum_figureEight (q : R) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - a + 1),
        (-1) ^ a * q ^ ((n - a - c) * (n - a - c) + n * a + a.choose 2 + 2 * a) *
          gaussBinom q (a + c) c * gammaProd q (a + c) (n - a - c) * gammaProd q c (n - a - c) =
      ∑ s ∈ Finset.range (n + 1),
        q ^ ((n + 1) * (n - s)) * gammaProd q s (n - s) * gammaProd q s (n + 1) := by
  have step1 : ∀ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - a + 1),
        (-1) ^ a * q ^ ((n - a - c) * (n - a - c) + n * a + a.choose 2 + 2 * a) *
          gaussBinom q (a + c) c * gammaProd q (a + c) (n - a - c) * gammaProd q c (n - a - c) =
      ∑ j ∈ Finset.range (n - a + 1), (-1) ^ a * q ^ (n * a + a.choose 2 + 2 * a) *
        gammaProd q a (n - a) *
          (q ^ ((n + 1) * (n - a - j)) * gammaProd q j (n - a - j) * gaussBinom q (a + j) j) := by
    intro a ha
    obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by have := Finset.mem_range.mp ha; omega⟩
    have h1 : a + m + 1 = m + a + 1 := by ring
    simp only [Nat.add_sub_cancel_left, h1]
    rw [← Finset.mul_sum, ← sum_sq_gammaProd q a m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨e, rfl⟩ : ∃ e, m = c + e := ⟨m - c, by have := Finset.mem_range.mp hc; omega⟩
    rw [Nat.add_sub_cancel_left, gammaProd_add q a c e, add_comm e c]
    ring
  rw [Finset.sum_congr rfl step1,
    sum_range_succ_sum_range_sub (fun a j => (-1) ^ a * q ^ (n * a + a.choose 2 + 2 * a) *
        gammaProd q a (n - a) *
          (q ^ ((n + 1) * (n - a - j)) * gammaProd q j (n - a - j) * gaussBinom q (a + j) j))]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨f, rfl⟩ : ∃ f, n = s + f := ⟨n - s, by have := Finset.mem_range.mp hs; omega⟩
  rw [← qPoch_pow_succ q (s + f + 1) s, qPoch_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨j, rfl⟩ : ∃ j, s = a + j := ⟨s - a, by have := Finset.mem_range.mp ha; omega⟩
  have h1 : a + j + f - a = j + f := by omega
  have h3 : a + j - a = j := by omega
  have h4 : a + j + f - (a + j) = f := by omega
  rw [h1, h3, h4, Nat.add_sub_cancel_left, gammaProd_add q a j f, add_comm f j,
    gaussBinom_symm q a j]
  ring

end MelvinMorton

namespace ColoredJones

/-- The building block `f₊` at `k = 0`. -/
theorem fPlus_apply_zero (n a b : ℕ) :
    fPlus (n + 1) (n + 1) a b 0 = T (-(((n : ℤ) - 2 * a) * ((n : ℤ) - 2 * b))) := by
  simp [fPlus, braceFactorial, QuantumGroup.qBinomial_zero_right]

/-- The building block `f₋(0, b; b)`. -/
theorem fMinus_zero_self (n b : ℕ) :
    fMinus (n + 1) (n + 1) 0 b b =
      T (((n : ℤ) - 2 * b) * n + b * ((b : ℤ) - 1)) * braceFactorial (n : ℤ) b := by
  simp [fMinus, QuantumGroup.qBinomial_self]

/-- The building block `f₋(a, a + c; c)`. -/
theorem fMinus_add_self (n a c : ℕ) :
    fMinus (n + 1) (n + 1) a (a + c) c =
      T (((n : ℤ) - 2 * a - 2 * c) * ((n : ℤ) - 2 * a) + c * ((c : ℤ) - 1)) *
        QuantumGroup.qBinomial v (a + c) c * braceFactorial ((n : ℤ) - a) c := by
  have h1 : (((n + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ) - 2 * (c : ℤ)) *
      (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a + c : ℕ) : ℤ) + 2 * (c : ℤ)) + (c : ℤ) * ((c : ℤ) - 1) =
      ((n : ℤ) - 2 * a - 2 * c) * ((n : ℤ) - 2 * a) + c * ((c : ℤ) - 1) := by
    push_cast
    ring
  have h2 : ((n + 1 : ℕ) : ℤ) - 1 + (c : ℤ) - ((a + c : ℕ) : ℤ) = (n : ℤ) - a := by
    push_cast
    ring
  rw [fMinus, h1, h2]

/-- The falling product `{e + k}_k` of brackets as a product `gammaProd` at `Q = T⁴`. -/
theorem braceFactorial_add_natCast (e k : ℕ) :
    braceFactorial ((e : ℤ) + k) k =
      (-1) ^ k * T (-(2 * k * ((e : ℤ) + k) - k * ((k : ℤ) - 1))) *
        gammaProd (T 4 : LaurentPolynomial ℤ) k e := by
  rw [braceFactorial_eq_neg]
  congr 1
  rw [gammaProd, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [T_pow]
  congr 2
  have h1 : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
  push_cast
  rw [h1]
  ring

/-- Twice the binomial coefficient `a.choose 2`, as an integer. -/
theorem cast_choose_two_mul_two (a : ℕ) : ((a.choose 2 : ℕ) : ℤ) * 2 = a * ((a : ℤ) - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

/-- The summand of the state sum of the figure-eight knot at the labels `a` and `a + c` of the
closed strands, for the dimension `a + c + e + 1`, cleared of negative powers of `T`, in terms of
Gaussian binomial coefficients and the products `gammaProd` at `Q = T⁴`. -/
theorem figureEightTerm_eq (a c e : ℕ) :
    T (4 * ((a + c + e : ℕ) : ℤ) * (((a + c + e : ℕ) : ℤ) + 1)) *
        (fPlus (a + c + e + 1) (a + c + e + 1) 0 a 0 *
          fMinus (a + c + e + 1) (a + c + e + 1) 0 (a + c) (a + c) *
          fPlus (a + c + e + 1) (a + c + e + 1) a 0 0 *
          fMinus (a + c + e + 1) (a + c + e + 1) a (a + c) c *
          T (-(2 * ((((a + c + e + 1 : ℕ) : ℤ) - 1) * 2 - 2 * ((a : ℤ) + ((a + c : ℕ) : ℤ)))))) =
      (-1) ^ a * (T 4 : LaurentPolynomial ℤ) ^ (e * e + (a + c + e) * a + a.choose 2 + 2 * a) *
        gaussBinom (T 4 : LaurentPolynomial ℤ) (a + c) c *
        gammaProd (T 4 : LaurentPolynomial ℤ) (a + c) e *
        gammaProd (T 4 : LaurentPolynomial ℤ) c e := by
  have hb1 : braceFactorial (((a + c + e : ℕ) : ℤ)) (a + c) =
      (-1) ^ (a + c) * T (-(2 * ((a + c : ℕ) : ℤ) * ((e : ℤ) + (a + c : ℕ)) -
        ((a + c : ℕ) : ℤ) * (((a + c : ℕ) : ℤ) - 1))) *
        gammaProd (T 4 : LaurentPolynomial ℤ) (a + c) e := by
    rw [← braceFactorial_add_natCast]
    congr 1
    push_cast
    ring
  have hb2 : braceFactorial (((a + c + e : ℕ) : ℤ) - a) c =
      (-1) ^ c * T (-(2 * (c : ℤ) * ((e : ℤ) + c) - (c : ℤ) * ((c : ℤ) - 1))) *
        gammaProd (T 4 : LaurentPolynomial ℤ) c e := by
    rw [← braceFactorial_add_natCast]
    congr 1
    push_cast
    ring
  rw [fPlus_apply_zero, fPlus_apply_zero, fMinus_zero_self, fMinus_add_self,
    qBinomial_eq_gaussBinom, hb1, hb2, T_pow]
  have hsign : (-1 : LaurentPolynomial ℤ) ^ (a + c) * (-1) ^ c = (-1) ^ a := by
    rw [pow_add, mul_assoc, ← mul_pow]
    simp
  have collect : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 p8 : ℤ) (G Γ1 Γ2 : LaurentPolynomial ℤ),
      T p0 * (T p1 * (T p2 * ((-1) ^ (a + c) * T p3 * Γ1)) * T p4 *
        (T p5 * (T p6 * G) * ((-1) ^ c * T p7 * Γ2)) * T p8) =
      (-1) ^ a * T (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8) * G * Γ1 * Γ2 := by
    intros
    rw [← hsign]
    simp only [T_add]
    ring
  have hch := cast_choose_two_mul_two a
  rw [collect]
  have hx : 4 * ((a + c + e : ℕ) : ℤ) * (((a + c + e : ℕ) : ℤ) + 1) +
      -((((a + c + e : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) * (((a + c + e : ℕ) : ℤ) - 2 * (a : ℤ))) +
      ((((a + c + e : ℕ) : ℤ) - 2 * ((a + c : ℕ) : ℤ)) * ((a + c + e : ℕ) : ℤ) +
        ((a + c : ℕ) : ℤ) * (((a + c : ℕ) : ℤ) - 1)) +
      -(2 * ((a + c : ℕ) : ℤ) * ((e : ℤ) + ((a + c : ℕ) : ℤ)) -
        ((a + c : ℕ) : ℤ) * (((a + c : ℕ) : ℤ) - 1)) +
      -((((a + c + e : ℕ) : ℤ) - 2 * (a : ℤ)) * (((a + c + e : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ))) +
      ((((a + c + e : ℕ) : ℤ) - 2 * (a : ℤ) - 2 * (c : ℤ)) *
        (((a + c + e : ℕ) : ℤ) - 2 * (a : ℤ)) + (c : ℤ) * ((c : ℤ) - 1)) +
      -(2 * ((c : ℤ) * (((a + c : ℕ) : ℤ) - (c : ℤ)))) +
      -(2 * (c : ℤ) * ((e : ℤ) + (c : ℤ)) - (c : ℤ) * ((c : ℤ) - 1)) +
      -(2 * ((((a + c + e + 1 : ℕ) : ℤ) - 1) * 2 - 2 * ((a : ℤ) + ((a + c : ℕ) : ℤ)))) =
      ((e * e + (a + c + e) * a + a.choose 2 + 2 * a : ℕ) : ℤ) * 4 := by
    push_cast
    linear_combination (-2 : ℤ) * hch
  rw [hx]

/-- A product of Habiro's factors `{N + j} {N - j}`, `N = k + e + 1`, cleared of negative powers
of `T`, in terms of the products `gammaProd` at `Q = T⁴`. -/
theorem prod_brace_eq (k e : ℕ) :
    T (4 * ((k + e : ℕ) : ℤ) * (((k + e : ℕ) : ℤ) + 1)) *
        ∏ j ∈ Finset.range k, brace (((k + e + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
          brace (((k + e + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) =
      (T 4 : LaurentPolynomial ℤ) ^ ((k + e + 1) * e) * gammaProd (T 4) k e *
        gammaProd (T 4) k (k + e + 1) := by
  have hterm : ∀ j ∈ Finset.range k, brace (((k + e + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
        brace (((k + e + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) =
      T (-(4 * ((k + e + 1 : ℕ) : ℤ))) * ((1 - (T 4 : LaurentPolynomial ℤ) ^ (k + e + 1 + j + 1)) *
        (1 - (T 4 : LaurentPolynomial ℤ) ^ (e + (k - 1 - j) + 1))) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h1 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
    have e1 : 4 * (((k + e + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) = ((k + e + 1 + j + 1 : ℕ) : ℤ) * 4 := by
      push_cast
      ring
    have e2 : 4 * (((k + e + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) =
        ((e + (k - 1 - j) + 1 : ℕ) : ℤ) * 4 := by
      push_cast
      rw [h1]
      ring
    have e3 : T (-(2 * (((k + e + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)))) *
        T (-(2 * (((k + e + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)))) =
        (T (-(4 * ((k + e + 1 : ℕ) : ℤ))) : LaurentPolynomial ℤ) := by
      rw [← T_add]
      congr 1
      ring
    rw [brace_eq_neg, brace_eq_neg, T_pow, T_pow, e1, e2, ← e3]
    ring
  have hx : 4 * ((k + e : ℕ) : ℤ) * (((k + e : ℕ) : ℤ) + 1) +
      (k : ℤ) * -(4 * ((k + e + 1 : ℕ) : ℤ)) = (((k + e + 1) * e : ℕ) : ℤ) * 4 := by
    push_cast
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib, T_pow,
    Finset.prod_range_reflect (fun j => 1 - (T 4 : LaurentPolynomial ℤ) ^ (e + j + 1)) k,
    T_pow, ← mul_assoc, ← T_add, hx]
  unfold gammaProd
  ring

/-- The coloured Jones polynomials of the figure-eight knot as sums of products of brackets:
the state sum of the braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` for the `N`-dimensional representation is
`∑_{k < N} ∏_{j = 1}^{k} {N + j} {N - j}`, with `{m} = v^m - v^{-m}`. -/
theorem normalized_figureEight_eq_sum_brace (N : ℕ) :
    normalized N 3 [(0, true), (1, false), (0, true), (1, false)] =
      ∑ k ∈ Finset.range N, ∏ j ∈ Finset.range k,
        brace ((N : ℤ) + ((j : ℤ) + 1)) * brace ((N : ℤ) - ((j : ℤ) + 1)) := by
  cases N with
  | zero => simp [normalized_eq_brokenTrace 0 three_ne_zero, brokenTrace]
  | succ n =>
    have hU : (T (-(4 * (n : ℤ) * ((n : ℤ) + 1))) : LaurentPolynomial ℤ) *
        T (4 * (n : ℤ) * ((n : ℤ) + 1)) = 1 := by
      rw [← T_add]
      simp
    have key : T (4 * (n : ℤ) * ((n : ℤ) + 1)) *
          normalized (n + 1) 3 [(0, true), (1, false), (0, true), (1, false)] =
        T (4 * (n : ℤ) * ((n : ℤ) + 1)) * ∑ k ∈ Finset.range (n + 1), ∏ j ∈ Finset.range k,
          brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
            brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) := by
      have h1 : ∀ b ∈ Finset.range (n + 1), T (4 * (n : ℤ) * ((n : ℤ) + 1)) *
            ∑ a ∈ Finset.range (b + 1), fPlus (n + 1) (n + 1) 0 a 0 *
              fMinus (n + 1) (n + 1) 0 b b * fPlus (n + 1) (n + 1) a 0 0 *
              fMinus (n + 1) (n + 1) a b (b - a) *
              T (-(2 * ((((n + 1 : ℕ) : ℤ) - 1) * 2 - 2 * ((a : ℤ) + b)))) =
          ∑ a ∈ Finset.range (b + 1), (-1) ^ a * (T 4 : LaurentPolynomial ℤ) ^
              ((n - a - (b - a)) * (n - a - (b - a)) + n * a + a.choose 2 + 2 * a) *
            gaussBinom (T 4 : LaurentPolynomial ℤ) (a + (b - a)) (b - a) *
            gammaProd (T 4 : LaurentPolynomial ℤ) (a + (b - a)) (n - a - (b - a)) *
            gammaProd (T 4 : LaurentPolynomial ℤ) (b - a) (n - a - (b - a)) := by
        intro b hb
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by have := Finset.mem_range.mp ha; omega⟩
        obtain ⟨e, rfl⟩ : ∃ e, n = a + c + e :=
          ⟨n - (a + c), by have := Finset.mem_range.mp hb; omega⟩
        have h2 : a + c + e - a - (a + c - a) = e := by omega
        rw [h2, Nat.add_sub_cancel_left, ← figureEightTerm_eq]
      rw [normalized_figureEight_eq_doubleSum, Finset.mul_sum, Finset.sum_congr rfl h1,
        ← sum_range_succ_sum_range_sub (fun a c => (-1) ^ a * (T 4 : LaurentPolynomial ℤ) ^
              ((n - a - c) * (n - a - c) + n * a + a.choose 2 + 2 * a) *
            gaussBinom (T 4 : LaurentPolynomial ℤ) (a + c) c *
            gammaProd (T 4 : LaurentPolynomial ℤ) (a + c) (n - a - c) *
            gammaProd (T 4 : LaurentPolynomial ℤ) c (n - a - c)) n,
        sum_figureEight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨e, rfl⟩ : ∃ e, n = k + e := ⟨n - k, by have := Finset.mem_range.mp hk; omega⟩
      rw [Nat.add_sub_cancel_left, ← prod_brace_eq]
    calc normalized (n + 1) 3 [(0, true), (1, false), (0, true), (1, false)]
        = T (-(4 * (n : ℤ) * ((n : ℤ) + 1))) * (T (4 * (n : ℤ) * ((n : ℤ) + 1)) *
            normalized (n + 1) 3 [(0, true), (1, false), (0, true), (1, false)]) := by
          rw [← mul_assoc, hU, one_mul]
      _ = _ := by rw [key, ← mul_assoc, hU, one_mul]

/-- **Habiro's formula from the state sum**: the coloured Jones polynomial of the braid word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose closure is the figure-eight knot, for the `N`-dimensional representation
is `∑_{k < N} ∏_{i = 1}^{k} (T^(4N) + T^(-4N) - T^(4i) - T^(-4i))`. -/
theorem normalized_figureEight_eq_sum (N : ℕ) :
    normalized N 3 [(0, true), (1, false), (0, true), (1, false)] =
      ∑ k ∈ Finset.range N, ∏ i ∈ Finset.range k,
        (T (4 * (N : ℤ)) + T (-(4 * (N : ℤ))) - T (4 * ((i : ℤ) + 1)) -
          T (-(4 * ((i : ℤ) + 1))) : ℤ[T;T⁻¹]) := by
  rw [normalized_figureEight_eq_sum_brace]
  refine Finset.sum_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
  have h1 : 2 * ((N : ℤ) + ((i : ℤ) + 1)) + 2 * ((N : ℤ) - ((i : ℤ) + 1)) = 4 * (N : ℤ) := by
    ring
  have h2 : 2 * ((N : ℤ) + ((i : ℤ) + 1)) + -(2 * ((N : ℤ) - ((i : ℤ) + 1))) =
      4 * ((i : ℤ) + 1) := by ring
  have h3 : -(2 * ((N : ℤ) + ((i : ℤ) + 1))) + 2 * ((N : ℤ) - ((i : ℤ) + 1)) =
      -(4 * ((i : ℤ) + 1)) := by ring
  have h4 : -(2 * ((N : ℤ) + ((i : ℤ) + 1))) + -(2 * ((N : ℤ) - ((i : ℤ) + 1))) =
      -(4 * (N : ℤ)) := by ring
  have hb : ∀ x y : ℤ, brace x * brace y =
      T (2 * x + 2 * y) - T (2 * x + -(2 * y)) - T (-(2 * x) + 2 * y) +
        T (-(2 * x) + -(2 * y)) := by
    intro x y
    simp only [brace, T_add]
    ring
  rw [hb, h1, h2, h3, h4]
  ring

/-- **The coloured Jones function of the figure-eight knot**: the function of the braid word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is Habiro's sequence `QHolonomic.figureEightSeq`. -/
theorem wordFunction_figureEight {R : Type*} [CommRing R] (t : R[T;T⁻¹]ˣ)
    (ht : (t : R[T;T⁻¹]) = T 1) :
    wordFunction R 3 [(0, true), (1, false), (0, true), (1, false)] =
      QHolonomic.figureEightSeq t :=
  wordFunction_eq_figureEightSeq _ (by norm_num) normalized_figureEight_eq_sum t ht

end ColoredJones

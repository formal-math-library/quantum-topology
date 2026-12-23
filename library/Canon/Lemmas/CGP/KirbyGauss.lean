import Canon.Lemmas.CGP.Scalars
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.GaussSum.Product
import Canon.Lemmas.GaussSum.KirbySum

/-!
# The quadratic Gauss sum of the Kirby colour

The sum over `n < r` of `q ^ (-2 n (n + 1))` is evaluated for odd `r` and for `r = 4 N + 2`.

## Main definitions

* `CGP.kirbyGauss`: the sum.

## Main results

* `CGP.kirbyGauss_four_mul_add_one`, `CGP.kirbyGauss_four_mul_add_three`,
  `CGP.kirbyGauss_four_mul_add_two`: its values.
-/

namespace CGP

open Complex Finset

/-- `q ^ (x + 2 r n) = q ^ x` for an integer `n`. -/
theorem qPow_add_two_mul_cast_mul_intCast {r : ℕ} (hr : r ≠ 0) (x : ℂ) (n : ℤ) :
    qPow r (x + 2 * r * n) = qPow r x := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold qPow
  have e : (Real.pi : ℂ) * I * (x + 2 * r * n) / r =
      Real.pi * I * x / r + n * (2 * Real.pi * I) := by
    field_simp
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If `x - y` is an integer multiple of `2 r` then `q ^ x = q ^ y`. -/
theorem qPow_eq_of_sub_eq {r : ℕ} (hr : r ≠ 0) {x y : ℂ} (n : ℤ) (h : x = y + 2 * r * n) :
    qPow r x = qPow r y := by
  rw [h, qPow_add_two_mul_cast_mul_intCast hr]

/-- The quadratic Gauss sum of the Kirby colour: `∑_{n < r} q ^ (-2 n (n + 1))`. -/
noncomputable def kirbyGauss (r : ℕ) : ℂ :=
  ∑ n ∈ range r, qPow r (-(2 * (n : ℂ) * (n + 1)))

theorem qPow_neg_two_mul_mul_succ_periodic {r : ℕ} (hr : r ≠ 0) (n : ℕ) :
    qPow r (-(2 * ((n + r : ℕ) : ℂ) * ((n + r : ℕ) + 1))) = qPow r (-(2 * (n : ℂ) * (n + 1))) := by
  refine qPow_eq_of_sub_eq hr (-(2 * (n : ℤ) + r + 1)) ?_
  push_cast
  ring

/-- Elimination of `α`: for `2 M = r - 1 + e`,
`∑_{j < r} {α + k_j} q ^ (-(k_j - e)² / 2) = {α + e} ∑_{n < r} q ^ (-2 n (n + 1))`,
where `k_j = 1 - r + 2 j`. -/
theorem sum_qBrace_mul_qPow_eq {r : ℕ} (hr : r ≠ 0) (M : ℕ) (e : ℤ)
    (hM : 2 * (M : ℤ) = r - 1 + e) (α : ℂ) :
    ∑ j ∈ range r, qBrace r (α + (1 - r + 2 * j)) * qPow r (-((1 - r + 2 * j - e) ^ 2 / 2))
      = qBrace r (α + e) * kirbyGauss r := by
  have hMc : 2 * (M : ℂ) = r - 1 + e := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hM
  set g : ℕ → ℂ := fun n => qPow r (-(2 * (n : ℂ) * (n + 1))) with hg
  have hper : ∀ n, g (n + r) = g n := fun n => qPow_neg_two_mul_mul_succ_periodic hr n
  have h1 : ∀ j ∈ range r,
      qBrace r (α + (1 - r + 2 * j)) * qPow r (-((1 - r + 2 * j - e) ^ 2 / 2))
        = qPow r (α + e) * g (j + (r - 1) * (M + 1)) - qPow r (-(α + e)) * g (j + (r - 1) * M) := by
    intro j _
    obtain ⟨R, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
    simp only [hg, Nat.add_sub_cancel]
    unfold qBrace
    rw [sub_mul, ← QPow.add, ← QPow.add, ← QPow.add, ← QPow.add]
    congr 1
    · refine qPow_eq_of_sub_eq (Nat.succ_ne_zero R)
        ((M + 1) * (2 * (j : ℤ) - 2 * M - 1 + (R + 1) * (M + 1))) ?_
      push_cast at hMc ⊢
      have he : (e : ℂ) = 2 * M - R := by linear_combination -hMc
      rw [he]
      ring
    · refine qPow_eq_of_sub_eq (Nat.succ_ne_zero R) (M * (2 * (j : ℤ) - 2 * M + 1 + (R + 1) * M)) ?_
      push_cast at hMc ⊢
      have he : (e : ℂ) = 2 * M - R := by linear_combination -hMc
      rw [he]
      ring
  rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, ← mul_sum,
    GaussBinomial.sum_range_add_of_periodic g r hper,
    GaussBinomial.sum_range_add_of_periodic g r hper]
  unfold qBrace kirbyGauss
  ring

end CGP

namespace GaussBinomial

open Finset Complex Real

/-- The signs `1` for `2 j < N` and `-1` otherwise multiply to `(-1) ^ (N / 2)` over `j < N`. -/
theorem prod_ite_two_mul_lt (N : ℕ) :
    ∏ j ∈ range N, (if 2 * j < N then (1 : ℝ) else -1) = (-1) ^ (N / 2) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have : (range N).filter (fun j => ¬ 2 * j < N) = Ico ((N + 1) / 2) N := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]
  omega

/-- `(1 - e^{2iθ}) (1 - e^{-2iθ}) = (2 sin θ)²`. -/
theorem one_sub_exp_mul_one_sub_exp_neg (θ : ℝ) :
    (1 - cexp (2 * θ * I)) * (1 - cexp (2 * ((-θ : ℝ) : ℂ) * I))
      = (((2 * Real.sin θ) ^ 2 : ℝ) : ℂ) := by
  have h3 : cexp ((θ : ℂ) * I) * cexp (-(θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  rw [one_sub_exp_two_mul, one_sub_exp_two_mul, Real.sin_neg]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination (-(4 * ((Real.sin θ : ℝ) : ℂ) ^ 2) * I * I) * h3
    + (-(4 * ((Real.sin θ : ℝ) : ℂ) ^ 2)) * Complex.I_mul_I

/-- The product of `2 sin (2π (2j+1) / (2N+1))` over `j < N` is `(-1) ^ (N / 2) √(2N+1)`. -/
theorem prod_two_sin_two_mul_odd (N : ℕ) :
    ∏ j ∈ range N, 2 * Real.sin (2 * π * (2 * j + 1) / (2 * N + 1))
      = (-1) ^ (N / 2) * Real.sqrt (2 * N + 1) := by
  set P : ℝ := ∏ j ∈ range N, 2 * Real.sin (2 * π * (2 * j + 1) / (2 * N + 1)) with hP
  have hN : (0 : ℝ) < 2 * N + 1 := by positivity
  -- positivity of the product with its signs
  have hpos : 0 < (-1 : ℝ) ^ (N / 2) * P := by
    rw [← prod_ite_two_mul_lt N, hP, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj => ?_
    have hjN : j < N := mem_range.mp hj
    have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    split_ifs with h
    · rw [one_mul]
      have h' : 2 * (j : ℝ) + 1 ≤ N := by exact_mod_cast h
      have h1 : 0 < 2 * π * (2 * (j : ℝ) + 1) / (2 * N + 1) := by positivity
      have h2 : 2 * π * (2 * (j : ℝ) + 1) / (2 * N + 1) < π := by
        rw [div_lt_iff₀ hN]
        nlinarith [Real.pi_pos]
      have := Real.sin_pos_of_pos_of_lt_pi h1 h2
      positivity
    · have h' : (N : ℝ) ≤ 2 * j := by exact_mod_cast not_lt.mp h
      have h1 : 0 < 2 * π * (2 * (j : ℝ) + 1) / (2 * N + 1) - π := by
        rw [sub_pos, lt_div_iff₀ hN]
        nlinarith [Real.pi_pos]
      have h2 : 2 * π * (2 * (j : ℝ) + 1) / (2 * N + 1) - π < π := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hN]
        nlinarith [Real.pi_pos]
      have h3 := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_sub_pi] at h3
      nlinarith
  -- the square of the product
  have hsq : P ^ 2 = 2 * N + 1 := by
    have hζ : IsPrimitiveRoot (cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ 2) (2 * N + 1) :=
      (Complex.isPrimitiveRoot_exp (2 * N + 1) (Nat.succ_ne_zero _)).pow_of_coprime 2
        (Nat.coprime_two_left.mpr ⟨N, rfl⟩)
    have h := prod_one_sub_pow_odd_mul_inv hζ
    rw [← Finset.prod_mul_distrib] at h
    have hfac : ∀ j ∈ range N,
        (1 - (cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ 2) ^ (2 * j + 1)) *
          (1 - ((cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ 2)⁻¹) ^ (2 * j + 1))
        = (((2 * Real.sin (2 * π * (2 * j + 1) / (2 * N + 1))) ^ 2 : ℝ) : ℂ) := by
      intro j _
      have hr : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have e1 : (cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ 2) ^ (2 * j + 1)
          = cexp (2 * ((2 * π * (2 * j + 1) / (2 * N + 1) : ℝ) : ℂ) * I) := by
        rw [← pow_mul, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      have e2 : ((cexp (2 * π * I / (2 * N + 1 : ℕ)) ^ 2)⁻¹) ^ (2 * j + 1)
          = cexp (2 * ((-(2 * π * (2 * j + 1) / (2 * N + 1)) : ℝ) : ℂ) * I) := by
        rw [inv_pow, e1, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [e1, e2]
      exact one_sub_exp_mul_one_sub_exp_neg _
    rw [Finset.prod_congr rfl hfac] at h
    have h' : ((P ^ 2 : ℝ) : ℂ) = ((2 * N + 1 : ℝ) : ℂ) := by
      rw [hP, ← Finset.prod_pow]
      push_cast at h ⊢
      exact h
    exact_mod_cast h'
  have hsq' : ((-1 : ℝ) ^ (N / 2) * P) ^ 2 = 2 * N + 1 := by
    rw [mul_pow, ← pow_mul, mul_comm (N / 2) 2, pow_mul, neg_one_sq, one_pow, one_mul, hsq]
  have h4 : (-1 : ℝ) ^ (N / 2) * P = Real.sqrt (2 * N + 1) := by
    rw [← hsq', Real.sqrt_sq hpos.le]
  have h5 : ((-1 : ℝ) ^ (N / 2)) * ((-1 : ℝ) ^ (N / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← h4, ← mul_assoc, h5, one_mul]

end GaussBinomial

namespace CGP

open Complex Finset GaussBinomial

/-- `q ^ (-2 n (n + 1))` is the inverse of the `n`-th triangular power of `q ^ 4`. -/
theorem qPow_neg_two_mul_mul_succ (r n : ℕ) :
    qPow r (-(2 * (n : ℂ) * (n + 1))) = (qPow r 4 ^ tri n)⁻¹ := by
  rw [← QPow.natCast_mul, ← QPow.neg]
  refine QPow.congr r ?_
  have h := congrArg (Nat.cast : ℕ → ℂ) (two_mul_tri n)
  push_cast at h
  linear_combination 2 * h

/-- The Kirby Gauss sum as a sum of inverse triangular powers of `q ^ 4`. -/
theorem kirbyGauss_eq_sum_inv_pow_tri (r : ℕ) :
    kirbyGauss r = ∑ n ∈ range r, (qPow r 4 ^ tri n)⁻¹ :=
  sum_congr rfl fun n _ => qPow_neg_two_mul_mul_succ r n

/-- `∏_{j < N} q ^ (2 (2 j + 1)) = q ^ (2 N²)`. -/
theorem prod_qPow_two_mul_odd (r N : ℕ) :
    ∏ j ∈ range N, qPow r (2 * (2 * (j : ℂ) + 1)) = qPow r (2 * (N : ℂ) ^ 2) := by
  induction N with
  | zero => simp [QPow.zero]
  | succ N ih =>
    rw [prod_range_succ, ih, ← QPow.add]
    refine QPow.congr r ?_
    push_cast
    ring

/-- The Kirby Gauss sum at an odd `r = 2 N + 1`:
`(-1) ^ (N / 2) √r (-i) ^ N q ^ (2 N²)`. -/
theorem kirbyGauss_two_mul_add_one (N : ℕ) :
    kirbyGauss (2 * N + 1) = ((-1 : ℝ) ^ (N / 2) * Real.sqrt (2 * N + 1) : ℝ) *
      ((-I) ^ N * qPow (2 * N + 1) (2 * (N : ℂ) ^ 2)) := by
  have hr : (2 * N + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hrc : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have h4 : qPow (2 * N + 1) 4 = qPow (2 * N + 1) 2 ^ 2 := by
    rw [← QPow.natCast_mul]
    refine QPow.congr _ ?_
    norm_num
  have hζ : IsPrimitiveRoot (qPow (2 * N + 1) 4) (2 * N + 1) := by
    rw [h4]
    exact (isPrimitiveRoot_qPow_two hr).pow_of_coprime 2 (Nat.coprime_two_left.mpr ⟨N, rfl⟩)
  rw [kirbyGauss_eq_sum_inv_pow_tri, sum_inv_pow_tri hζ]
  have hfac : ∀ j ∈ range N, 1 - qPow (2 * N + 1) 4 ^ (2 * j + 1)
      = ((2 * Real.sin (2 * Real.pi * (2 * j + 1) / (2 * N + 1)) : ℝ) : ℂ) *
        (-I * qPow (2 * N + 1) (2 * (2 * (j : ℂ) + 1))) := by
    intro j _
    have e1 : qPow (2 * N + 1) 4 ^ (2 * j + 1)
        = cexp (2 * ((2 * Real.pi * (2 * j + 1) / (2 * N + 1) : ℝ) : ℂ) * I) := by
      rw [← QPow.natCast_mul]
      unfold qPow
      congr 1
      push_cast at hrc ⊢
      field_simp
      ring
    have e2 : qPow (2 * N + 1) (2 * (2 * (j : ℂ) + 1))
        = cexp (((2 * Real.pi * (2 * j + 1) / (2 * N + 1) : ℝ) : ℂ) * I) := by
      unfold qPow
      congr 1
      push_cast at hrc ⊢
      field_simp
    rw [e1, e2, one_sub_exp_two_mul]
    push_cast
    ring
  rw [prod_congr rfl hfac, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
    prod_qPow_two_mul_odd, ← Complex.ofReal_prod, prod_two_sin_two_mul_odd]

end CGP

namespace CGP

open Complex Finset GaussBinomial

/-- `q ^ (r y) = e^{iπy}`. -/
theorem qPow_cast_mul {r : ℕ} (hr : r ≠ 0) (y : ℂ) : qPow r (r * y) = cexp (Real.pi * I * y) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  unfold qPow
  congr 1
  field_simp

/-- The Kirby Gauss sum at `r = 4 t + 1`: `-i √r q ^ (1/2)`. -/
theorem kirbyGauss_four_mul_add_one (t : ℕ) :
    kirbyGauss (4 * t + 1) =
      -I * (Real.sqrt ((4 * t + 1 : ℕ) : ℝ) : ℂ) * qPow (4 * t + 1) (1 / 2) := by
  have hr : (4 * t + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have e : 4 * t + 1 = 2 * (2 * t) + 1 := by ring
  have h := kirbyGauss_two_mul_add_one (2 * t)
  rw [← e] at h
  rw [h, Nat.mul_div_cancel_left t (by norm_num : 0 < 2), pow_mul, neg_sq, Complex.I_sq]
  have e2 : (2 : ℂ) * ((2 * t : ℕ) : ℂ) ^ 2
      = 1 / 2 + ((4 * t + 1 : ℕ) : ℂ) * ((4 * (t : ℂ) - 1) / 2) := by
    push_cast
    ring
  have e3 : cexp (Real.pi * I * ((4 * (t : ℂ) - 1) / 2)) = -I := by
    have : (Real.pi : ℂ) * I * ((4 * (t : ℂ) - 1) / 2) =
        t * (2 * Real.pi * I) + -Real.pi / 2 * I := by
      ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg_pi_div_two_mul_I]
  have e4 : ((2 * (2 * t : ℕ) + 1 : ℝ)) = ((4 * t + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e2, QPow.add, qPow_cast_mul hr, e3, e4]
  have e5 : ((-1 : ℂ) ^ t) * ((-1 : ℂ) ^ t) = 1 := by
    rw [← mul_pow]
    norm_num
  push_cast
  linear_combination (-(Real.sqrt (4 * (t : ℝ) + 1) : ℂ) * qPow (4 * t + 1) (1 / 2) * I) * e5

/-- The Kirby Gauss sum at `r = 4 t + 3`: `√r q ^ (1/2)`. -/
theorem kirbyGauss_four_mul_add_three (t : ℕ) :
    kirbyGauss (4 * t + 3) = (Real.sqrt ((4 * t + 3 : ℕ) : ℝ) : ℂ) * qPow (4 * t + 3) (1 / 2) := by
  have hr : (4 * t + 3 : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have e : 4 * t + 3 = 2 * (2 * t + 1) + 1 := by ring
  have h := kirbyGauss_two_mul_add_one (2 * t + 1)
  rw [← e] at h
  have hdiv : (2 * t + 1) / 2 = t := by omega
  rw [h, hdiv, pow_succ, pow_mul, neg_sq, Complex.I_sq]
  have e2 : (2 : ℂ) * ((2 * t + 1 : ℕ) : ℂ) ^ 2
      = 1 / 2 + ((4 * t + 3 : ℕ) : ℂ) * ((4 * (t : ℂ) + 1) / 2) := by
    push_cast
    ring
  have e3 : cexp (Real.pi * I * ((4 * (t : ℂ) + 1) / 2)) = I := by
    have : (Real.pi : ℂ) * I * ((4 * (t : ℂ) + 1) / 2) =
        t * (2 * Real.pi * I) + Real.pi / 2 * I := by
      ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      Complex.exp_pi_div_two_mul_I]
  have e4 : ((2 * (2 * t + 1 : ℕ) + 1 : ℝ)) = ((4 * t + 3 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e2, QPow.add, qPow_cast_mul hr, e3, e4]
  have e5 : ((-1 : ℂ) ^ t) * ((-1 : ℂ) ^ t) = 1 := by
    rw [← mul_pow]
    norm_num
  push_cast
  linear_combination (-(Real.sqrt (4 * (t : ℝ) + 3) : ℂ) * qPow (4 * t + 3) (1 / 2) * I * I) * e5
    + (-(Real.sqrt (4 * (t : ℝ) + 3) : ℂ) * qPow (4 * t + 3) (1 / 2)) * Complex.I_mul_I

end CGP

namespace CGP

open Complex Finset GaussBinomial

/-- `tri (n + (2 N + 1)) = tri n + (2 N + 1) (n + N + 1)`. -/
theorem tri_add_odd (n N : ℕ) : tri (n + (2 * N + 1)) = tri n + (2 * N + 1) * (n + N + 1) := by
  have h1 := two_mul_tri (n + (2 * N + 1))
  have h2 := two_mul_tri n
  have h3 : 2 * tri (n + (2 * N + 1)) = 2 * (tri n + (2 * N + 1) * (n + N + 1)) := by
    rw [mul_add, h1, h2]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h3

/-- `2 e^{-iπ/4} = (1 - i) √2`. -/
theorem two_mul_exp_neg_pi_div_four :
    2 * cexp (-(Real.pi / 4 : ℝ) * I) = (1 - I) * (Real.sqrt 2 : ℂ) := by
  have h : cexp (-(Real.pi / 4 : ℝ) * I)
      = (Real.sqrt 2 / 2 : ℝ) - (Real.sqrt 2 / 2 : ℝ) * I := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  rw [h]
  push_cast
  ring

/-- The Kirby Gauss sum at `r = 4 N + 2`: `(1 - i) √r q ^ (1/2)`. -/
theorem kirbyGauss_four_mul_add_two (N : ℕ) :
    kirbyGauss (4 * N + 2)
      = (1 - I) * (Real.sqrt ((4 * N + 2 : ℕ) : ℝ) : ℂ) * qPow (4 * N + 2) (1 / 2) := by
  have hm : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h42 : ((4 * N + 2 : ℕ) : ℂ) = 2 * ((2 * N + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  have hξ : qPow (4 * N + 2) 4 = cexp (2 * Real.pi * I / (2 * N + 1 : ℕ)) := by
    unfold qPow
    congr 1
    rw [h42]
    field_simp
    ring
  have hprim : IsPrimitiveRoot (qPow (4 * N + 2) 4) (2 * N + 1) := by
    rw [hξ]
    exact Complex.isPrimitiveRoot_exp (2 * N + 1) (Nat.succ_ne_zero _)
  have hper : ∀ n, (qPow (4 * N + 2) 4 ^ tri ((2 * N + 1) + n))⁻¹ =
      (qPow (4 * N + 2) 4 ^ tri n)⁻¹ := by
    intro n
    rw [Nat.add_comm (2 * N + 1) n, tri_add_odd, pow_add, pow_mul, hprim.pow_eq_one, one_pow,
      mul_one]
  have e : 4 * N + 2 = (2 * N + 1) + (2 * N + 1) := by ring
  rw [kirbyGauss_eq_sum_inv_pow_tri]
  conv_lhs => rw [e, Finset.sum_range_add]
  rw [← e, Finset.sum_congr rfl (fun n _ => hper n), ← two_mul, sum_inv_pow_tri hprim, hξ,
    prod_one_sub_exp]
  have hsqrt : Real.sqrt ((4 * N + 2 : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (2 * N + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hI : (-I) ^ N = cexp (N * (-Real.pi / 2 * I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_neg_pi_div_two_mul_I]
  have hexp : cexp (N * (-Real.pi / 2 * I)) * cexp (Real.pi * I * (N ^ 2 : ℕ) / (2 * N + 1 : ℕ))
      = cexp (-(Real.pi / 4 : ℝ) * I) * qPow (4 * N + 2) (1 / 2) := by
    unfold qPow
    rw [← Complex.exp_add, ← Complex.exp_add, h42]
    congr 1
    push_cast at hm ⊢
    have hm' : (N : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact hm
    field_simp
    ring
  rw [hI, hsqrt]
  have h2 := two_mul_exp_neg_pi_div_four
  push_cast at hexp h2 ⊢
  linear_combination (2 * (Real.sqrt (2 * (N : ℝ) + 1) : ℂ)) * hexp
    + ((Real.sqrt (2 * (N : ℝ) + 1) : ℂ) * qPow (4 * N + 2) (1 / 2)) * h2

end CGP

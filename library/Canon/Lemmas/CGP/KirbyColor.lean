/-
The Kirby colours of the unrolled quantum group of `sl(2)`: the constants `Δ₊`, `Δ₋` as Gauss sums
and as the scalars of framed circles coloured by a Kirby colour.
-/
import Canon.CGP.KirbyColor
import Canon.Lemmas.CGP.KirbyGauss
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink
import Canon.Lemmas.RelativeModular.UnrolledKirby

/-!
# The constants `Δ₊` and `Δ₋` and the Kirby colours

At `q = e^{iπ/r}` the constant `Δ₋` of `CGP.deltaMinus` is the Gauss sum
`-r q ∑_{n < r} q ^ (-2 n (n + 1))`, and it is the scalar left when a circle with framing `-1`
coloured by a Kirby colour is removed from around a strand coloured by a module `V_β` of the same
degree; `Δ₊` is its complex conjugate.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace CGP

open Complex Finset QuantumGroup UnrolledSl2

/-- `q ^ (-2 (n + 2 t) (n + 2 t + 1)) = -q ^ (-2 n (n + 1))` at `r = 4 t`. -/
theorem qPow_neg_two_mul_mul_succ_add_half {t : ℕ} (ht : t ≠ 0) (n : ℕ) :
    qPow (4 * t) (-(2 * ((2 * t + n : ℕ) : ℂ) * ((2 * t + n : ℕ) + 1))) =
      -qPow (4 * t) (-(2 * (n : ℂ) * (n + 1))) := by
  have hr : 4 * t ≠ 0 := by omega
  rw [← qPow_add_cast_self _ hr]
  refine qPow_eq_of_sub_eq hr (-((n : ℤ) + t + 1)) ?_
  push_cast
  ring

/-- The Kirby Gauss sum vanishes when `4` divides `r`. -/
theorem kirbyGauss_four_mul {t : ℕ} (ht : t ≠ 0) : kirbyGauss (4 * t) = 0 := by
  unfold kirbyGauss
  have e : 4 * t = 2 * t + 2 * t := by ring
  conv_lhs => rw [e, sum_range_add]
  rw [← e, ← sum_add_distrib]
  refine sum_eq_zero fun n _ => ?_
  rw [qPow_neg_two_mul_mul_succ_add_half ht, add_neg_cancel]

/-- `(-1) ^ (r - 1) q ^ ((r - 1)²) = -q`. -/
theorem neg_one_pow_mul_qPow_pred_sq {r : ℕ} (hr : r ≠ 0) :
    (-1) ^ (r - 1) * qPow r (((r : ℂ) - 1) ^ 2) = -qPow r 1 := by
  have h1 : qPow r (((r - 1 : ℕ) : ℂ) * r) = (-1) ^ (r - 1) := by
    rw [QPow.natCast_mul, qPow_cast_self hr]
  have h2 : qPow r (1 - r) = -qPow r 1 := by
    have h := qPow_add_cast_self (r := r) (1 - (r : ℂ)) hr
    rw [sub_add_cancel] at h
    rw [h, neg_neg]
  have e : ((r : ℂ) - 1) ^ 2 = ((r - 1 : ℕ) : ℂ) * r + (1 - r) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hr), Nat.cast_one]
    ring
  rw [e, QPow.add, h1, h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- `x² / √x = x √x` for a positive real `x`. -/
theorem sq_div_sqrt_eq {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 / (Real.sqrt x : ℂ) = x * (Real.sqrt x : ℂ) := by
  have hs : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have h : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
    rw [← ofReal_mul, Real.mul_self_sqrt hx.le]
  rw [div_eq_iff hs, mul_assoc, h, sq]

/-- `x² / √(x / 2) = x √x √2` for a positive real `x`. -/
theorem sq_div_sqrt_half_eq {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 / (Real.sqrt (x / 2) : ℂ) = x * (Real.sqrt x : ℂ) * (Real.sqrt 2 : ℂ) := by
  have hs : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = x := by
    rw [← ofReal_mul, Real.mul_self_sqrt hx.le]
  rw [Real.sqrt_div hx.le, ofReal_div, div_div_eq_mul_div, div_eq_iff hs]
  linear_combination (-(x : ℂ) * (Real.sqrt 2 : ℂ)) * h

/-- `e^{iπ/2} = i`, in the form met in `Δ₋` for `r ≡ 1` modulo `4`. -/
theorem exp_I_mul_two_mul_pi_div_four : cexp (I * (((1 : ℕ) : ℂ) + 1) * Real.pi / 4) = I := by
  have e : I * (((1 : ℕ) : ℂ) + 1) * Real.pi / 4 = (Real.pi / 2 : ℝ) * I := by
    push_cast
    ring
  rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `e^{iπ} = -1`, in the form met in `Δ₋` for `r ≡ 3` modulo `4`. -/
theorem exp_I_mul_four_mul_pi_div_four : cexp (I * (((3 : ℕ) : ℂ) + 1) * Real.pi / 4) = -1 := by
  have e : I * (((3 : ℕ) : ℂ) + 1) * Real.pi / 4 = Real.pi * I := by
    push_cast
    ring
  rw [e, exp_pi_mul_I]

/-- `√2 e^{3iπ/4} = i - 1`, in the form met in `Δ₋` for `r ≡ 2` modulo `4`. -/
theorem sqrt_two_mul_exp_I_mul_three_mul_pi_div_four :
    (Real.sqrt 2 : ℂ) * cexp (I * (((2 : ℕ) : ℂ) + 1) * Real.pi / 4) = I - 1 := by
  have e : I * (((2 : ℕ) : ℂ) + 1) * Real.pi / 4 = (Real.pi / 2 : ℝ) * I + (Real.pi / 4 : ℝ) * I := by
    push_cast
    ring
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [e, Complex.exp_add, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  linear_combination ((I - 1) / 2) * h + (1 / 2 : ℂ) * (Real.sqrt 2 : ℂ) ^ 2 * I_sq

/-- `Δ₋ = 0` when `4` divides `r`. -/
theorem deltaMinus_of_four_dvd {r : ℕ} (h : 4 ∣ r) : deltaMinus r = 0 := if_pos h

/-- `Δ₊ = 0` when `4` divides `r`. -/
theorem deltaPlus_of_four_dvd {r : ℕ} (h : 4 ∣ r) : deltaPlus r = 0 := if_pos h

/-- `Δ₋ = i r √r q^{3/2}` for `r = 4 t + 1`. -/
theorem deltaMinus_four_mul_add_one (t : ℕ) :
    deltaMinus (4 * t + 1) = I * (((4 * t + 1 : ℕ) : ℂ) *
      (Real.sqrt ((4 * t + 1 : ℕ) : ℝ) : ℂ) * qPow (4 * t + 1) (3 / 2)) := by
  have h4 : ¬ 4 ∣ 4 * t + 1 := by omega
  have he : ¬ Even (4 * t + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨2 * t, by ring⟩
  have hm : (4 * t + 1) % 4 = 1 := by omega
  have hpos : (0 : ℝ) < ((4 * t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold deltaMinus
  rw [if_neg h4, if_neg he, hm, exp_I_mul_two_mul_pi_div_four, ← ofReal_natCast (4 * t + 1),
    sq_div_sqrt_eq hpos]
  ring

/-- `Δ₋ = (i - 1) r √r q^{3/2}` for `r = 4 t + 2`. -/
theorem deltaMinus_four_mul_add_two (t : ℕ) :
    deltaMinus (4 * t + 2) = (I - 1) * (((4 * t + 2 : ℕ) : ℂ) *
      (Real.sqrt ((4 * t + 2 : ℕ) : ℝ) : ℂ) * qPow (4 * t + 2) (3 / 2)) := by
  have h4 : ¬ 4 ∣ 4 * t + 2 := by omega
  have he : Even (4 * t + 2) := ⟨2 * t + 1, by ring⟩
  have hm : (4 * t + 2) % 4 = 2 := by omega
  have hpos : (0 : ℝ) < ((4 * t + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold deltaMinus
  rw [if_neg h4, if_pos he, hm, ← ofReal_natCast (4 * t + 2), sq_div_sqrt_half_eq hpos,
    ← sqrt_two_mul_exp_I_mul_three_mul_pi_div_four]
  ring

/-- `Δ₋ = -r √r q^{3/2}` for `r = 4 t + 3`. -/
theorem deltaMinus_four_mul_add_three (t : ℕ) :
    deltaMinus (4 * t + 3) = -(((4 * t + 3 : ℕ) : ℂ) *
      (Real.sqrt ((4 * t + 3 : ℕ) : ℝ) : ℂ) * qPow (4 * t + 3) (3 / 2)) := by
  have h4 : ¬ 4 ∣ 4 * t + 3 := by omega
  have he : ¬ Even (4 * t + 3) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨2 * t + 1, by ring⟩
  have hm : (4 * t + 3) % 4 = 3 := by omega
  have hpos : (0 : ℝ) < ((4 * t + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold deltaMinus
  rw [if_neg h4, if_neg he, hm, exp_I_mul_four_mul_pi_div_four, ← ofReal_natCast (4 * t + 3),
    sq_div_sqrt_eq hpos]
  ring

/-- A sum over `H_r` is the sum over `j < r` of the values at `1 - r + 2 j`. -/
theorem sum_weightSet (r : ℕ) {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ weightSet r, f k = ∑ j ∈ range r, f (1 - (r : ℤ) + 2 * j) := by
  unfold weightSet
  rw [sum_image]
  intro a _ b _ h
  have h1 : (a : ℤ) = b := by linarith
  exact_mod_cast h1

/-- `{x + 2 r n} = {x}` for an integer `n`. -/
theorem qBrace_add_two_mul_cast_mul_intCast {r : ℕ} (hr : r ≠ 0) (x : ℂ) (n : ℤ) :
    qBrace r (x + 2 * r * n) = qBrace r x := by
  unfold qBrace
  rw [qPow_add_two_mul_cast_mul_intCast hr,
    qPow_eq_of_sub_eq hr (-n) (show -(x + 2 * r * n) = -x + 2 * r * ((-n : ℤ) : ℂ) by
      push_cast
      ring)]

/-- Elimination of `α` over `H_r`: for an integer `m` and `e = 1 - r + 2 m`,
`∑_{k ∈ H_r} {α + k} q ^ (-(k - e)² / 2) = {α + e} ∑_{n < r} q ^ (-2 n (n + 1))`. -/
theorem sum_weightSet_qBrace_mul_qPow {r : ℕ} (hr : r ≠ 0) (α : ℂ) (m : ℤ) :
    ∑ k ∈ weightSet r, qBrace r (α + k) * qPow r (-(((k : ℂ) - (1 - r + 2 * m)) ^ 2 / 2)) =
      qBrace r (α + (1 - r + 2 * m)) * kirbyGauss r := by
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hM : 0 ≤ m + r * (m.natAbs : ℤ) := by
    have h1 : -m ≤ (m.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs m
    have h2 : (m.natAbs : ℤ) ≤ r * (m.natAbs : ℤ) :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) hr1
    linarith
  obtain ⟨M, hM'⟩ := Int.eq_ofNat_of_zero_le hM
  set t : ℤ := (m.natAbs : ℤ) with ht
  have h := sum_qBrace_mul_qPow_eq hr M (1 - r + 2 * (m + r * t)) (by rw [hM']; ring) α
  have hb : qBrace r (α + ((1 - r + 2 * (m + r * t) : ℤ) : ℂ)) =
      qBrace r (α + (1 - r + 2 * m)) := by
    rw [← qBrace_add_two_mul_cast_mul_intCast hr (α + (1 - r + 2 * m)) t]
    congr 1
    push_cast
    ring
  rw [sum_weightSet, ← hb, ← h]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  · congr 1
    push_cast
    ring
  · refine qPow_eq_of_sub_eq hr (-(t * (2 * j - 2 * m)) + r * t ^ 2) ?_
    push_cast
    ring

/-- `Δ₋` is the Gauss sum `-r q ∑_{n < r} q ^ (-2 n (n + 1))`, for every `r ≥ 1`. -/
theorem deltaMinus_eq_neg_mul_kirbyGauss {r : ℕ} (hr : r ≠ 0) :
    deltaMinus r = -((r : ℂ) * qPow r 1 * kirbyGauss r) := by
  have h32 : ∀ s : ℕ, qPow s (3 / 2) = qPow s 1 * qPow s (1 / 2) := by
    intro s
    rw [← QPow.add]
    norm_num
  obtain ⟨t, rfl | rfl | rfl | rfl⟩ :
      ∃ t, r = 4 * t ∨ r = 4 * t + 1 ∨ r = 4 * t + 2 ∨ r = 4 * t + 3 := ⟨r / 4, by omega⟩
  · have ht : t ≠ 0 := by omega
    rw [deltaMinus_of_four_dvd ⟨t, rfl⟩, kirbyGauss_four_mul ht, mul_zero, neg_zero]
  · rw [deltaMinus_four_mul_add_one, kirbyGauss_four_mul_add_one, h32]
    ring
  · rw [deltaMinus_four_mul_add_two, kirbyGauss_four_mul_add_two, h32]
    ring
  · rw [deltaMinus_four_mul_add_three, kirbyGauss_four_mul_add_three, h32]
    ring

/-- The scalar of a circle with framing `-1` coloured by the Kirby colour `Ω_α` around a strand
coloured `V_β`, `β = α + 1 - r + 2 m`:
`∑_{k ∈ H_r} d(α + k) q ^ (((r - 1)² - (α + k)²) / 2) ∑_{j < r} q ^ (β (α + k + r - 1 - 2 j))
  = Δ₋ q ^ ((β² - (r - 1)²) / 2)`. -/
theorem sum_modifiedDim_mul_qPow_mul_sum_qPow {r : ℕ} (hr : r ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) :
    ∑ k ∈ weightSet r, modifiedDim r (α + k) *
        (qPow r ((((r : ℂ) - 1) ^ 2 - (α + k) ^ 2) / 2) *
          ∑ j : Fin r, qPow r ((α + (1 - r + 2 * m)) * (α + k + r - 1 - 2 * (j : ℕ)))) =
      deltaMinus r * qPow r (((α + (1 - r + 2 * m)) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  set β : ℂ := α + (1 - r + 2 * m) with hβ
  have hβint : ∀ n : ℤ, β ≠ n := by
    intro n hn
    refine hα (n - (1 - r + 2 * m)) ?_
    push_cast
    rw [← hn, hβ]
    ring
  set T : ℂ := ∑ j ∈ range r, qPow r (β * (r - 1 - 2 * j)) with hT
  have hTβ : T * qBrace r β = qBrace r (r * β) :=
    QuantumGroup.UnrolledSl2.WeightModuleB.sum_qPow_mul_qBrace β
  have hrβ : qBrace r (r * β) ≠ 0 := by
    rw [Ne, QBrace.eq_zero_iff hr]
    rintro ⟨n, hn⟩
    rw [mul_comm] at hn
    exact hβint n (mul_right_cancel₀ hr' hn)
  have hT0 : T ≠ 0 := fun h => hrβ (by rw [← hTβ, h, zero_mul])
  have hβ0 : qBrace r β ≠ 0 := fun h => hrβ (by rw [← hTβ, h, mul_zero])
  have hterm : ∀ k ∈ weightSet r, modifiedDim r (α + k) *
        (qPow r ((((r : ℂ) - 1) ^ 2 - (α + k) ^ 2) / 2) *
          ∑ j : Fin r, qPow r (β * (α + k + r - 1 - 2 * (j : ℕ)))) =
      ((-1) ^ (r - 1) * qPow r (((r : ℂ) - 1) ^ 2) * r *
          qPow r ((β ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) / qBrace r β) *
        (qBrace r (α + k) * qPow r (-(((k : ℂ) - (1 - r + 2 * m)) ^ 2 / 2))) := by
    intro k hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    have hk' : ∀ n : ℤ, α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ) ≠ n := by
      intro n hn
      refine hα (n - (1 - (r : ℤ) + 2 * (j : ℤ))) ?_
      rw [Int.cast_sub, ← hn]
      ring
    have hrk : qBrace r (r * (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ))) = qBrace r (r * β) := by
      rw [← qBrace_add_two_mul_cast_mul_intCast hr (r * β) ((j : ℤ) - m)]
      congr 1
      rw [hβ]
      push_cast
      ring
    have hA : qPow r ((((r : ℂ) - 1) ^ 2 - (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ)) ^ 2) / 2) *
        qPow r (β * (α + ((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ))) =
        qPow r (((r : ℂ) - 1) ^ 2) * qPow r ((β ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
          qPow r (-((((1 - (r : ℤ) + 2 * (j : ℤ) : ℤ) : ℂ) - (1 - r + 2 * m)) ^ 2 / 2)) := by
      rw [← QPow.add, ← QPow.add, ← QPow.add]
      apply QPow.congr
      rw [hβ]
      push_cast
      ring
    unfold modifiedDim
    rw [ModifiedDim.eq_of_not_int hr hk', hrk,
      QuantumGroup.UnrolledSl2.WeightModuleB.sum_qPow_mul_add_eq, ← hT, ← hTβ]
    rw [← mul_assoc (qPow r _) (qPow r _) T, hA]
    field_simp
  have hsum := sum_weightSet_qBrace_mul_qPow hr α m
  rw [sum_congr rfl hterm, ← mul_sum, hsum, ← hβ, deltaMinus_eq_neg_mul_kirbyGauss hr,
    neg_one_pow_mul_qPow_pred_sq hr]
  field_simp

/-- The complex conjugate of `q ^ x` is `q ^ (-x̄)`. -/
theorem QPow.conj (r : ℕ) (x : ℂ) :
    (starRingEnd ℂ) (qPow r x) = qPow r (-(starRingEnd ℂ) x) := by
  unfold qPow
  rw [← Complex.exp_conj]
  congr 1
  rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- The complex conjugate of `{x}` is `-{x̄}`. -/
theorem conj_qBrace (r : ℕ) (x : ℂ) :
    (starRingEnd ℂ) (qBrace r x) = -qBrace r ((starRingEnd ℂ) x) := by
  unfold qBrace
  rw [map_sub, QPow.conj, QPow.conj, map_neg, neg_neg]
  ring

/-- The complex conjugate of `d(α)` is `d(ᾱ)`. -/
theorem conj_modifiedDim (r : ℕ) (α : ℂ) :
    (starRingEnd ℂ) (modifiedDim r α) = modifiedDim r ((starRingEnd ℂ) α) := by
  unfold modifiedDim
  rw [map_mul, map_pow, map_neg, map_one, map_prod]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [map_div₀, conj_qBrace, conj_qBrace, neg_div_neg_eq, map_natCast, map_sub, map_add,
    map_natCast, map_natCast]

/-- `Δ₊` is the complex conjugate of `Δ₋`. -/
theorem deltaPlus_eq_conj_deltaMinus (r : ℕ) :
    deltaPlus r = (starRingEnd ℂ) (deltaMinus r) := by
  unfold deltaPlus deltaMinus
  by_cases h4 : 4 ∣ r
  · rw [if_pos h4, if_pos h4, map_zero]
  · rw [if_neg h4, if_neg h4, map_mul, map_mul, map_div₀, map_pow, map_natCast,
      Complex.conj_ofReal, QPow.conj, ← Complex.exp_conj]
    congr 3
    · rw [map_div₀, map_ofNat, map_ofNat]
      ring
    · rw [map_div₀, map_mul, map_mul, Complex.conj_I, map_add, map_natCast, map_one,
        Complex.conj_ofReal, map_ofNat]
      ring

/-- The scalar of a circle with framing `+1` coloured by the Kirby colour `Ω_α` and clasped with
the inverse braidings around a strand coloured `V_β`, `β = α + 1 - r + 2 m`:
`∑_{k ∈ H_r} d(α + k) q ^ (((α + k)² - (r - 1)²) / 2) ∑_{j < r} q ^ (-β (α + k + r - 1 - 2 j))
  = Δ₊ q ^ (((r - 1)² - β²) / 2)`. -/
theorem sum_modifiedDim_mul_qPow_mul_sum_qPow_neg {r : ℕ} (hr : r ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) :
    ∑ k ∈ weightSet r, modifiedDim r (α + k) *
        (qPow r (((α + k) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
          ∑ j : Fin r, qPow r (-((α + (1 - r + 2 * m)) * (α + k + r - 1 - 2 * (j : ℕ))))) =
      deltaPlus r * qPow r ((((r : ℂ) - 1) ^ 2 - (α + (1 - r + 2 * m)) ^ 2) / 2) := by
  have hα' : ∀ n : ℤ, (starRingEnd ℂ) α ≠ n := by
    intro n hn
    apply hα n
    have h := congrArg (starRingEnd ℂ) hn
    rwa [Complex.conj_conj, map_intCast] at h
  have h := congrArg (starRingEnd ℂ) (sum_modifiedDim_mul_qPow_mul_sum_qPow hr hα' m)
  rw [map_sum, map_mul, ← deltaPlus_eq_conj_deltaMinus, QPow.conj] at h
  have e : qPow r (-(starRingEnd ℂ) ((((starRingEnd ℂ) α + (1 - r + 2 * m)) ^ 2 -
      ((r : ℂ) - 1) ^ 2) / 2)) =
      qPow r ((((r : ℂ) - 1) ^ 2 - (α + (1 - r + 2 * m)) ^ 2) / 2) := by
    apply QPow.congr
    simp only [map_div₀, map_sub, map_pow, map_add, map_mul, Complex.conj_conj, map_natCast,
      map_intCast, map_one, map_ofNat]
    ring
  rw [e] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_sum, conj_modifiedDim, QPow.conj]
  congr 1
  · congr 1
    rw [map_add, Complex.conj_conj, map_intCast]
  · congr 1
    · apply QPow.congr
      simp only [map_div₀, map_sub, map_pow, map_add, Complex.conj_conj, map_natCast,
        map_intCast, map_one, map_ofNat]
      ring
    · refine sum_congr rfl fun j _ => ?_
      rw [QPow.conj]
      apply QPow.congr
      simp only [map_sub, map_add, map_mul, Complex.conj_conj, map_natCast,
        map_intCast, map_one, map_ofNat]

/-- The scalar of a circle with framing `+1` coloured by the Kirby colour `Ω_{-α}` around a
strand coloured `V_β`, `β = α + 1 - r + 2 m`:
`∑_{k ∈ H_r} d(-α + k) q ^ (((-α + k)² - (r - 1)²) / 2) ∑_{j < r} q ^ (β (-α + k + r - 1 - 2 j))
  = Δ₊ q ^ (((r - 1)² - β²) / 2)`. -/
theorem sum_modifiedDim_neg_mul_qPow_mul_sum_qPow {r : ℕ} (hr : r ≠ 0) {α : ℂ}
    (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) :
    ∑ k ∈ weightSet r, modifiedDim r (-α + k) *
        (qPow r (((-α + k) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
          ∑ j : Fin r, qPow r ((α + (1 - r + 2 * m)) * (-α + k + r - 1 - 2 * (j : ℕ)))) =
      deltaPlus r * qPow r ((((r : ℂ) - 1) ^ 2 - (α + (1 - r + 2 * m)) ^ 2) / 2) := by
  have hα' : ∀ n : ℤ, -α ≠ n := by
    intro n hn
    apply hα (-n)
    rw [Int.cast_neg, ← hn, neg_neg]
  have h := sum_modifiedDim_mul_qPow_mul_sum_qPow_neg hr hα' ((r : ℤ) - 1 - m)
  have e : qPow r ((((r : ℂ) - 1) ^ 2 - (-α + (1 - r + 2 * (((r : ℤ) - 1 - m : ℤ) : ℂ))) ^ 2) / 2) =
      qPow r ((((r : ℂ) - 1) ^ 2 - (α + (1 - r + 2 * m)) ^ 2) / 2) := by
    apply QPow.congr
    push_cast
    ring
  rw [e] at h
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  congr 2
  refine sum_congr rfl fun j _ => ?_
  apply QPow.congr
  push_cast
  ring

/-- A sum over the Kirby colour `Ω_α` of a function that is additive in the coefficient is the
sum over `k` in `H_r` of its values at the modules `V_{α + k}` with the coefficients
`d(α + k)`. -/
theorem kirbyColor_sum {r : ℕ} (α : ℂ) {M : Type*} [AddCommMonoid M]
    (h : WeightModuleB r → ℂ → M) (h0 : ∀ U, h U 0 = 0)
    (hadd : ∀ U c₁ c₂, h U (c₁ + c₂) = h U c₁ + h U c₂) :
    (kirbyColor r α).sum h =
      ∑ k ∈ weightSet r, h (typicalModule r (α + k)) (modifiedDim r (α + k)) := by
  unfold kirbyColor
  rw [← Finsupp.sum_finsetSum_index h0 hadd]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (h0 _)

end CGP

namespace QuantumGroup

namespace UnrolledSl2

/-- The modules `V_α` for different `α` are different objects, for `r ≥ 1`. -/
theorem typicalModule_injective {r : ℕ} (hr : r ≠ 0) : Function.Injective (typicalModule r) := by
  intro α β h
  have e : typicalModule r α ≅ typicalModule r β := eqToIso h
  have h1 := eq_of_highestWeightRep_iso hr _ _ ((ObjectProperty.ι _).mapIso e)
  linear_combination h1

namespace WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The twist of the module `V_γ` is the scalar `q ^ ((γ² - (r - 1)²) / 2)`, for a natural
automorphism `θ` of the identity functor whose components are inverse to the ribbon operator. -/
theorem hom_app_typicalModule_eq_smul (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (γ : ℂ) :
    θ.hom.app (typicalModule r γ) =
      CGP.qPow r ((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) • 𝟙 (typicalModule r γ) := by
  have hr : 0 < r := NeZero.pos r
  have hc := hwCoeff_cast_self r (γ + r - 1)
  have h1 := typicalModule_end_eq_smul_id hr γ (θ.hom.app (typicalModule r γ))
  set a : ℂ := (θ.hom.app (typicalModule r γ)).hom.1 (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ with ha
  have h2 := hθ (typicalModule r γ) (Pi.single ⟨0, hr⟩ 1)
  have h3 : (θ.hom.app (typicalModule r γ)).hom.1 (Pi.single ⟨0, hr⟩ 1) =
      a • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
    conv_lhs => rw [h1]
    rfl
  have h4 := ribbonSum_highestWeightRep_single hc le_rfl (⟨0, hr⟩ : Fin r)
  rw [h3, map_smul] at h2
  have h5 : a * CGP.qPow r (((r - 1 : ℕ) : ℂ) * (γ + r - 1) - (γ + r - 1) ^ 2 / 2) = 1 := by
    have h6 := congrFun (h2.symm.trans (congrArg (fun v => a • v) h4)) ⟨0, hr⟩
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h6
    exact h6.symm
  rw [h1]
  congr 1
  have e : (γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2 =
      -(((r - 1 : ℕ) : ℂ) * (γ + r - 1) - (γ + r - 1) ^ 2 / 2) := by
    rw [Nat.cast_sub hr, Nat.cast_one]
    ring
  rw [e, CGP.QPow.neg]
  exact eq_inv_of_mul_eq_one_left h5

/-- Whiskering on the left is linear. -/
theorem whiskerLeft_smul (W : WeightModuleB r) {U U' : WeightModuleB r} (c : ℂ) (f : U ⟶ U') :
    W ◁ (c • f) = c • (W ◁ f) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.lTensor_smul _ _ _

/-- Whiskering on the right is linear. -/
theorem smul_whiskerRight {V V' : WeightModuleB r} (c : ℂ) (f : V ⟶ V') (X : WeightModuleB r) :
    (c • f) ▷ X = c • (f ▷ X) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.rTensor_smul _ _ _

/-- The right partial trace is linear. -/
theorem rightPartialTrace_smul (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    {V V' : WeightModuleB r} (U : WeightModuleB r) (c : ℂ) (g : V ⊗ U ⟶ V' ⊗ U) :
    ModifiedTrace.rightPartialTrace θ U (c • g) = c • ModifiedTrace.rightPartialTrace θ U g := by
  unfold ModifiedTrace.rightPartialTrace
  rw [smul_whiskerRight]
  simp only [Linear.comp_smul, Linear.smul_comp]

/-- The inverse of the twist of the module `V_γ` is the scalar `q ^ (((r - 1)² - γ²) / 2)`, for a
natural automorphism `θ` of the identity functor whose components are inverse to the ribbon
operator. -/
theorem inv_app_typicalModule_eq_smul (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (γ : ℂ) :
    θ.inv.app (typicalModule r γ) =
      CGP.qPow r ((((r : ℂ) - 1) ^ 2 - γ ^ 2) / 2) • 𝟙 (typicalModule r γ) := by
  have h := hom_app_typicalModule_eq_smul θ hθ γ
  have h1 : θ.hom.app (typicalModule r γ) ≫ θ.inv.app (typicalModule r γ) =
      𝟙 (typicalModule r γ) := θ.hom_inv_id_app _
  rw [h, Linear.smul_comp] at h1
  have h2 : (𝟙 (typicalModule r γ) : typicalModule r γ ⟶ typicalModule r γ) ≫
      θ.inv.app (typicalModule r γ) = θ.inv.app (typicalModule r γ) := Category.id_comp _
  rw [h2] at h1
  have e : (((r : ℂ) - 1) ^ 2 - γ ^ 2) / 2 = -((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) := by ring
  rw [e]
  calc θ.inv.app (typicalModule r γ)
      = (CGP.qPow r (-((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) *
          CGP.qPow r ((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) • θ.inv.app (typicalModule r γ) := by
        rw [CGP.qPow_neg_mul_qPow, one_smul]
    _ = CGP.qPow r (-((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) • 𝟙 (typicalModule r γ) := by
        rw [← smul_smul, h1]

/-- A circle coloured `V_γ` with framing `-1` around a strand coloured `V_β` acts on the strand
as the scalar `q ^ (((r - 1)² - γ²) / 2) ∑_{j < r} q ^ (β (γ + r - 1 - 2 j))`. -/
theorem rightPartialTrace_monodromy_comp_inv_typicalModule
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (β γ : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
        ((β_ (typicalModule r β) (typicalModule r γ)).hom ≫
          (β_ (typicalModule r γ) (typicalModule r β)).hom ≫
            typicalModule r β ◁ θ.inv.app (typicalModule r γ)) =
      (CGP.qPow r ((((r : ℂ) - 1) ^ 2 - γ ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (β * (γ + r - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r β) := by
  rw [inv_app_typicalModule_eq_smul θ hθ, whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, rightPartialTrace_smul,
    rightPartialTrace_monodromy_typicalModule θ hθ, smul_smul]

/-- **The constant `Δ₋` as the scalar of a framed circle.**  A circle with framing `-1` coloured
by the Kirby colour `Ω_α`, `α` not an integer, around a strand coloured by a module `V_β` of the
degree of `Ω_α` (`β = α + 1 - r + 2 m`) acts on the strand as `Δ₋` times the twist of `V_β`. -/
theorem kirbyColor_sum_smul_rightPartialTrace_eq_deltaMinus_smul
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) (hβ : β = α + (1 - r + 2 * m)) :
    ((CGP.kirbyColor r α).sum fun U c => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ θ.inv.app U)) =
      CGP.deltaMinus r • θ.hom.app (typicalModule r β) := by
  have hexp := CGP.kirbyColor_sum (r := r) α
    (fun (U : WeightModuleB r) (c : ℂ) => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ θ.inv.app U))
    (fun U => zero_smul ℂ _) (fun U c₁ c₂ => add_smul c₁ c₂ _)
  rw [hexp]
  have hterm : ∀ k ∈ CGP.weightSet r,
      CGP.modifiedDim r (α + k) • ModifiedTrace.rightPartialTrace θ (typicalModule r (α + k))
          ((β_ (typicalModule r β) (typicalModule r (α + k))).hom ≫
            (β_ (typicalModule r (α + k)) (typicalModule r β)).hom ≫
              typicalModule r β ◁ θ.inv.app (typicalModule r (α + k))) =
      (CGP.modifiedDim r (α + k) * (CGP.qPow r ((((r : ℂ) - 1) ^ 2 - (α + k) ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (β * (α + k + r - 1 - 2 * (j : ℕ))))) •
          𝟙 (typicalModule r β) := by
    intro k _
    rw [rightPartialTrace_monodromy_comp_inv_typicalModule θ hθ, smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hβ,
    CGP.sum_modifiedDim_mul_qPow_mul_sum_qPow (NeZero.ne r) hα m,
    hom_app_typicalModule_eq_smul θ hθ, smul_smul]

/-- A circle coloured `V_γ` with framing `+1` around a strand coloured `V_β` acts on the strand
as the scalar `q ^ ((γ² - (r - 1)²) / 2) ∑_{j < r} q ^ (β (γ + r - 1 - 2 j))`. -/
theorem rightPartialTrace_monodromy_comp_hom_typicalModule
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (β γ : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
        ((β_ (typicalModule r β) (typicalModule r γ)).hom ≫
          (β_ (typicalModule r γ) (typicalModule r β)).hom ≫
            typicalModule r β ◁ θ.hom.app (typicalModule r γ)) =
      (CGP.qPow r ((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (β * (γ + r - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r β) := by
  rw [hom_app_typicalModule_eq_smul θ hθ, whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, rightPartialTrace_smul,
    rightPartialTrace_monodromy_typicalModule θ hθ, smul_smul]

/-- **The constant `Δ₊` as the scalar of a framed circle.**  A circle with framing `+1` coloured
by the Kirby colour `Ω_{-α}`, `α` not an integer, around a strand coloured by a module `V_β` of
the opposite degree (`β = α + 1 - r + 2 m`) acts on the strand as `Δ₊` times the inverse of the
twist of `V_β`. -/
theorem kirbyColor_neg_sum_smul_rightPartialTrace_eq_deltaPlus_smul
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) (hβ : β = α + (1 - r + 2 * m)) :
    ((CGP.kirbyColor r (-α)).sum fun U c => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ θ.hom.app U)) =
      CGP.deltaPlus r • θ.inv.app (typicalModule r β) := by
  have hexp := CGP.kirbyColor_sum (r := r) (-α)
    (fun (U : WeightModuleB r) (c : ℂ) => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ θ.hom.app U))
    (fun U => zero_smul ℂ _) (fun U c₁ c₂ => add_smul c₁ c₂ _)
  rw [hexp]
  have hterm : ∀ k ∈ CGP.weightSet r,
      CGP.modifiedDim r (-α + k) • ModifiedTrace.rightPartialTrace θ (typicalModule r (-α + k))
          ((β_ (typicalModule r β) (typicalModule r (-α + k))).hom ≫
            (β_ (typicalModule r (-α + k)) (typicalModule r β)).hom ≫
              typicalModule r β ◁ θ.hom.app (typicalModule r (-α + k))) =
      (CGP.modifiedDim r (-α + k) * (CGP.qPow r (((-α + k) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (β * (-α + k + r - 1 - 2 * (j : ℕ))))) •
          𝟙 (typicalModule r β) := by
    intro k _
    rw [rightPartialTrace_monodromy_comp_hom_typicalModule θ hθ, smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hβ,
    CGP.sum_modifiedDim_neg_mul_qPow_mul_sum_qPow (NeZero.ne r) hα m,
    inv_app_typicalModule_eq_smul θ hθ, smul_smul]

/-- The inverse of the braiding undoes the braiding, on vectors. -/
theorem braiding_inv_hom_apply (V W : WeightModuleB r) (y : (V ⊗ W).obj.V) :
    (β_ V W).inv.hom.1 ((β_ V W).hom.hom.1 y) = y :=
  congrArg (fun g : V ⊗ W ⟶ V ⊗ W => g.hom.1 y) (β_ V W).hom_inv_id

/-- The braiding undoes its inverse, on vectors. -/
theorem braiding_hom_inv_apply (V W : WeightModuleB r) (y : (W ⊗ V).obj.V) :
    (β_ V W).hom.hom.1 ((β_ V W).inv.hom.1 y) = y :=
  congrArg (fun g : W ⊗ V ⟶ W ⊗ V => g.hom.1 y) (β_ V W).inv_hom_id

/-- The open Hopf link of `V_γ` around `V_β` with the inverse braidings, for a natural
automorphism `θ` of the identity functor whose components are inverse to the ribbon operator:
the right partial trace over `V_γ` of the inverse of the double braiding of `V_β ⊗ V_γ` is the
scalar `∑_{j < r} q ^ (-β (γ + r - 1 - 2 j))`. -/
theorem rightPartialTrace_inv_monodromy_typicalModule
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (β γ : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
        ((β_ (typicalModule r γ) (typicalModule r β)).inv ≫
          (β_ (typicalModule r β) (typicalModule r γ)).inv) =
      (∑ j : Fin r, CGP.qPow r (-(β * (γ + r - 1 - 2 * (j : ℕ))))) • 𝟙 (typicalModule r β) := by
  have hr : 0 < r := NeZero.pos r
  have hcβ := hwCoeff_cast_self r (β + r - 1)
  have hcγ := hwCoeff_cast_self r (γ + r - 1)
  have hlt : r - 1 < r := by omega
  have hl : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  have h1 := typicalModule_end_eq_smul_id hr β (ModifiedTrace.rightPartialTrace θ
    (typicalModule r γ) ((β_ (typicalModule r γ) (typicalModule r β)).inv ≫
      (β_ (typicalModule r β) (typicalModule r γ)).inv))
  set P := ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
    ((β_ (typicalModule r γ) (typicalModule r β)).inv ≫
      (β_ (typicalModule r β) (typicalModule r γ)).inv) with hP
  have h2 : P.hom.1 (Pi.single ⟨r - 1, hlt⟩ 1) =
      (P.hom.1 (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩) • (Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ) := by
    conv_lhs => rw [h1]
    rfl
  have h3 : P.hom.1 (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩ = P.hom.1 (Pi.single ⟨r - 1, hlt⟩ 1) ⟨r - 1, hlt⟩ := by
    rw [h2, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [h1, h3]
  congr 1
  rw [hP, rightPartialTrace_hom_val_apply_of_ribbonSum θ hθ (typicalModule r γ)
    (Pi.basisFun ℂ (Fin r)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : (Pi.basisFun ℂ (Fin r)).coord j = LinearMap.proj j := by
    refine LinearMap.ext fun w => ?_
    rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  -- weights
  have hx : (typicalModule r β).obj.ρ H (Pi.single ⟨r - 1, hlt⟩ 1) =
      (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) • (Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ) :=
    highestWeightRep_H_single hcβ ⟨r - 1, hlt⟩
  have hFx : (typicalModule r β).obj.ρ F (Pi.single ⟨r - 1, hlt⟩ 1) = 0 :=
    highestWeightRep_F_single_last hcβ (i := r - 1) (by omega)
  have hu : (typicalModule r γ).obj.ρ H (Pi.single j 1) =
      (γ + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single hcγ j
  -- the first inverse braiding
  have hb1 := braiding_apply_tmul_of_F_apply_eq_zero hu hx hFx
  have hinv1 : (β_ (typicalModule r γ) (typicalModule r β)).inv.hom.1
      ((Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ)) =
      CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) / 2)) •
        ((Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ)) := by
    have h4 := congrArg (β_ (typicalModule r γ) (typicalModule r β)).inv.hom.1 hb1
    rw [braiding_inv_hom_apply, map_smul] at h4
    rw [h4, smul_smul, CGP.qPow_neg_mul_qPow, one_smul]
  -- the coefficient functional, through the braiding
  have key : (LinearMap.proj (⟨r - 1, hlt⟩ : Fin r) : (Fin r → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
        (TensorProduct.rid ℂ (Fin r → ℂ)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (LinearMap.proj j ∘ₗ ((typicalModule r γ).obj.ρ Kinv ^ (r - 1))) =
      CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ)) -
          (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) * (γ + r - 1 - 2 * (j : ℕ)) / 2) •
        ((LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj j)
            (LinearMap.proj (⟨r - 1, hlt⟩ : Fin r))) ∘ₗ
          (β_ (typicalModule r β) (typicalModule r γ)).hom.hom.1) := by
    refine TensorProduct.ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring
      (LinearMap.pi_ext' fun m => LinearMap.ext_ring ?_))
    have hwi : (typicalModule r β).obj.ρ H (Pi.single i 1) =
        (β + r - 1 - 2 * (i : ℕ)) • (Pi.single i 1 : Fin r → ℂ) := highestWeightRep_H_single hcβ i
    have hum : (typicalModule r γ).obj.ρ H (Pi.single m 1) =
        (γ + r - 1 - 2 * (m : ℕ)) • (Pi.single m 1 : Fin r → ℂ) := highestWeightRep_H_single hcγ m
    have hK : ((typicalModule r γ).obj.ρ Kinv ^ (r - 1)) (Pi.single m 1) j =
        CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ))) *
          (Pi.single m 1 : Fin r → ℂ) j :=
      highestWeightRep_Kinv_pow_apply hcγ (r - 1) (Pi.single m 1) j
    have hE : ∀ n : ℕ, n ≠ 0 → ((typicalModule r β).obj.ρ E ^ n) (Pi.single i 1) ⟨r - 1, hlt⟩ = 0 := by
      intro n hn
      have h5 := highestWeightRep_E_pow_apply hcβ n (Pi.single i 1) ⟨r - 1, hlt⟩
      rw [dif_neg (by simp only; omega)] at h5
      exact h5
    have hc := braiding_apply_tmul (V := typicalModule r β) (W := typicalModule r γ) hwi hum
    change (LinearMap.proj (⟨r - 1, hlt⟩ : Fin r) : (Fin r → ℂ) →ₗ[ℂ] ℂ)
        (TensorProduct.rid ℂ (Fin r → ℂ) (TensorProduct.map LinearMap.id
          (LinearMap.proj j ∘ₗ ((typicalModule r γ).obj.ρ Kinv ^ (r - 1)))
          ((Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single m 1 : Fin r → ℂ)))) =
      CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ)) -
          (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) * (γ + r - 1 - 2 * (j : ℕ)) / 2) *
        LinearMap.mul' ℂ ℂ (TensorProduct.map (LinearMap.proj j)
          (LinearMap.proj (⟨r - 1, hlt⟩ : Fin r))
          ((β_ (typicalModule r β) (typicalModule r γ)).hom.hom.1
            ((Pi.single i 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single m 1 : Fin r → ℂ))))
    rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, hK, hc, map_sum,
      map_sum, Finset.sum_eq_single 0]
    · rw [map_smul, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.proj_apply,
        LinearMap.proj_apply, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
        rCoeff_zero, smul_eq_mul]
      by_cases hm : m = j
      · by_cases hi : i = ⟨r - 1, hlt⟩
        · subst hm hi
          simp only [Pi.single_eq_same, mul_one, one_mul]
          rw [← CGP.QPow.add]
          apply CGP.QPow.congr
          push_cast
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hi), mul_zero]
      · simp only [Pi.single_eq_of_ne (Ne.symm hm), mul_zero, zero_mul]
    · intro n _ hn
      rw [map_smul, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.proj_apply,
        LinearMap.proj_apply, hE n hn, mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hr) h
  -- conclusion
  have hz : (TensorProduct.rid ℂ (Fin r → ℂ) (TensorProduct.map LinearMap.id
        (LinearMap.proj j ∘ₗ ((typicalModule r γ).obj.ρ Kinv ^ (r - 1)))
        ((β_ (typicalModule r β) (typicalModule r γ)).inv.hom.1
          ((Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ)))))
        ⟨r - 1, hlt⟩ =
      CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ)) -
          (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) * (γ + r - 1 - 2 * (j : ℕ)) / 2) *
        LinearMap.mul' ℂ ℂ (TensorProduct.map (LinearMap.proj j)
          (LinearMap.proj (⟨r - 1, hlt⟩ : Fin r))
          ((β_ (typicalModule r β) (typicalModule r γ)).hom.hom.1
            ((β_ (typicalModule r β) (typicalModule r γ)).inv.hom.1
              ((Pi.single j 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ))))) :=
    LinearMap.congr_fun key _
  rw [braiding_hom_inv_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.proj_apply,
    LinearMap.proj_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one] at hz
  have hf : ((β_ (typicalModule r γ) (typicalModule r β)).inv ≫
      (β_ (typicalModule r β) (typicalModule r γ)).inv).hom.1
        ((Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin r)) j) =
      (β_ (typicalModule r β) (typicalModule r γ)).inv.hom.1
        ((β_ (typicalModule r γ) (typicalModule r β)).inv.hom.1
          ((Pi.single ⟨r - 1, hlt⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [hf, hinv1, map_smul, map_smul, map_smul, Pi.smul_apply, hcoord]
  refine (congrArg (fun t => CGP.qPow r (-((γ + r - 1 - 2 * (j : ℕ)) *
    (β + r - 1 - 2 * ((r - 1 : ℕ) : ℂ)) / 2)) • t) hz).trans ?_
  rw [smul_eq_mul, ← CGP.QPow.add]
  apply CGP.QPow.congr
  rw [hl]
  ring

/-- A circle coloured `V_γ` with framing `+1`, clasped with the inverse braidings around a strand
coloured `V_β`, acts on the strand as the scalar
`q ^ ((γ² - (r - 1)²) / 2) ∑_{j < r} q ^ (-β (γ + r - 1 - 2 j))`. -/
theorem rightPartialTrace_inv_monodromy_comp_hom_typicalModule
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (β γ : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r γ)
        ((β_ (typicalModule r γ) (typicalModule r β)).inv ≫
          (β_ (typicalModule r β) (typicalModule r γ)).inv ≫
            typicalModule r β ◁ θ.hom.app (typicalModule r γ)) =
      (CGP.qPow r ((γ ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (-(β * (γ + r - 1 - 2 * (j : ℕ))))) • 𝟙 (typicalModule r β) := by
  rw [hom_app_typicalModule_eq_smul θ hθ, whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id, rightPartialTrace_smul,
    rightPartialTrace_inv_monodromy_typicalModule θ hθ, smul_smul]

/-- **The constant `Δ₊` as the scalar of a framed circle, with the inverse braidings.**  A circle
with framing `+1` coloured by the Kirby colour `Ω_α`, `α` not an integer, and clasped with the
inverse braidings around a strand coloured by a module `V_β` of the degree of `Ω_α`
(`β = α + 1 - r + 2 m`) acts on the strand as `Δ₊` times the inverse of the twist of `V_β`. -/
theorem kirbyColor_sum_smul_rightPartialTrace_inv_eq_deltaPlus_smul
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (m : ℤ) (hβ : β = α + (1 - r + 2 * m)) :
    ((CGP.kirbyColor r α).sum fun U c => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ U (typicalModule r β)).inv ≫ (β_ (typicalModule r β) U).inv ≫
          typicalModule r β ◁ θ.hom.app U)) =
      CGP.deltaPlus r • θ.inv.app (typicalModule r β) := by
  have hexp := CGP.kirbyColor_sum (r := r) α
    (fun (U : WeightModuleB r) (c : ℂ) => c • ModifiedTrace.rightPartialTrace θ U
        ((β_ U (typicalModule r β)).inv ≫ (β_ (typicalModule r β) U).inv ≫
          typicalModule r β ◁ θ.hom.app U))
    (fun U => zero_smul ℂ _) (fun U c₁ c₂ => add_smul c₁ c₂ _)
  rw [hexp]
  have hterm : ∀ k ∈ CGP.weightSet r,
      CGP.modifiedDim r (α + k) • ModifiedTrace.rightPartialTrace θ (typicalModule r (α + k))
          ((β_ (typicalModule r (α + k)) (typicalModule r β)).inv ≫
            (β_ (typicalModule r β) (typicalModule r (α + k))).inv ≫
              typicalModule r β ◁ θ.hom.app (typicalModule r (α + k))) =
      (CGP.modifiedDim r (α + k) * (CGP.qPow r (((α + k) ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) *
        ∑ j : Fin r, CGP.qPow r (-(β * (α + k + r - 1 - 2 * (j : ℕ)))))) •
          𝟙 (typicalModule r β) := by
    intro k _
    rw [rightPartialTrace_inv_monodromy_comp_hom_typicalModule θ hθ, smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hβ,
    CGP.sum_modifiedDim_mul_qPow_mul_sum_qPow_neg (NeZero.ne r) hα m,
    inv_app_typicalModule_eq_smul θ hθ, smul_smul]

end WeightModuleB

end UnrolledSl2

end QuantumGroup

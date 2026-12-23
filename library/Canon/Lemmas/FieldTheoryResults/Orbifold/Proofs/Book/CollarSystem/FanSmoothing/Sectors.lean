/-
The sectors of a regular fan in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination

/-!
# Sectors of a regular fan

The lines through the origin at the multiples of the angle `π / p` cut the plane into `2 * p`
sectors, each spanned by two unit vectors with non-negative weights.  Two such expressions of one
point are equal, or lie on a common ray of neighbouring sectors, or vanish.

## Main results

* `FieldTheoryResults.Orbifold.sector_cases`: when two expressions in sectors give the same point.
-/

open Complex Real

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The unit complex number at the angle `π / p`. -/
def fanRoot (p : ℕ) : ℂ :=
  Complex.exp ((π / p : ℝ) * I)

/-- Powers of the root are read off sine and cosine. -/
theorem fanRoot_pow (p n : ℕ) :
    fanRoot p ^ n = (Real.cos (n * (π / p)) : ℂ) + (Real.sin (n * (π / p)) : ℂ) * I := by
  rw [fanRoot, ← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    ← Complex.exp_mul_I]
  congr 1
  push_cast
  ring

/-- The imaginary part of a point of a turned sector. -/
theorem im_fanRoot_pow_mul (p n : ℕ) (s t : ℝ) :
    (fanRoot p ^ n * (s + t * fanRoot p)).im =
      s * Real.sin (n * (π / p)) + t * Real.sin ((n + 1 : ℕ) * (π / p)) := by
  have h : fanRoot p ^ n * (s + t * fanRoot p) = s * fanRoot p ^ n + t * fanRoot p ^ (n + 1) := by
    ring
  rw [h, fanRoot_pow, fanRoot_pow]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.add_im, Complex.mul_im,
    Complex.add_re, Complex.mul_re]

/-- The root has order dividing twice the number. -/
theorem fanRoot_pow_two_mul {p : ℕ} (hp : p ≠ 0) : fanRoot p ^ (2 * p) = 1 := by
  have h : ((2 * p : ℕ) : ℝ) * (π / p) = 2 * π := by
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
    push_cast
    field_simp
  rw [fanRoot_pow, h]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exponents matter only modulo twice the number. -/
theorem fanRoot_pow_mod {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    fanRoot p ^ (n % (2 * p)) = fanRoot p ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 * p)]
  rw [pow_add, pow_mul, fanRoot_pow_two_mul hp, one_pow, mul_one]

/-- The root is not zero. -/
theorem fanRoot_ne_zero (p : ℕ) : fanRoot p ≠ 0 :=
  Complex.exp_ne_zero _

/-- The angle of a fan with at least four rays has positive sine. -/
theorem sin_fanAngle_pos {p : ℕ} (hp : 2 ≤ p) : 0 < Real.sin (π / p) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [Real.pi_pos]

/-- The sine of a multiple of the angle below a half turn is positive. -/
theorem sin_mul_fanAngle_pos {p n : ℕ} (h0 : 0 < n) (h : n < p) :
    0 < Real.sin (n * (π / p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast h0.trans h
  have h' : (n : ℝ) < p := by exact_mod_cast h
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hp, mul_comm π]
  exact mul_lt_mul_of_pos_right h' Real.pi_pos

/-- The sine of a multiple of the angle between a half turn and a whole one is negative. -/
theorem sin_mul_fanAngle_neg {p n : ℕ} (h0 : p < n) (h : n < 2 * p) :
    Real.sin (n * (π / p)) < 0 := by
  have hp : (p : ℝ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have h' := sin_mul_fanAngle_pos (p := p) (n := n - p) (by omega) (by omega)
  rw [Nat.cast_sub h0.le, sub_mul, mul_div_cancel₀ π hp, Real.sin_sub_pi] at h'
  linarith

/-- A point in the first sector has unique weights. -/
theorem weights_eq_of_sector_eq {p : ℕ} (hp : 2 ≤ p) {s t s' t' : ℝ}
    (h : (s : ℂ) + t * fanRoot p = s' + t' * fanRoot p) : s = s' ∧ t = t' := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  have hE := fanRoot_pow p 1
  rw [pow_one] at hE
  rw [hE] at h1 h2
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Nat.cast_one, one_mul, zero_mul, mul_zero,
    mul_one, add_zero, zero_add, sub_zero] at h1 h2
  have ht : t = t' := mul_right_cancel₀ (sin_fanAngle_pos hp).ne' h1
  exact ⟨by subst ht; linarith, ht⟩

/-- A point of the first sector that lies in the sector turned by `d` steps. -/
theorem sector_key {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (h1 : 1 ≤ d) (h2 : d + 2 ≤ 2 * p)
    {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (h : (s : ℂ) + t * fanRoot p = fanRoot p ^ d * (s' + t' * fanRoot p)) :
    s = 0 ∧ t' = 0 ∧ t = s' ∧ (d = 1 ∨ s' = 0) := by
  have hsin := sin_fanAngle_pos hp
  have hp0 : (p : ℝ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have hA := congrArg Complex.im h
  rw [im_fanRoot_pow_mul] at hA
  have hA' : t * Real.sin (π / p) =
      s' * Real.sin (d * (π / p)) + t' * Real.sin ((d + 1 : ℕ) * (π / p)) := by
    rw [← hA, ← one_mul ((s : ℂ) + t * fanRoot p), ← pow_zero (fanRoot p), im_fanRoot_pow_mul]
    simp
  -- the same after one step back
  have hB : -s * Real.sin (π / p) =
      s' * Real.sin ((d - 1 : ℕ) * (π / p)) + t' * Real.sin (d * (π / p)) := by
    have h' : fanRoot p ^ (2 * p - 1) * ((s : ℂ) + t * fanRoot p) =
        fanRoot p ^ (d - 1) * (s' + t' * fanRoot p) := by
      rw [h, ← mul_assoc, ← pow_add, show 2 * p - 1 + d = 2 * p + (d - 1) by omega, pow_add,
        fanRoot_pow_two_mul (by omega), one_mul]
    have h'' := congrArg Complex.im h'
    rw [im_fanRoot_pow_mul, im_fanRoot_pow_mul, show d - 1 + 1 = d by omega,
      show 2 * p - 1 + 1 = 2 * p by omega] at h''
    rw [← h'', Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sub_mul,
      one_mul, mul_assoc, mul_div_cancel₀ π hp0, Real.sin_two_pi_sub, Real.sin_two_pi]
    ring
  have zero_of : s' = 0 → t' = 0 → s = 0 ∧ t' = 0 ∧ t = s' ∧ (d = 1 ∨ s' = 0) := by
    intro e e'
    subst e e'
    simp only [zero_mul, add_zero, mul_eq_zero, neg_eq_zero, hsin.ne', or_false] at hA' hB
    exact ⟨hB, rfl, hA', .inr rfl⟩
  rcases h1.eq_or_lt with rfl | hd
  · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, zero_add,
      Nat.cast_one, one_mul] at hB
    have e : t' = 0 := by nlinarith [mul_nonneg hs hsin.le, mul_nonneg ht' hsin.le]
    subst e
    simp only [zero_mul, add_zero, Nat.cast_one, one_mul] at hA'
    refine ⟨?_, rfl, mul_right_cancel₀ hsin.ne' hA', .inl rfl⟩
    nlinarith
  · have e : s' = 0 ∧ t' = 0 := by
      rcases lt_trichotomy d p with hlt | rfl | hgt
      · have a := sin_mul_fanAngle_pos (p := p) (n := d - 1) (by omega) (by omega)
        have b := sin_mul_fanAngle_pos (p := p) (n := d) (by omega) hlt
        exact ⟨by nlinarith [mul_nonneg hs hsin.le, mul_nonneg ht' b.le],
          by nlinarith [mul_nonneg hs hsin.le, mul_nonneg hs' a.le]⟩
      · have a := sin_mul_fanAngle_pos (p := d) (n := d - 1) (by omega) (by omega)
        have b := sin_mul_fanAngle_neg (p := d) (n := d + 1) (by omega) (by omega)
        rw [mul_div_cancel₀ π hp0, Real.sin_pi] at hA' hB
        exact ⟨by nlinarith [mul_nonneg hs hsin.le], by nlinarith [mul_nonneg ht hsin.le]⟩
      · have a := sin_mul_fanAngle_neg (p := p) (n := d) hgt (by omega)
        have b := sin_mul_fanAngle_neg (p := p) (n := d + 1) (by omega) (by omega)
        exact ⟨by nlinarith [mul_nonneg ht hsin.le, mul_nonneg ht' (neg_pos.2 b).le],
          by nlinarith [mul_nonneg ht hsin.le, mul_nonneg hs' (neg_pos.2 a).le]⟩
    exact zero_of e.1 e.2

/-- Two expressions in sectors of one point are equal, or are on the common ray of neighbouring
sectors, or are zero. -/
theorem sector_cases {p : ℕ} (hp : 2 ≤ p) {j j' : ℕ} (hj : j < 2 * p) (hj' : j' < 2 * p)
    {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : 0 ≤ s') (ht' : 0 ≤ t')
    (h : fanRoot p ^ j * (s + t * fanRoot p) = fanRoot p ^ j' * (s' + t' * fanRoot p)) :
    (j = j' ∧ s = s' ∧ t = t') ∨ (j' = (j + 1) % (2 * p) ∧ s = 0 ∧ t' = 0 ∧ t = s') ∨
      (j = (j' + 1) % (2 * p) ∧ s' = 0 ∧ t = 0 ∧ t' = s) ∨
      (s = 0 ∧ t = 0 ∧ s' = 0 ∧ t' = 0) := by
  have hp0 : p ≠ 0 := by omega
  have hw : ((s : ℂ) + t * fanRoot p) =
      fanRoot p ^ ((j' + 2 * p - j) % (2 * p)) * (s' + t' * fanRoot p) := by
    refine mul_left_cancel₀ (pow_ne_zero j (fanRoot_ne_zero p)) ?_
    rw [fanRoot_pow_mod hp0, ← mul_assoc, ← pow_add,
      show j + (j' + 2 * p - j) = j' + 2 * p by omega, pow_add, fanRoot_pow_two_mul hp0, mul_one]
    exact h
  obtain ⟨d, hd, hdlt, hcases⟩ : ∃ d, d = (j' + 2 * p - j) % (2 * p) ∧ d < 2 * p ∧
      ((d = 0 ∧ j = j') ∨ (d = 1 ∧ j' = (j + 1) % (2 * p)) ∨
        (d = 2 * p - 1 ∧ j = (j' + 1) % (2 * p)) ∨ (2 ≤ d ∧ d + 2 ≤ 2 * p)) := by
    refine ⟨_, rfl, Nat.mod_lt _ (by omega), ?_⟩
    rcases Nat.lt_or_ge j' j with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)]
      rcases Nat.lt_or_ge (j + 1) (2 * p) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show j' + 1 < 2 * p by omega)]
        omega
      · rw [show j + 1 = 2 * p by omega, Nat.mod_self,
          Nat.mod_eq_of_lt (show j' + 1 < 2 * p by omega)]
        omega
    · rw [show j' + 2 * p - j = j' - j + 2 * p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j' - j < 2 * p by omega)]
      rcases Nat.lt_or_ge (j' + 1) (2 * p) with h1 | h1
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show j + 1 < 2 * p by omega)]
        omega
      · rw [show j' + 1 = 2 * p by omega, Nat.mod_self]
        rcases Nat.lt_or_ge (j + 1) (2 * p) with h2 | h2
        · rw [Nat.mod_eq_of_lt h2]
          omega
        · omega
  rw [← hd] at hw
  rcases hcases with ⟨rfl, hjj⟩ | ⟨rfl, hjj⟩ | ⟨rfl, hjj⟩ | ⟨h2, h3⟩
  · rw [pow_zero, one_mul] at hw
    exact .inl ⟨hjj, weights_eq_of_sector_eq hp hw⟩
  · obtain ⟨a, b, c, -⟩ := sector_key hp le_rfl (by omega) hs ht hs' ht' hw
    exact .inr (.inl ⟨hjj, a, b, c⟩)
  · have hw' : (s' : ℂ) + t' * fanRoot p = fanRoot p ^ 1 * (s + t * fanRoot p) := by
      rw [hw, ← mul_assoc, ← pow_add, show 1 + (2 * p - 1) = 2 * p by omega,
        fanRoot_pow_two_mul hp0, one_mul]
    obtain ⟨a, b, c, -⟩ := sector_key hp le_rfl (by omega) hs' ht' hs ht hw'
    exact .inr (.inr (.inl ⟨hjj, a, b, c⟩))
  · obtain ⟨a, b, c, d1 | d1⟩ := sector_key hp (by omega) h3 hs ht hs' ht' hw
    · omega
    · exact .inr (.inr (.inr ⟨a, by rw [c, d1], d1, b⟩))

end FieldTheoryResults.Orbifold

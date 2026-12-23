/-
The local model that splits the zero of a fourth power of a linear field into four simple zeros.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# The local form

For independent complex numbers `A` and `B` the fourth power of `x A + y B` vanishes only at the
centre of the plane of `z = x + i y`.  Near the centre `A` is turned into `± i B` and a small
multiple of the fourth power of `B` is added, so that the zeros become four simple ones, one in
each quarter, on the diagonals, and on the two axes the form stays a positive multiple of the
fourth power of `B`, respectively of the turned `A`.

## Main results

* `FloerAnalysis.RegionIndex.localForm_eq_zero_iff`: the four zeros.
* `FloerAnalysis.RegionIndex.exists_localForm_of_re_eq_zero`,
  `FloerAnalysis.RegionIndex.exists_localForm_of_im_eq_zero`: the form on the axes.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open scoped ComplexConjugate

open Complex (I)

/-- One on the disc of radius `r / 2`, zero outside that of radius `3 r / 4`. -/
def cutOff (r : ℝ) (z : ℂ) : ℝ := max 0 (min 1 (3 - 4 * ‖z‖ / r))

/-- The number `A` turned to `e i B` by the share `t`. -/
def turned (e t : ℝ) (A B : ℂ) : ℂ := ((1 - t : ℝ) : ℂ) * A + ((t * e : ℝ) : ℂ) * (I * B)

/-- The fourth power of `x A + y B`, with its zero split into four on the disc of radius `r`. -/
def localForm (e r δ : ℝ) (z A B : ℂ) : ℂ :=
  ((z.re : ℂ) * turned e (cutOff r z) A B + (z.im : ℂ) * B) ^ 4 +
    ((δ ^ 4 / 4 * cutOff r (2 * z) : ℝ) : ℂ) * B ^ 4

variable {e r δ : ℝ} {z A B : ℂ}

/-- The cut-off is not negative and at most one. -/
theorem cutOff_mem (r : ℝ) (z : ℂ) : 0 ≤ cutOff r z ∧ cutOff r z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The cut-off is one on the half disc. -/
theorem cutOff_eq_one (hr : 0 < r) (hz : ‖z‖ ≤ r / 2) : cutOff r z = 1 := by
  have : 4 * ‖z‖ / r ≤ 2 := (div_le_iff₀ hr).2 (by linarith)
  rw [cutOff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off is zero off the disc of three quarters of the radius. -/
theorem cutOff_eq_zero (hr : 0 < r) (hz : 3 * r / 4 ≤ ‖z‖) : cutOff r z = 0 := by
  have : 3 ≤ 4 * ‖z‖ / r := (le_div_iff₀ hr).2 (by linarith)
  rw [cutOff, max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- The cut-off is continuous. -/
theorem continuous_cutOff (r : ℝ) : Continuous (cutOff r) := by
  unfold cutOff
  fun_prop

/-- Without a turn the number is unchanged. -/
theorem turned_zero (e : ℝ) (A B : ℂ) : turned e 0 A B = A := by simp [turned]

/-- The form is homogeneous of degree four in `A` and `B`. -/
theorem localForm_mul (c : ℂ) :
    localForm e r δ z (c * A) (c * B) = c ^ 4 * localForm e r δ z A B := by
  simp only [localForm, turned]
  ring

/-- Off the disc the form is the fourth power of the linear one. -/
theorem localForm_eq_pow (hr : 0 < r) (hz : 3 * r / 4 ≤ ‖z‖) :
    localForm e r δ z A B = ((z.re : ℂ) * A + (z.im : ℂ) * B) ^ 4 := by
  have h2 : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by simp
  rw [localForm, cutOff_eq_zero hr hz, cutOff_eq_zero hr (by rw [h2]; linarith [norm_nonneg z]),
    turned_zero]
  simp

/-- The turned number stays independent of `B`. -/
theorem pos_im_conj_mul_turned (he : e = 1 ∨ e = -1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : 0 < e * (conj B * A).im) : 0 < e * (conj B * turned e t A B).im := by
  have hB : 0 < Complex.normSq B := Complex.normSq_pos.2 fun h0 => by simp [h0] at h
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have : e * (conj B * turned e t A B).im =
      (1 - t) * (e * (conj B * A).im) + t * (e * e) * Complex.normSq B := by
    simp [turned, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  rw [this, he2, mul_one]
  rcases ht0.eq_or_lt with rfl | ht
  · simpa using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht1) h.le) (mul_pos ht hB)

/-- The points where the zeros are. -/
theorem norm_quarter (hδ : 0 < δ) (j : ZMod 4) :
    ‖(δ : ℂ) * ((1 + I) / 2 * I ^ j.val)‖ ≤ δ := by
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hδ, h2]
  have := norm_add_le (1 : ℂ) I
  rw [norm_one, Complex.norm_I] at this
  nlinarith

/-- A point of the four diagonal ones has the coordinates `± δ / 2`, and conversely. -/
theorem exists_quarter_iff :
    (∃ j : ZMod 4, z = (δ : ℂ) * ((1 + I) / 2 * I ^ j.val)) ↔
      (z.re = δ / 2 ∨ z.re = -(δ / 2)) ∧ (z.im = δ / 2 ∨ z.im = -(δ / 2)) := by
  have hj : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hval : ((0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1) ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := by decide
  obtain ⟨⟨v0, v1⟩, v2, v3⟩ := hval
  constructor
  · rintro ⟨j, rfl⟩
    set w := (δ : ℂ) * ((1 + I) / 2 * I ^ j.val) with hw
    rcases hj j with rfl | rfl | rfl | rfl <;>
      [ rw [v0] at hw; rw [v1] at hw; rw [v2] at hw; rw [v3] at hw ]
    · have h : w = ⟨δ / 2, δ / 2⟩ := by rw [hw]; apply Complex.ext <;> simp <;> ring
      rw [h]; exact ⟨Or.inl rfl, Or.inl rfl⟩
    · have h : w = ⟨-(δ / 2), δ / 2⟩ := by rw [hw]; apply Complex.ext <;> simp <;> ring
      rw [h]; exact ⟨Or.inr rfl, Or.inl rfl⟩
    · have h : w = ⟨-(δ / 2), -(δ / 2)⟩ := by
        rw [hw]; apply Complex.ext <;> simp [pow_succ] <;> ring
      rw [h]; exact ⟨Or.inr rfl, Or.inr rfl⟩
    · have h : w = ⟨δ / 2, -(δ / 2)⟩ := by
        rw [hw]; apply Complex.ext <;> simp [pow_succ] <;> ring
      rw [h]; exact ⟨Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨hx | hx, hy | hy⟩
    · refine ⟨0, Complex.ext ?_ ?_⟩ <;>
        simp [v0, hx, hy, Complex.mul_re, Complex.mul_im] <;> ring
    · refine ⟨3, Complex.ext ?_ ?_⟩ <;>
        simp [v3, hx, hy, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring
    · refine ⟨1, Complex.ext ?_ ?_⟩ <;>
        simp [v1, hx, hy, Complex.mul_re, Complex.mul_im] <;> ring
    · refine ⟨2, Complex.ext ?_ ?_⟩ <;>
        simp [v2, hx, hy, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

/-- On the half disc the form is a multiple of the fourth power of `B`. -/
theorem localForm_eq_mul (hr : 0 < r) (hz : ‖z‖ ≤ r / 2) :
    localForm e r δ z A B = B ^ 4 *
      (((z.im : ℂ) + I * ((e * z.re : ℝ) : ℂ)) ^ 4 + ((δ ^ 4 / 4 * cutOff r (2 * z) : ℝ) : ℂ)) := by
  simp only [localForm, turned, cutOff_eq_one hr hz]
  push_cast
  ring

/-- Off the half disc the second cut-off vanishes. -/
theorem cutOff_two_mul_eq_zero (hr : 0 < r) (hz : r / 2 ≤ ‖z‖) : cutOff r (2 * z) = 0 := by
  refine cutOff_eq_zero hr ?_
  rw [show ‖(2 : ℂ) * z‖ = 2 * ‖z‖ by simp]
  linarith

/-- **The zeros of the form.** -/
theorem localForm_eq_zero_iff (he : e = 1 ∨ e = -1) (hr : 0 < r) (h : 0 < e * (conj B * A).im)
    (hδ : 0 < δ) (hδr : δ ≤ r / 4) :
    localForm e r δ z A B = 0 ↔ ∃ j : ZMod 4, z = (δ : ℂ) * ((1 + I) / 2 * I ^ j.val) := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hB : B ≠ 0 := fun h0 => by simp [h0] at h
  have h2 : ∀ w : ℂ, ‖(2 : ℂ) * w‖ = 2 * ‖w‖ := fun w => by simp
  constructor
  · intro h0
    rcases le_or_gt ‖z‖ (r / 2) with hz | hz
    · rw [localForm_eq_mul hr hz, mul_eq_zero, or_iff_right (pow_ne_zero 4 hB)] at h0
      set β := cutOff r (2 * z) with hβ
      have hq : ‖(z.im : ℂ) + I * ((e * z.re : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        linear_combination (z.re * z.re) * he2
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      have hnorm : ‖z‖ ^ 4 = δ ^ 4 / 4 * β := by
        have := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity) (cutOff_mem r _).1)] at this
        rw [← this, show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, ← hq]
        ring
      have hzd : ‖z‖ ≤ δ := by
        refine le_of_pow_le_pow_left₀ four_ne_zero hδ.le ?_
        rw [hnorm]
        nlinarith [(cutOff_mem r (2 * z)).2, pow_pos hδ 4]
      have hβ1 : β = 1 := cutOff_eq_one hr (by rw [h2]; linarith)
      rw [hβ1] at hre him
      simp [pow_succ, Complex.mul_re, Complex.mul_im] at hre him
      set x := z.re
      set y := z.im
      have hre' : (y ^ 2 - x ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 + δ ^ 4 / 4 = 0 := by
        linear_combination hre + (6 * x ^ 2 * y ^ 2 + x ^ 4 * (-1 - e * e)) * he2
      have him' : e * (x * y * (y ^ 2 - x ^ 2)) = 0 := by
        linear_combination him / 4 + (e * x ^ 3 * y) * he2
      rcases mul_eq_zero.1 him' with he0 | hxy
      · simp [he0] at he2
      rcases mul_eq_zero.1 hxy with hxy | hxy
      · nlinarith [sq_nonneg (y ^ 2 - x ^ 2), pow_pos hδ 4, show x ^ 2 * y ^ 2 = 0 by
          rw [← mul_pow, hxy]; ring]
      · have hx4 : x ^ 4 = (δ / 2) ^ 4 := by
          have : y ^ 2 = x ^ 2 := by linarith
          rw [this] at hre'
          linear_combination -hre' / 4
        have hx : x ^ 2 = (δ / 2) ^ 2 :=
          (pow_left_inj₀ (sq_nonneg x) (sq_nonneg _) two_ne_zero).1 (by linear_combination hx4)
        exact exists_quarter_iff.2 ⟨sq_eq_sq_iff_eq_or_eq_neg.1 hx,
          sq_eq_sq_iff_eq_or_eq_neg.1 ((sub_eq_zero.1 hxy).trans hx)⟩
    · exfalso
      rw [localForm, cutOff_two_mul_eq_zero hr hz.le] at h0
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero, pow_eq_zero_iff four_ne_zero]
        at h0
      have ht := pos_im_conj_mul_turned he (cutOff_mem r z).1 (cutOff_mem r z).2 h
      set M := turned e (cutOff r z) A B
      have h1 : z.re * (conj B * M).im = 0 := by
        have h3 := congrArg Complex.im (congrArg (fun w => conj B * w) h0)
        simp only [mul_zero, Complex.zero_im] at h3
        rw [mul_add, mul_left_comm (conj B) (z.re : ℂ), mul_left_comm (conj B) (z.im : ℂ),
          Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
          ← Complex.normSq_eq_conj_mul_self,
          Complex.ofReal_im, mul_zero, add_zero] at h3
        exact h3
      have hx : z.re = 0 := (mul_eq_zero.1 h1).resolve_right fun h4 => by simp [h4] at ht
      rw [hx, Complex.ofReal_zero, zero_mul, zero_add, mul_eq_zero, Complex.ofReal_eq_zero] at h0
      have hy : z.im = 0 := h0.resolve_right hB
      have : z = 0 := Complex.ext hx hy
      rw [this, norm_zero] at hz
      linarith
  · rintro ⟨j, hj⟩
    have hn : ‖z‖ ≤ δ := hj ▸ norm_quarter hδ j
    obtain ⟨hx, hy⟩ := exists_quarter_iff.1 ⟨j, hj⟩
    rw [localForm_eq_mul hr (by linarith), cutOff_eq_one hr (by rw [h2]; linarith), mul_one]
    refine mul_eq_zero_of_right _ ?_
    refine Complex.ext ?_ ?_ <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;>
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases he with rfl | rfl <;>
      rw [hx, hy] <;> ring

/-- On the imaginary axis the form is a positive multiple of the fourth power of `B`. -/
theorem exists_localForm_of_re_eq_zero (hr : 0 < r) (hδ : 0 < δ) (hz : z.re = 0) :
    ∃ c : ℝ, 0 < c ∧ localForm e r δ z A B = c * B ^ 4 := by
  refine ⟨z.im ^ 4 + δ ^ 4 / 4 * cutOff r (2 * z), ?_, ?_⟩
  · have h4 : 0 ≤ z.im ^ 4 := by positivity
    rcases eq_or_ne z.im 0 with hy | hy
    · have : z = 0 := Complex.ext hz hy
      subst this
      rw [cutOff_eq_one hr (by simp; linarith)]
      positivity
    · nlinarith [show 0 < z.im ^ 4 by positivity, (cutOff_mem r (2 * z)).1, pow_pos hδ 4]
  · simp only [localForm, hz, Complex.ofReal_zero, zero_mul, zero_add]
    push_cast
    ring

/-- On the real axis the form is a positive multiple of the fourth power of the turned `A`. -/
theorem exists_localForm_of_im_eq_zero (he : e = 1 ∨ e = -1) (hr : 0 < r) (hδ : 0 < δ)
    (hz : z.im = 0) :
    ∃ c : ℝ, 0 < c ∧ localForm e r δ z A B = c * turned e (cutOff r z) A B ^ 4 := by
  refine ⟨z.re ^ 4 + δ ^ 4 / 4 * cutOff r (2 * z), ?_, ?_⟩
  · rcases eq_or_ne z.re 0 with hx | hx
    · have : z = 0 := Complex.ext hx hz
      subst this
      rw [cutOff_eq_one hr (by simp; linarith)]
      positivity
    · nlinarith [show 0 < z.re ^ 4 by positivity, (cutOff_mem r (2 * z)).1, pow_pos hδ 4]
  · rcases le_or_gt ‖z‖ (r / 2) with h | h
    · simp only [localForm, hz, cutOff_eq_one hr h, turned]
      have he4 : ((e : ℂ) * I) ^ 4 = 1 := by
        rw [mul_pow, Complex.I_pow_four, mul_one]
        rcases he with rfl | rfl <;> push_cast <;> norm_num
      push_cast
      linear_combination (-((δ : ℂ) ^ 4 / 4 * (cutOff r (2 * z) : ℂ) * B ^ 4)) * he4
    · simp only [localForm, hz, cutOff_two_mul_eq_zero hr h.le]
      push_cast
      ring

end RegionIndex

end FloerAnalysis

end

/-
Arcs of the circle under translations of varying length, and the turns of maps spliced by them.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscShift
import Canon.Lemmas.FloerAnalysis.TRI.IndexSplice

/-!
# Arcs under translations of varying length

A translation of varying length keeps the two halves of the circle between `-i` and `i`, and at
a height with a given length it moves the imaginary part monotonically.  So the images of arcs
are known from those of their ends, and the edges of a map spliced at a height have the turns of
the edges of the two pieces.

## Main results

* `FloerAnalysis.Polygon.CarriesArc`: an arc goes into an arc, ends to ends.
* `FloerAnalysis.Polygon.carriesArc_right`, `FloerAnalysis.Polygon.carriesArc_left`: criteria on
  the two halves of the circle.
* `FloerAnalysis.Polygon.exists_shiftPinch_turns`: the turns along a pinch at a height.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov
open Complex Metric Set Filter
open scoped Manifold Topology Real

/-- The translation of varying length carries the arc from `s₀` to `s₁` into the arc from `r₀`
to `r₁`, ends to ends. -/
def CarriesArc (p : ShiftProfile) (s₀ s₁ r₀ r₁ : ℝ) : Prop :=
  (∀ s ∈ Icc s₀ s₁, ∃ r ∈ Icc r₀ r₁,
      discShiftFun p 1 (Complex.exp (s * I)) = Complex.exp (r * I)) ∧
    discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (r₀ * I) ∧
    discShiftFun p 1 (Complex.exp (s₁ * I)) = Complex.exp (r₁ * I)

theorem exp_add_two_pi (s : ℝ) :
    Complex.exp (((s + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((s : ℂ) * I) := by
  rw [ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_ofNat, Complex.exp_two_pi_mul_I,
    mul_one]

variable {p : ShiftProfile} {s₀ s₁ s₂ r₀ r₁ r₂ : ℝ}

/-- Two consecutive arcs make one. -/
theorem CarriesArc.trans (h : CarriesArc p s₀ s₁ r₀ r₁) (h' : CarriesArc p s₁ s₂ r₁ r₂)
    (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) : CarriesArc p s₀ s₂ r₀ r₂ := by
  obtain ⟨a, ha, -⟩ := h.1 s₁ (right_mem_Icc.2 h01)
  obtain ⟨b, hb, -⟩ := h'.1 s₁ (left_mem_Icc.2 h12)
  refine ⟨fun s hs => ?_, h.2.1, h'.2.2⟩
  rcases le_total s s₁ with hle | hle
  · obtain ⟨r, hr, e⟩ := h.1 s ⟨hs.1, hle⟩
    exact ⟨r, ⟨hr.1, hr.2.trans (hb.1.trans hb.2)⟩, e⟩
  · obtain ⟨r, hr, e⟩ := h'.1 s ⟨hle, hs.2⟩
    exact ⟨r, ⟨(ha.1.trans ha.2).trans hr.1, hr.2⟩, e⟩

/-- The arc may be counted one turn later. -/
theorem CarriesArc.add_two_pi (h : CarriesArc p s₀ s₁ r₀ r₁) :
    CarriesArc p (s₀ + 2 * π) (s₁ + 2 * π) (r₀ + 2 * π) (r₁ + 2 * π) := by
  refine ⟨fun s hs => ?_, by rw [exp_add_two_pi, exp_add_two_pi]; exact h.2.1,
    by rw [exp_add_two_pi, exp_add_two_pi]; exact h.2.2⟩
  obtain ⟨r, hr, e⟩ := h.1 (s - 2 * π) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨r + 2 * π, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  rw [exp_add_two_pi, ← e, ← exp_add_two_pi (s - 2 * π), sub_add_cancel]

/-- A point of the right half of the circle has an angle in `[-π/2, π/2]`. -/
theorem exists_angle_right {z : ℂ} (hn : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    ∃ r ∈ Icc (-(π / 2)) (π / 2), z = Complex.exp (r * I) := by
  refine ⟨z.arg, abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre), ?_⟩
  have h := norm_mul_exp_arg_mul_I z
  rw [hn, ofReal_one, one_mul] at h
  exact h.symm

/-- A point of the left half of the circle has an angle in `[π/2, 3π/2]`. -/
theorem exists_angle_left {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re ≤ 0) :
    ∃ r ∈ Icc (π / 2) (3 * π / 2), z = Complex.exp (r * I) := by
  obtain ⟨r, hr, he⟩ := exists_angle_right (z := -z) (by rwa [norm_neg]) (by simpa using hre)
  refine ⟨r + π, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
  rw [ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, ← he]
  ring

theorem discHeight_exp (s : ℝ) : discHeight (Complex.exp (s * I)) = Real.sin s := by
  rw [discHeight_of_norm_eq_one (norm_exp_ofReal_mul_I s), exp_ofReal_mul_I_im]

theorem norm_discShiftFun_exp (p : ShiftProfile) (s : ℝ) :
    ‖discShiftFun p 1 (Complex.exp (s * I))‖ = 1 :=
  norm_discShiftFun_eq p (right_mem_Icc.2 zero_le_one) (norm_exp_ofReal_mul_I s)

/-- An arc of the right half goes into the arc between the images of its ends, if the imaginary
parts of the images lie between those of the ends. -/
theorem carriesArc_right (hs₀ : -(π / 2) ≤ s₀) (hs₁ : s₁ ≤ π / 2)
    (hr₀ : r₀ ∈ Icc (-(π / 2)) (π / 2)) (hr₁ : r₁ ∈ Icc (-(π / 2)) (π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (r₀ * I))
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = Complex.exp (r₁ * I))
    (him : ∀ s ∈ Icc s₀ s₁,
      (discShiftFun p 1 (Complex.exp (s * I))).im ∈ Icc (Real.sin r₀) (Real.sin r₁)) :
    CarriesArc p s₀ s₁ r₀ r₁ := by
  refine ⟨fun s hs => ?_, e₀, e₁⟩
  obtain ⟨k, hk, hre⟩ := re_discShiftFun p (Complex.exp (s * I))
  rw [exp_ofReal_mul_I_re] at hre
  obtain ⟨r, hr, e⟩ := exists_angle_right (norm_discShiftFun_exp p s) (hre ▸ mul_nonneg hk
    (Real.cos_nonneg_of_mem_Icc ⟨hs₀.trans hs.1, hs.2.trans hs₁⟩))
  have h := him s hs
  rw [e, exp_ofReal_mul_I_im] at h
  exact ⟨r, ⟨(Real.strictMonoOn_sin.le_iff_le hr₀ hr).1 h.1,
    (Real.strictMonoOn_sin.le_iff_le hr hr₁).1 h.2⟩, e⟩

/-- An arc of the left half goes into the arc between the images of its ends, if the imaginary
parts of the images lie between those of the ends. -/
theorem carriesArc_left (hs₀ : π / 2 ≤ s₀) (hs₁ : s₁ ≤ 3 * π / 2)
    (hr₀ : r₀ ∈ Icc (π / 2) (3 * π / 2)) (hr₁ : r₁ ∈ Icc (π / 2) (3 * π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (r₀ * I))
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = Complex.exp (r₁ * I))
    (him : ∀ s ∈ Icc s₀ s₁,
      (discShiftFun p 1 (Complex.exp (s * I))).im ∈ Icc (Real.sin r₁) (Real.sin r₀)) :
    CarriesArc p s₀ s₁ r₀ r₁ := by
  refine ⟨fun s hs => ?_, e₀, e₁⟩
  obtain ⟨k, hk, hre⟩ := re_discShiftFun p (Complex.exp (s * I))
  rw [exp_ofReal_mul_I_re] at hre
  obtain ⟨r, hr, e⟩ := exists_angle_left (norm_discShiftFun_exp p s)
    (hre ▸ mul_nonpos_of_nonneg_of_nonpos hk (Real.cos_nonpos_of_pi_div_two_le_of_le
      (hs₀.trans hs.1) (by linarith [hs.2])))
  have hm : ∀ {a : ℝ}, a ∈ Icc (π / 2) (3 * π / 2) → π - a ∈ Icc (-(π / 2)) (π / 2) := fun ha =>
    ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h := him s hs
  rw [e, exp_ofReal_mul_I_im, ← Real.sin_pi_sub r, ← Real.sin_pi_sub r₀, ← Real.sin_pi_sub r₁,
    mem_Icc, Real.strictMonoOn_sin.le_iff_le (hm hr₁) (hm hr),
    Real.strictMonoOn_sin.le_iff_le (hm hr) (hm hr₀)] at h
  exact ⟨r, ⟨by linarith [h.2], by linarith [h.1]⟩, e⟩

/-- The imaginary part of the image of a point of the circle is monotone in its height and
antitone in the length. -/
theorem im_discShiftFun_le (p : ShiftProfile) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hzw : z.im ≤ w.im) (hc : |p.toFun w.im| < 1) (hp : p.toFun w.im ≤ p.toFun z.im) :
    (discShiftFun p 1 z).im ≤ (discShiftFun p 1 w).im := by
  obtain ⟨hpz, ez⟩ := im_discShiftFun p hz
  obtain ⟨hpw, ew⟩ := im_discShiftFun p hw
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  obtain ⟨-, hm⟩ := p.mem z.im
  have hy : z.im ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, ← hz]
    exact abs_im_le_norm z
  set c := p.toFun z.im with hcdef
  set d := p.toFun w.im with hddef
  set y := z.im with hydef
  have hy' : |y| ≤ 1 := sq_le_one_iff_abs_le_one y |>.1 hy
  have hmid : 0 < 1 + d ^ 2 - 2 * d * y := by
    nlinarith [abs_le.1 hy', mul_pos (by linarith : 0 < 1 - d) (by linarith : 0 < 1 + d)]
  rw [ez, ew]
  calc ((1 + c ^ 2) * y - 2 * c) / (1 + c ^ 2 - 2 * c * y)
      ≤ ((1 + d ^ 2) * y - 2 * d) / (1 + d ^ 2 - 2 * d * y) := by
        rw [div_le_div_iff₀ hpz hmid]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (by nlinarith : 0 ≤ 1 - c * d))
          (sub_nonneg.2 hy)]
    _ ≤ ((1 + d ^ 2) * w.im - 2 * d) / (1 + d ^ 2 - 2 * d * w.im) := by
        rw [div_le_div_iff₀ hmid hpw]
        nlinarith [mul_nonneg (sq_nonneg (1 - d ^ 2)) (sub_nonneg.2 hzw)]

/-- The imaginary part of the image lies above that of a lower point with a length not less. -/
theorem im_discShiftFun_ge (p : ShiftProfile) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hzw : w.im ≤ z.im) (hc : |p.toFun w.im| < 1) (hp : p.toFun z.im ≤ p.toFun w.im) :
    (discShiftFun p 1 w).im ≤ (discShiftFun p 1 z).im := by
  obtain ⟨hpz, ez⟩ := im_discShiftFun p hz
  obtain ⟨hpw, ew⟩ := im_discShiftFun p hw
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  obtain ⟨hm, -⟩ := p.mem z.im
  set c := p.toFun z.im with hcdef
  set d := p.toFun w.im with hddef
  set y := z.im with hydef
  have hy' : |y| ≤ 1 := by
    rw [hydef, ← hz]
    exact abs_im_le_norm z
  have hy : y ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one y |>.2 hy'
  have hmid : 0 < 1 + d ^ 2 - 2 * d * y := by
    nlinarith [abs_le.1 hy', mul_pos (by linarith : 0 < 1 - d) (by linarith : 0 < 1 + d)]
  rw [ez, ew]
  calc ((1 + d ^ 2) * w.im - 2 * d) / (1 + d ^ 2 - 2 * d * w.im)
      ≤ ((1 + d ^ 2) * y - 2 * d) / (1 + d ^ 2 - 2 * d * y) := by
        rw [div_le_div_iff₀ hpw hmid]
        nlinarith [mul_nonneg (sq_nonneg (1 - d ^ 2)) (sub_nonneg.2 hzw)]
    _ ≤ ((1 + c ^ 2) * y - 2 * c) / (1 + c ^ 2 - 2 * c * y) := by
        rw [div_le_div_iff₀ hmid hpz]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (by nlinarith : 0 ≤ 1 - c * d))
          (sub_nonneg.2 hy)]

theorem im_discShiftFun_mem (p : ShiftProfile) (s : ℝ) :
    (discShiftFun p 1 (Complex.exp (s * I))).im ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_im_le_norm (discShiftFun p 1 (Complex.exp (s * I)))
  rw [norm_discShiftFun_exp] at h
  exact abs_le.1 h

/-- An arc of the right half goes onto the whole half. -/
theorem carriesArc_right_whole (hs₀ : -(π / 2) ≤ s₀) (hs₁ : s₁ ≤ π / 2)
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = -I)
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = I) :
    CarriesArc p s₀ s₁ (-(π / 2)) (π / 2) := by
  have hπ := Real.pi_pos
  refine carriesArc_right hs₀ hs₁ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (e₀.trans ?_)
    (e₁.trans ?_) fun s _ => ?_
  · apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  · apply Complex.ext <;> simp
  · rw [Real.sin_neg, Real.sin_pi_div_two]
    exact im_discShiftFun_mem p s

/-- An arc of the left half goes onto the whole half. -/
theorem carriesArc_left_whole (hs₀ : π / 2 ≤ s₀) (hs₁ : s₁ ≤ 3 * π / 2)
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = I)
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = -I) :
    CarriesArc p s₀ s₁ (π / 2) (3 * π / 2) := by
  have hπ := Real.pi_pos
  have hsin : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine carriesArc_left hs₀ hs₁ ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (e₀.trans ?_)
    (e₁.trans ?_) fun s _ => ?_
  · apply Complex.ext <;> simp
  · apply Complex.ext
    · rw [exp_ofReal_mul_I_re, hcos, neg_re, I_re, neg_zero]
    · rw [exp_ofReal_mul_I_im, hsin, neg_im, I_im]
  · rw [hsin, Real.sin_pi_div_two]
    exact im_discShiftFun_mem p s

/-- A point where the length is zero is fixed. -/
theorem discShiftFun_exp_self (h : p.toFun (Real.sin s₀) = 0) :
    discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (s₀ * I) :=
  discShiftFun_eq_self p (by rwa [discHeight_exp])

/-- On the right half, an arc from an image `-i` up to a mark. -/
theorem carriesArc_right_below (hs₀ : -(π / 2) ≤ s₀) (hs₁ : s₁ ≤ π / 2)
    (hr₁ : r₁ ∈ Icc (-(π / 2)) (π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = -I)
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = Complex.exp (r₁ * I))
    (hc : |p.toFun (Real.sin s₁)| < 1)
    (hp : ∀ t ∈ Icc (Real.sin s₀) (Real.sin s₁), p.toFun (Real.sin s₁) ≤ p.toFun t) :
    CarriesArc p s₀ s₁ (-(π / 2)) r₁ := by
  have hπ := Real.pi_pos
  refine carriesArc_right hs₀ hs₁ ⟨le_rfl, by linarith⟩ hr₁ (e₀.trans ?_) e₁ fun s hs => ?_
  · apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  · have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (hs₀.trans hs.1) hs₁ hs.2
    refine ⟨by rw [Real.sin_neg, Real.sin_pi_div_two]; exact (im_discShiftFun_mem p s).1, ?_⟩
    rw [← exp_ofReal_mul_I_im r₁, ← e₁]
    refine im_discShiftFun_le p (norm_exp_ofReal_mul_I s) (norm_exp_ofReal_mul_I s₁) ?_ ?_ ?_ <;>
      simp only [exp_ofReal_mul_I_im]
    exacts [hle, hc, hp _ ⟨Real.sin_le_sin_of_le_of_le_pi_div_two hs₀ (hs.2.trans hs₁) hs.1, hle⟩]

/-- On the right half, an arc from a mark up to an image `i`. -/
theorem carriesArc_right_above (hs₀ : -(π / 2) ≤ s₀) (hs₁ : s₁ ≤ π / 2)
    (hr₀ : r₀ ∈ Icc (-(π / 2)) (π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (r₀ * I))
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = I)
    (hc : |p.toFun (Real.sin s₀)| < 1)
    (hp : ∀ t ∈ Icc (Real.sin s₀) (Real.sin s₁), p.toFun t ≤ p.toFun (Real.sin s₀)) :
    CarriesArc p s₀ s₁ r₀ (π / 2) := by
  have hπ := Real.pi_pos
  refine carriesArc_right hs₀ hs₁ hr₀ ⟨by linarith, le_rfl⟩ e₀ (e₁.trans ?_) fun s hs => ?_
  · apply Complex.ext <;> simp
  · have hle := Real.sin_le_sin_of_le_of_le_pi_div_two hs₀ (hs.2.trans hs₁) hs.1
    refine ⟨?_, by rw [Real.sin_pi_div_two]; exact (im_discShiftFun_mem p s).2⟩
    rw [← exp_ofReal_mul_I_im r₀, ← e₀]
    refine im_discShiftFun_ge p (norm_exp_ofReal_mul_I s) (norm_exp_ofReal_mul_I s₀) ?_ ?_ ?_ <;>
      simp only [exp_ofReal_mul_I_im]
    exacts [hle, hc, hp _ ⟨hle, Real.sin_le_sin_of_le_of_le_pi_div_two (hs₀.trans hs.1) hs₁ hs.2⟩]

/-- On the left half, an arc from an image `i` down to a mark. -/
theorem carriesArc_left_above (hs₀ : π / 2 ≤ s₀) (hs₁ : s₁ ≤ 3 * π / 2)
    (hr₁ : r₁ ∈ Icc (π / 2) (3 * π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = I)
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = Complex.exp (r₁ * I))
    (hc : |p.toFun (Real.sin s₁)| < 1)
    (hp : ∀ t ∈ Icc (Real.sin s₁) (Real.sin s₀), p.toFun t ≤ p.toFun (Real.sin s₁)) :
    CarriesArc p s₀ s₁ (π / 2) r₁ := by
  have hπ := Real.pi_pos
  refine carriesArc_left hs₀ hs₁ ⟨le_rfl, by linarith⟩ hr₁ (e₀.trans ?_) e₁ fun s hs => ?_
  · apply Complex.ext <;> simp
  · have hle : Real.sin s₁ ≤ Real.sin s := by
      rw [← Real.sin_pi_sub s₁, ← Real.sin_pi_sub s]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hs.1])
        (by linarith [hs.2])
    have hle' : Real.sin s ≤ Real.sin s₀ := by
      rw [← Real.sin_pi_sub s₀, ← Real.sin_pi_sub s]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) (by linarith)
        (by linarith [hs.1])
    refine ⟨?_, by rw [Real.sin_pi_div_two]; exact (im_discShiftFun_mem p s).2⟩
    rw [← exp_ofReal_mul_I_im r₁, ← e₁]
    refine im_discShiftFun_ge p (norm_exp_ofReal_mul_I s) (norm_exp_ofReal_mul_I s₁) ?_ ?_ ?_ <;>
      simp only [exp_ofReal_mul_I_im]
    exacts [hle, hc, hp _ ⟨hle, hle'⟩]

/-- On the left half, an arc from a mark down to an image `-i`. -/
theorem carriesArc_left_below (hs₀ : π / 2 ≤ s₀) (hs₁ : s₁ ≤ 3 * π / 2)
    (hr₀ : r₀ ∈ Icc (π / 2) (3 * π / 2))
    (e₀ : discShiftFun p 1 (Complex.exp (s₀ * I)) = Complex.exp (r₀ * I))
    (e₁ : discShiftFun p 1 (Complex.exp (s₁ * I)) = -I)
    (hc : |p.toFun (Real.sin s₀)| < 1)
    (hp : ∀ t ∈ Icc (Real.sin s₁) (Real.sin s₀), p.toFun (Real.sin s₀) ≤ p.toFun t) :
    CarriesArc p s₀ s₁ r₀ (3 * π / 2) := by
  have hπ := Real.pi_pos
  have hsin : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  refine carriesArc_left hs₀ hs₁ hr₀ ⟨by linarith, le_rfl⟩ e₀ (e₁.trans ?_) fun s hs => ?_
  · apply Complex.ext
    · rw [exp_ofReal_mul_I_re, hcos, neg_re, I_re, neg_zero]
    · rw [exp_ofReal_mul_I_im, hsin, neg_im, I_im]
  · have hle : Real.sin s ≤ Real.sin s₀ := by
      rw [← Real.sin_pi_sub s₀, ← Real.sin_pi_sub s]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hs.2]) (by linarith)
        (by linarith [hs.1])
    have hle' : Real.sin s₁ ≤ Real.sin s := by
      rw [← Real.sin_pi_sub s₁, ← Real.sin_pi_sub s]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hs.1])
        (by linarith [hs.2])
    refine ⟨by rw [hsin]; exact (im_discShiftFun_mem p s).1, ?_⟩
    rw [← exp_ofReal_mul_I_im r₀, ← e₀]
    refine im_discShiftFun_le p (norm_exp_ofReal_mul_I s) (norm_exp_ofReal_mul_I s₀) ?_ ?_ ?_ <;>
      simp only [exp_ofReal_mul_I_im]
    exacts [hle, hc, hp _ ⟨hle', hle⟩]

/-! ### The pinch at a height -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}

/-- Along a pinch at a height, in the coordinate turned by `ρ`: an arc below the height that is
carried, up to the turn `ρ₁`, into an edge of the first polygon has the turn of that edge; the
same above the height for the second one. -/
theorem exists_shiftPinch_turns {α ρ ρ₁ ρ₂ : ℝ} {f g : ShiftProfile}
    {hf : ∀ t ∈ Icc α 1, f.toFun t = -1} {hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1}
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
    (h : u₁ (shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f g hf hg).node₁ =
      u₂ (shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f g hf hg).node₂)
    {n₁ n₂ : ℕ} {a₁ a₂ : ℕ → ℝ}
    (hlen₁ : ∀ i < n₁, a₁ i ≤ a₁ (i + 1) ∧ a₁ (i + 1) < a₁ i + 2 * π)
    (hlen₂ : ∀ i < n₂, a₂ i ≤ a₂ (i + 1) ∧ a₂ (i + 1) < a₂ i + 2 * π)
    {c₁ c₂ : ℕ → Fin d → Circle → S} {θ₁ θ₂ : ℕ → ℝ} {μ₁ μ₂ : ℤ}
    (hu₁ : HasPolygonIndex q n₁ a₁ c₁ θ₁ u₁ μ₁) (hu₂ : HasPolygonIndex q n₂ a₂ c₂ θ₂ u₂ μ₂) :
    ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (δ₁ δ₂ : ℕ → ℝ),
      IsTrivialization
        ((shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f g hf hg).splice u₁ u₂ h)
          Ψ ∧
      2 * π * μ₁ = ∑ i ∈ Finset.range n₁, δ₁ i + ∑ i ∈ Finset.range n₁, θ₁ i ∧
      2 * π * μ₂ = ∑ i ∈ Finset.range n₂, δ₂ i + ∑ i ∈ Finset.range n₂, θ₂ i ∧
      (∀ i < n₁, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ →
        (∀ s ∈ Icc (s₀ + ρ) (s₁ + ρ), Real.sin s ≤ α) →
        CarriesArc f (s₀ + ρ) (s₁ + ρ) (a₁ i - ρ₁) (a₁ (i + 1) - ρ₁) →
        HasEdgeTurn q (c₁ i)
          (fun s => diskExtension ((shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f
            g hf hg).splice u₁ u₂ h) (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₁ i)) ∧
      ∀ i < n₂, ∀ s₀ s₁ : ℝ, s₀ ≤ s₁ →
        (∀ s ∈ Icc (s₀ + ρ) (s₁ + ρ), α ≤ Real.sin s) →
        CarriesArc g (s₀ + ρ) (s₁ + ρ) (a₂ i - ρ₂) (a₂ (i + 1) - ρ₂) →
        HasEdgeTurn q (c₂ i)
          (fun s => diskExtension ((shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f
            g hf hg).splice u₁ u₂ h) (Complex.exp (s * I)))
          (fun s => Ψ (Complex.exp (s * I))) s₀ s₁ (δ₂ i) := by
  set P := shiftPinch (Circle.exp ρ) (Circle.exp ρ₁) (Circle.exp ρ₂) α f g hf hg with hP
  obtain ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, hA, hB⟩ := exists_pinch_turns P h hlen₁ hlen₂ hu₁ hu₂
  have hturn : ∀ (z : closedBall (0 : ℂ) 1) (s : ℝ), (z : ℂ) = Complex.exp (s * I) →
      ((Circle.exp ρ : Circle) : ℂ) * z = Complex.exp (((s + ρ : ℝ) : ℂ) * I) := fun z s hz => by
    rw [Circle.coe_exp, hz, ofReal_add, add_mul, Complex.exp_add, mul_comm]
  have hval : ∀ (p : ShiftProfile) (σ : ℝ) (z : closedBall (0 : ℂ) 1) (s r : ℝ),
      (z : ℂ) = Complex.exp (s * I) →
      discShiftFun p 1 (Complex.exp (((s + ρ : ℝ) : ℂ) * I)) =
        Complex.exp (((r - σ : ℝ) : ℂ) * I) →
      (discShift p (Circle.exp ρ) (Circle.exp σ) z : ℂ) = Complex.exp (r * I) :=
    fun p σ z s r hz he => by
      rw [coe_discShift, hturn z s hz, he, Circle.coe_exp, ← Complex.exp_add, ← add_mul,
        ← ofReal_add, add_sub_cancel]
  refine ⟨Ψ, δ₁, δ₂, hΨ, hμ₁, hμ₂, fun i hi s₀ s₁ h01 hs hc => hA i hi s₀ s₁ h01
    (fun s hs' z hz => ⟨?_, ?_⟩) (fun z hz => hval f ρ₁ z s₀ _ hz hc.2.1)
    (fun z hz => hval f ρ₁ z s₁ _ hz hc.2.2), fun i hi s₀ s₁ h01 hs hc => hB i hi s₀ s₁ h01
    (fun s hs' z hz => ⟨?_, ?_⟩) (fun z hz => hval g ρ₂ z s₀ _ hz hc.2.1)
    (fun z hz => hval g ρ₂ z s₁ _ hz hc.2.2)⟩
  · show discHeight (((Circle.exp ρ : Circle) : ℂ) * z) ≤ α
    rw [hturn z s hz, discHeight_exp]
    exact hs _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · obtain ⟨r, hr, e⟩ := hc.1 (s + ρ) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    exact ⟨r + ρ₁, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hval f ρ₁ z s _ hz (by rwa [add_sub_cancel_right])⟩
  · show α ≤ discHeight (((Circle.exp ρ : Circle) : ℂ) * z)
    rw [hturn z s hz, discHeight_exp]
    exact hs _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · obtain ⟨r, hr, e⟩ := hc.1 (s + ρ) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    exact ⟨r + ρ₂, ⟨by linarith [hr.1], by linarith [hr.2]⟩,
      hval g ρ₂ z s _ hz (by rwa [add_sub_cancel_right])⟩

end FloerAnalysis.Polygon

/-
The band sum and its finger in the coordinates about the discs.
-/
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.BandPath

/-!
# The band sum and the finger about the discs

Where the band sum is near the side `x = 1` it has, in the coordinates about the discs, a point
`(Z, u)` with `‖Z‖ = 2` and `Z.im ≤ 0` whose shadow `(Z.re, u)` is regular and without double
point; the finger has the conjugate point there.  Elsewhere both agree and lie off the tube.

## Main definitions

* `Kirby.SlideHandlebody.detour`: a detour into the band of a side of a band.
* `Kirby.SlideHandlebody.SlideWindow.fingerCurve`: the finger.
* `Kirby.SlideHandlebody.SlideWindow.coord`: the coordinates of the band sum.

## Main results

* `Kirby.SlideHandlebody.SlideWindow.sum_of_near`, `finger_of_near`: both near the side.
* `Kirby.SlideHandlebody.SlideWindow.sum_of_far`: both off the side.
-/

noncomputable section

open Set Function Filter Canon Canon.Skein.Slide Real
open scoped ContDiff Topology ComplexConjugate

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The first curve, on the way `(x, y)` into the band, as one period. -/
def detourRaw (D : SlideData S) (x y : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  D.a (1 + (y t + 2) / 16) + (D.φ (bandPoint (x t) (y t)) - D.φ (bandPoint (-1) (y t)))

/-- The first curve with a detour into the band. -/
def detour (D : SlideData S) (x y : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  periodicContinuation one_pos (detourRaw D x y)

/-- Where the way is at the height of the band the detour is in the band. -/
theorem detourRaw_of_abs_le {D : SlideData S} {x y : ℝ → ℝ} {t : ℝ} (h : |y t| ≤ 2) :
    detourRaw D x y t = D.φ (bandPoint (x t) (y t)) := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [detourRaw, add_comm (1 : ℝ), D.periodic_a,
    (D.side_a ((y t + 2) / 16) ⟨by linarith, by linarith⟩).1, bandPoint, bandPoint,
    show 16 * ((y t + 2) / 16) - 2 = y t by ring, add_sub_cancel]

/-- Where the way is on the side the detour follows the first curve. -/
theorem detourRaw_of_eq {D : SlideData S} {x y : ℝ → ℝ} {t : ℝ} (h : x t = -1) :
    detourRaw D x y t = D.a (1 + (y t + 2) / 16) := by
  rw [detourRaw, h, sub_self, add_zero]

namespace SlideWindow

variable {D : SlideData S} (C : SlideWindow D)

/-- The finger. -/
def fingerCurve : ℝ → EuclideanSpace ℝ (Fin 3) := detour D (windowX C.eps) C.fingerY

/-- The parameter of the band sum on the tube. -/
def tau (t : ℝ) : ℝ := C.rho.symm.toFun (windowTime t)

/-- The coordinates of the band sum about the discs. -/
def coord (t : ℝ) : ℂ × ℝ :=
  ((2 : ℝ) • Complex.exp ((2 * π * C.tau t : ℝ) * Complex.I), bandHeight C.η (windowX C.eps t))

/-- The shadow of the band sum. -/
def shadow (t : ℝ) : ℝ × ℝ := (2 * cos (2 * π * C.tau t), bandHeight C.η (windowX C.eps t))

/-- The height above the shadow. -/
def rise (t : ℝ) : ℝ := 2 * sin (2 * π * C.tau t)

/-- The coordinates are shadow and height. -/
theorem coord_eq (t : ℝ) : C.coord t = (⟨(C.shadow t).1, C.rise t⟩, (C.shadow t).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl <;>
    simp [coord, shadow, rise, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      -Complex.ofReal_mul]

/-- The parameter runs from `1/2` to `1`. -/
theorem tau_mem (t : ℝ) : C.tau t ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h2, h1⟩ := C.rho_symm_ends
  exact ⟨h2 ▸ C.rho.symm.strictMono.monotone (windowTime_mem t).1,
    h1 ▸ C.rho.symm.strictMono.monotone (windowTime_mem t).2⟩

/-- Strictly inside the window the parameter is strictly between `1/2` and `1`. -/
theorem tau_mem_Ioo {t : ℝ} (h : 480 * t ∈ Ioo (233 : ℝ) 471) :
    C.tau t ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h
  have hm : StrictMonoOn windowTime (Icc (233 / 480 : ℝ) (471 / 480)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_windowTime.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact (deriv_windowTime x).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hl := hm (left_mem_Icc.2 (by norm_num)) ⟨by linarith, by linarith⟩
    (show (233 / 480 : ℝ) < t by linarith)
  have hr := hm ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by norm_num))
    (show t < (471 / 480 : ℝ) by linarith)
  rw [windowTime_of_le (t := 233 / 480) (by norm_num)] at hl
  rw [windowTime_of_ge (t := 471 / 480) (by norm_num)] at hr
  obtain ⟨h2', h1'⟩ := C.rho_symm_ends
  exact ⟨h2' ▸ C.rho.symm.strictMono hl, h1' ▸ C.rho.symm.strictMono hr⟩

/-- The height is never positive; up to `233` and from `471` on it is zero. -/
theorem rise_props (t : ℝ) :
    C.rise t ≤ 0 ∧ |C.rise t| ≤ 2 ∧ (480 * t ≤ 233 ∨ 471 ≤ 480 * t → C.rise t = 0) := by
  obtain ⟨h0, h1⟩ := C.tau_mem t
  refine ⟨?_, ?_, ?_⟩
  · have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * C.tau t - π) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
    rw [sin_sub_pi] at this
    rw [rise]
    linarith
  · rw [rise, abs_mul, abs_two]
    linarith [abs_sin_le_one (2 * π * C.tau t)]
  · obtain ⟨h2', h1'⟩ := C.rho_symm_ends
    rintro (h | h)
    · rw [rise, tau, windowTime_of_le h, h2', show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi,
        mul_zero]
    · rw [rise, tau, windowTime_of_ge h, h1', mul_one, sin_two_pi, mul_zero]

/-- Only in `(231, 473)` is the band sum near the side. -/
theorem mem_of_near {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    480 * t ∈ Ioo (231 : ℝ) 473 := by
  have hl := C.share_left
  have hr := C.share_right
  have hε := C.eps_pos.le
  have hη := C.η_le
  have h0 := (shiftShare_mem C.eps (15 / 8 * t - 29 / 16)).1
  have h1 := (shiftShare_mem C.eps (15 / 8 * t - 7 / 8)).2
  rw [windowX] at h
  constructor <;> by_contra hc
  · have := monotone_shiftShare hε (show 15 / 8 * t - 7 / 8 ≤ 7 / 256 by linarith)
    linarith
  · have := monotone_shiftShare hε (show (9 / 256 : ℝ) ≤ 15 / 8 * t - 29 / 16 by linarith)
    linarith

/-- On `[233, 471]` the band sum is near the side. -/
theorem near_of_mem {t : ℝ} (h : 480 * t ∈ Icc (233 : ℝ) 471) :
    1 - C.η / 8 < windowX C.eps t := by
  have hl := C.share_left
  have hr := C.share_right
  have hε := C.eps_pos.le
  have h1 := monotone_shiftShare hε (show (9 / 256 : ℝ) ≤ 15 / 8 * t - 7 / 8 by linarith [h.1])
  have h2 := monotone_shiftShare hε (show 15 / 8 * t - 29 / 16 ≤ (7 / 256 : ℝ) by linarith [h.2])
  rw [windowX]
  linarith

/-- Near the side the coordinate `x` differs from `1` by less than `η`. -/
theorem abs_windowX_sub_one {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    |windowX C.eps t - 1| < C.η := by
  obtain ⟨-, h1⟩ := abs_le.1 (abs_windowX_le C.eps_pos.le t)
  exact abs_lt.2 ⟨by linarith, by linarith [C.η_pos]⟩

/-- Near the side the reflected time gives the conjugate parameter and the height of the
finger. -/
theorem reflect_facts {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    (2 : ℝ) • Complex.exp ((2 * π * C.rho.symm.toFun (C.reflect (windowTime t)) : ℝ) * Complex.I) =
        conj (C.coord t).1 ∧
      C.fingerY t = 2 - 16 * (C.reflect (windowTime t) - ((0 : ℤ) : ℝ)) ∧
      C.reflect (windowTime t) ∈ Icc (23 / 256 : ℝ) (41 / 256) := by
  obtain ⟨h0, h1⟩ := C.mem_of_near h
  obtain ⟨hr, hr', e2, e1⟩ := C.reflect_props
  set T' := C.reflect (windowTime t) with hT'
  have hanti : StrictAnti C.reflect := strictAnti_of_deriv_neg hr'
  refine ⟨?_, ?_, e1 ▸ hanti.antitone (windowTime_mem t).2,
    e2 ▸ hanti.antitone (windowTime_mem t).1⟩
  · have hs : C.rho.symm.toFun T' = 1 - C.tau t := C.rho.strictMono.injective (by
      rw [show C.rho.toFun (C.rho.symm.toFun T') = T' from C.rho.toFun_symm T']
      rfl)
    rw [coord, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, hs]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal,
      show ((2 * π * (1 - C.tau t) : ℝ) : ℂ) * Complex.I =
        ((1 : ℤ) : ℂ) * (2 * π * Complex.I) + ((2 * π * C.tau t : ℝ) : ℂ) * -Complex.I by
        push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · rw [fingerY, windowHeight, ← hT', ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
    push_cast
    ring

/-- Near the side the finger has the conjugate point. -/
theorem reflect_coord {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    C.cyl (conj (C.coord t).1, (C.coord t).2) =
      D.φ (bandPoint (windowX C.eps t) (C.fingerY t)) := by
  obtain ⟨he, hy, hTm⟩ := C.reflect_facts h
  set T' := C.reflect (windowTime t)
  show C.cyl (conj (C.coord t).1, bandHeight C.η (windowX C.eps t)) = _
  rw [← he, C.cyl_band T' (C.abs_windowX_sub_one h),
    C.G_side 0 (by push_cast; exact ⟨by linarith [hTm.1], by linarith [hTm.2]⟩), hy]

/-- The finger on one period. -/
theorem fingerCurve_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    C.fingerCurve t = detourRaw D (windowX C.eps) C.fingerY t :=
  periodicContinuation_eq one_pos _ ht

/-- **The band sum near the side.** -/
theorem sum_of_near {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 1 - C.η < windowX C.eps t) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t = C.cyl (C.coord t) ∧
      C.innerFraming t (D.sumFraming (windowCap C.eps) (windowCap C.eps) t) := by
  obtain ⟨e, e'⟩ := C.sum_inner ht (Ioo_subset_Icc_self (C.mem_of_near h))
  refine ⟨?_, e'⟩
  rw [e, ← C.cyl_band _ (C.abs_windowX_sub_one h)]
  rfl

/-- **The finger near the side.** -/
theorem finger_of_near {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : 1 - C.η < windowX C.eps t) :
    C.fingerCurve t = C.cyl (conj (C.coord t).1, (C.coord t).2) := by
  obtain ⟨h0, h1⟩ := C.mem_of_near h
  rw [C.fingerCurve_eq ht, detourRaw_of_abs_le, C.reflect_coord h]
  linarith [C.abs_fingerY_le (t := t) (by linarith) ht.2.le]

/-- **Off the side** the band sum and the finger agree, off the tube. -/
theorem sum_of_far {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (h : windowX C.eps t ≤ 1 - C.η) :
    D.sumCurve (windowCap C.eps) (windowCap C.eps) t = C.fingerCurve t ∧
      ∀ p, C.tube p ≠ C.fingerCurve t := by
  obtain ⟨hx0, -⟩ := abs_le.1 (abs_windowX_le C.eps_pos.le t)
  have hout : 480 * t ≤ 233 ∨ 471 ≤ 480 * t := by
    by_contra hc
    push Not at hc
    linarith [C.near_of_mem ⟨hc.1.le, hc.2.le⟩, C.η_pos]
  rw [C.fingerCurve_eq ht]
  rcases le_or_gt (480 * t) 224 with h4 | h4
  · have hε := C.eps_le
    rw [detourRaw_of_eq (windowX_of_outside C.eps_pos.le (.inl (by linarith)))]
    exact ⟨(C.sum_left ht h4).1, fun p hp => C.tube_notMem p (.inr ⟨_, hp.symm⟩)⟩
  · have hy := C.abs_fingerY_le (t := t) h4.le ht.2.le
    rw [detourRaw_of_abs_le (by linarith)]
    refine ⟨(C.sum_outer ht h4 hout).1, C.tube_ne_band hx0 h hy ?_⟩
    rcases le_or_gt (windowX C.eps t) 0 with hx | hx
    · exact .inr hx
    left
    have hl := C.share_left
    have hr := C.share_right
    have hε := C.eps_pos.le
    have hη := C.η_le
    have h0 := (shiftShare_mem C.eps (15 / 8 * t - 29 / 16)).1
    have h1 := (shiftShare_mem C.eps (15 / 8 * t - 7 / 8)).2
    have hlo : 231 < 480 * t ∧ 480 * t < 473 := by
      rw [windowX] at hx
      constructor <;> by_contra hc
      · have := monotone_shiftShare hε (show 15 / 8 * t - 7 / 8 ≤ 7 / 256 by linarith)
        linarith
      · have := monotone_shiftShare hε (show (9 / 256 : ℝ) ≤ 15 / 8 * t - 29 / 16 by linarith)
        linarith
    obtain ⟨-, -, e2, e1⟩ := C.reflect_props
    rcases hout with ho | ho
    · rw [fingerY, windowHeight, windowTime_of_le ho, e2, ramp_of_nonpos (by linarith),
        ramp_of_nonpos (by linarith)]
      norm_num [abs_of_nonpos]
    · rw [fingerY, windowHeight, windowTime_of_ge ho, e1, ramp_of_nonpos (by linarith),
        ramp_of_nonpos (by linarith)]
      norm_num [abs_of_nonneg]

/-- The shadow is smooth near the side. -/
theorem contDiffAt_shadow {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    ContDiffAt ℝ ∞ C.shadow t ∧ ContDiff ℝ ∞ C.rise := by
  have ht : ContDiff ℝ ∞ C.tau := C.rho.symm.smooth.comp contDiff_windowTime
  have harg : ContDiff ℝ ∞ fun t => 2 * π * C.tau t := contDiff_const.mul ht
  exact ⟨(contDiff_const.mul (contDiff_cos.comp harg)).contDiffAt.prodMk
    ((contDiffAt_bandHeight C.η_pos (C.abs_windowX_sub_one h)).comp t
      (contDiff_windowX _).contDiffAt), contDiff_const.mul (contDiff_sin.comp harg)⟩

/-- **The shadow is regular**, and where it changes its level it moves towards the middle. -/
theorem deriv_shadow {t : ℝ} (h : 1 - C.η < windowX C.eps t) :
    deriv C.shadow t ≠ 0 ∧ (C.shadow t).1 * (deriv C.shadow t).2 ≤ 0 := by
  obtain ⟨h0, h1⟩ := C.mem_of_near h
  obtain ⟨d, hd, hdu⟩ := exists_hasDerivAt_bandHeight C.η_pos (C.abs_windowX_sub_one h)
  have hu := hdu.comp t (hasDerivAt_windowX C.eps t)
  have hτ : HasDerivAt C.tau
      (deriv C.rho.symm.toFun (windowTime t) * deriv windowTime t) t :=
    (C.rho.symm.differentiable _).hasDerivAt.comp t
      (contDiff_windowTime.differentiable (by simp) t).hasDerivAt
  have hX := ((hτ.const_mul (2 * π)).cos).const_mul 2
  have hs : HasDerivAt C.shadow _ t := hX.prodMk hu
  rw [hs.deriv]
  have hε := C.eps_pos.le
  have hε' := C.eps_le
  refine ⟨fun hz => ?_, ?_⟩
  · simp only [Prod.mk_eq_zero, mul_eq_zero, hd.ne', false_or] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rcases le_or_gt (480 * t) 233 with h3 | h3
    · exact deriv_windowX_ne_zero hε hε' (t := t) (.inl ⟨by linarith, by linarith [C.eps_pos]⟩)
        (by rw [(hasDerivAt_windowX C.eps t).deriv]; simpa [mul_eq_zero] using hz2)
    rcases le_or_gt 471 (480 * t) with h4 | h4
    · exact deriv_windowX_ne_zero hε hε' (t := t) (.inr ⟨by linarith [C.eps_pos], by linarith⟩)
        (by rw [(hasDerivAt_windowX C.eps t).deriv]; simpa [mul_eq_zero] using hz2)
    obtain ⟨t0, t1⟩ := C.tau_mem_Ioo ⟨h3, h4⟩
    have hsin : sin (2 * π * C.tau t) ≠ 0 := by
      intro hs0
      have := sin_pos_of_pos_of_lt_pi (x := 2 * π * C.tau t - π) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
      rw [sin_sub_pi, hs0] at this
      linarith
    have := (C.rho.symm.deriv_pos (windowTime t)).ne'
    have := ((deriv_windowTime t).2 ⟨h3, h4⟩).ne'
    simp [pi_ne_zero, *] at hz1
  · simp only [shadow]
    have hn : ∀ u, 0 ≤ deriv (shiftShare C.eps) u := fun u =>
      (monotone_shiftShare hε).deriv_nonneg
    obtain ⟨hq1, hq2⟩ := C.rho_symm_ends
    obtain ⟨t0, t1⟩ := C.tau_mem t
    rcases le_or_gt (480 * t) (233 + 256 * C.eps) with h3 | h3
    · -- the parameter is before `3/4`
      rw [deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 29 / 16) (.inl (by linarith)), sub_zero]
      have hτ3 : C.tau t ≤ 3 / 4 := by
        rw [← C.rho.strictMono.le_iff_le, tau,
          show C.rho.toFun (C.rho.symm.toFun (windowTime t)) = windowTime t from
            C.rho.toFun_symm _]
        linarith [windowTime_le_add hε hε' h3, C.lt_quarter]
      have hc := cos_nonpos_of_pi_div_two_le_of_le (x := 2 * π * C.tau t)
        (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg hd.le (mul_nonneg (by norm_num) (hn _)))
    rcases le_or_gt (471 - 256 * C.eps) (480 * t) with h4 | h4
    · rw [deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 7 / 8) (.inr (by linarith)), zero_sub,
        mul_neg, mul_neg, mul_neg, neg_nonpos]
      have hτ3 : 3 / 4 ≤ C.tau t := by
        rw [← C.rho.strictMono.le_iff_le, tau,
          show C.rho.toFun (C.rho.symm.toFun (windowTime t)) = windowTime t from
            C.rho.toFun_symm _]
        linarith [sub_le_windowTime hε hε' h4, C.quarter_lt]
      have hc : 0 ≤ cos (2 * π * C.tau t) := by
        rw [← cos_sub_two_pi]
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [pi_pos])
          (by nlinarith [pi_pos])
      exact mul_nonneg (by linarith) (mul_nonneg hd.le (mul_nonneg (by norm_num) (hn _)))
    · rw [deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 29 / 16) (.inl (by linarith)),
        deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 7 / 8) (.inr (by linarith))]
      simp

/-- **The shadow has no double point.** -/
theorem shadow_injOn : InjOn C.shadow {t | 1 - C.η < windowX C.eps t} := by
  intro s hs t ht e
  simp only [shadow, Prod.mk.injEq] at e
  have hc : cos (2 * π * C.tau s - π) = cos (2 * π * C.tau t - π) := by
    rw [cos_sub_pi, cos_sub_pi]; linarith [e.1]
  obtain ⟨s0, s1⟩ := C.tau_mem s
  obtain ⟨t0, t1⟩ := C.tau_mem t
  have hm : ∀ {a : ℝ}, 1 / 2 ≤ a → a ≤ 1 → 2 * π * a - π ∈ Icc 0 π := fun h0 h1 =>
    ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hτ : C.tau s = C.tau t := by
    have := injOn_cos (hm s0 s1) (hm t0 t1) hc
    nlinarith [pi_pos]
  have hT : windowTime s = windowTime t := C.rho.symm.strictMono.injective hτ
  have hx : windowX C.eps s = windowX C.eps t := by
    have h := congrArg (slabHeight C.η ∘ (2 * ·)) e.2
    simp only [comp_apply, slabHeight_bandHeight C.η_pos (C.abs_windowX_sub_one hs),
      slabHeight_bandHeight C.η_pos (C.abs_windowX_sub_one ht)] at h
    linarith
  have hz : ∀ r, 1 - C.η < windowX C.eps r →
      480 * r ∈ Ioo (231 - 256 * C.eps) (473 + 256 * C.eps) := fun r hr => by
    obtain ⟨h0, h1⟩ := C.mem_of_near hr
    exact ⟨by linarith [C.eps_pos], by linarith [C.eps_pos]⟩
  exact windowTime_injOn C.eps_pos C.eps_le (hz s hs) (hz t ht) (Prod.ext hx hT)

end SlideWindow

end Kirby.SlideHandlebody

end

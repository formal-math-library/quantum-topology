/-
Sliding a vertical ellipse inside a band to a curve symmetric about a point.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Curves
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sliding a site circle

Over a site a band goes up vertically and then straight to a centre at a level of its own,
continued by its mirror image.  The vertical ellipse of the site slides inside the band to a
curve symmetric about the centre.

## Main definitions

* `BranchedCover.BandSetting`, `BranchedCover.BandSetting.slide`.

## Main results

* `BranchedCover.isLinkCurves_slide`: sliding circles stay a link.
* `BranchedCover.BandSetting.slide_ne`: they miss the points below that avoid the sites.
-/

open Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BranchedCover

/-- Two real multiples of independent numbers are equal only if both vanish. -/
theorem eq_zero_of_ofReal_mul_eq {a b : ℂ} {x y : ℝ} (h : (a * conj b).im ≠ 0)
    (e : (x : ℂ) * a = y * b) : x = 0 ∧ y = 0 := by
  have e1 : (x : ℂ) * (a * conj b) = y * (b * conj b) := by rw [← mul_assoc, e, mul_assoc]
  have e2 : (x : ℂ) * (a * conj a) = y * (b * conj a) := by rw [← mul_assoc, e, mul_assoc]
  have h1 := congrArg Complex.im e1
  have h2 := congrArg Complex.im e2
  rw [Complex.mul_conj] at h1 h2
  simp only [Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, mul_eq_zero] at h1 h2
  refine ⟨h1.resolve_right h, ?_⟩
  have hb : (b * conj a).im = -(a * conj b).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hb, eq_comm, mul_eq_zero] at h2
  exact h2.resolve_right (neg_ne_zero.2 h)

/-- The width coordinate along a site circle. -/
def slideWidth (ε t : ℝ) : ℝ :=
  -(ε * Real.cos (2 * Real.pi * t))

/-- The width coordinate is at most the width. -/
theorem abs_slideWidth_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |slideWidth ε t| ≤ ε := by
  rw [slideWidth, abs_neg, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (Real.abs_cos_le_one _)

/-- What is chosen to slide the circle of one site. -/
structure BandSetting where
  /-- The profile of the mirror symmetric band. -/
  profile : ℝ → ℝ
  /-- The centre. -/
  centre : ℂ
  /-- The point of the site. -/
  point : ℂ
  /-- The direction of the circle. -/
  dir : ℂ
  /-- The level of the band over the centre. -/
  top : ℝ
  /-- The middle height of the circle. -/
  middle : ℝ
  /-- The half height of the circle. -/
  half : ℝ
  contDiff_profile : ContDiff ℝ ∞ profile
  profile_neg : ∀ σ, profile (-σ) = -profile σ
  deriv_profile_zero : deriv profile 0 ≠ 0
  profile_eq_one : ∀ σ, 1 ≤ σ → profile σ = 1
  profile_mem : ∀ σ, 0 < σ → profile σ ∈ Ioc (0 : ℝ) 1
  half_pos : 0 < half
  le_top : middle + half + 2 ≤ top
  independent : ((point - centre) * conj dir).im ≠ 0

namespace BandSetting

variable (B : BandSetting)

/-- The band. -/
def band (p : ℝ × ℝ) : ℂ × ℝ :=
  (B.centre + (B.profile p.1 : ℂ) * (B.point - B.centre + (p.2 : ℂ) * B.dir),
    B.top - p.1 ^ 2 + p.2)

/-- The position of the site circle in the band. -/
def root (ε t : ℝ) : ℝ :=
  Real.sqrt (B.top + slideWidth ε t - (B.middle - B.half * Real.sin (2 * Real.pi * t)))

/-- The position in the band while sliding. -/
def position (ε u t : ℝ) : ℝ :=
  (1 - u) * B.root ε t +
    u * (Real.sqrt (B.top - B.middle + B.half) * Real.sin (2 * Real.pi * t))

/-- The sliding circle. -/
def slide (ε u t : ℝ) : ℂ × ℝ :=
  B.band (B.position ε u t, slideWidth ε t)

/-- The profile vanishes only at zero. -/
theorem profile_eq_zero_iff {σ : ℝ} : B.profile σ = 0 ↔ σ = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy σ 0 with h' | h' | h'
    · have := (B.profile_mem (-σ) (by linarith)).1
      rw [B.profile_neg, h, neg_zero] at this
      exact absurd this (lt_irrefl 0)
    · exact h'
    · exact absurd h (B.profile_mem σ h').1.ne'
  · subst h
    have := B.profile_neg 0
    rw [neg_zero] at this
    linarith

/-- The argument of the root is at least one. -/
theorem one_le_arg {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (t : ℝ) :
    1 ≤ B.top + slideWidth ε t - (B.middle - B.half * Real.sin (2 * Real.pi * t)) := by
  have h1 := (abs_le.1 (abs_slideWidth_le hε t)).1
  have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (2 * Real.pi * t)) B.half_pos.le
  linarith [B.le_top]

/-- The root is at least one. -/
theorem one_le_root {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (t : ℝ) : 1 ≤ B.root ε t :=
  Real.one_le_sqrt.2 (B.one_le_arg hε hε' t)

/-- The band is smooth. -/
theorem contDiff_band : ContDiff ℝ ∞ B.band :=
  (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    (B.contDiff_profile.comp contDiff_fst)).mul (contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).prodMk
    ((contDiff_const.sub (contDiff_fst.pow 2)).add contDiff_snd)

/-- The positions during the slide are smooth. -/
theorem contDiff_position {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => B.position ε p.1 p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (2 * Real.pi * p.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => slideWidth ε p.2 :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).neg
  refine ((contDiff_const.sub contDiff_fst).mul (ContDiff.sqrt ?_ fun p => ?_)).add
    (contDiff_fst.mul (contDiff_const.mul hs))
  · exact (contDiff_const.add hc).sub (contDiff_const.sub (contDiff_const.mul hs))
  · linarith [B.one_le_arg hε hε' p.2]

/-- The slide is a smooth family. -/
theorem contDiff_slide {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    ContDiff ℝ ∞ (uncurry (B.slide ε)) :=
  B.contDiff_band.comp ((B.contDiff_position hε hε').prodMk
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).neg)

/-- The sliding curves are periodic. -/
theorem periodic_slide (ε u : ℝ) : Periodic (B.slide ε u) 1 := fun t => by
  simp only [slide, position, root, slideWidth, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The band is embedded. -/
theorem band_injective : Injective B.band := by
  rintro ⟨σ, v⟩ ⟨σ', v'⟩ h
  simp only [band, Prod.mk.injEq, add_right_inj] at h
  have e : ((B.profile σ - B.profile σ' : ℝ) : ℂ) * (B.point - B.centre) =
      ((B.profile σ' * v' - B.profile σ * v : ℝ) : ℂ) * B.dir := by
    push_cast
    linear_combination h.1
  obtain ⟨h1, h2⟩ := eq_zero_of_ofReal_mul_eq B.independent e
  rw [sub_eq_zero] at h1 h2
  by_cases hg : B.profile σ = 0
  · have hσ := B.profile_eq_zero_iff.1 hg
    have hσ' := B.profile_eq_zero_iff.1 (h1 ▸ hg)
    subst hσ; subst hσ'
    simpa using h.2
  have hv : v = v' := by
    rw [← h1] at h2
    exact (mul_left_cancel₀ hg h2).symm
  subst hv
  have hsq : σ ^ 2 = σ' ^ 2 := by linarith [h.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
  · rw [h3]
  · exfalso
    rw [h3, B.profile_neg] at h1 hg
    exact hg (by linarith)

/-- The sliding circle is simple. -/
theorem slide_eq_imp {ε u : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : B.slide ε u s = B.slide ε u t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (B.band_injective h)
  simp only [slideWidth, neg_inj] at h2
  rcases eq_add_int_or_eq_neg_add_int_of_cos_eq (mul_left_cancel₀ hε.ne' h2) with hk | ⟨k, rfl⟩
  · exact hk
  have hs : Real.sin (2 * Real.pi * (-s + k)) = -Real.sin (2 * Real.pi * s) := by
    rw [mul_add, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, mul_neg, Real.sin_neg]
  have hc : slideWidth ε (-s + k) = slideWidth ε s := by
    rw [slideWidth, slideWidth, mul_add, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, mul_neg, Real.cos_neg]
  simp only [position, root, hc, hs] at h1
  set a := Real.sqrt (B.top + slideWidth ε s - (B.middle - B.half * Real.sin (2 * Real.pi * s)))
  set b := Real.sqrt (B.top + slideWidth ε s - (B.middle - B.half * -Real.sin (2 * Real.pi * s)))
  have ha : a ^ 2 = B.top + slideWidth ε s - (B.middle - B.half * Real.sin (2 * Real.pi * s)) :=
    Real.sq_sqrt (zero_le_one.trans (B.one_le_arg hε.le hε' s))
  have hb : b ^ 2 = B.top + slideWidth ε s - (B.middle - B.half * -Real.sin (2 * Real.pi * s)) := by
    refine Real.sq_sqrt (zero_le_one.trans ?_)
    have := B.one_le_arg hε.le hε' (-s + k)
    rwa [hc, hs] at this
  have hR : 0 < Real.sqrt (B.top - B.middle + B.half) :=
    Real.sqrt_pos.2 (by linarith [B.le_top, B.half_pos])
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le one_pos (B.one_le_root hε.le hε' s)) (Real.sqrt_nonneg _)
  have hsin : Real.sin (2 * Real.pi * s) = 0 := by
    by_contra hne
    have key : ((1 - u) * (2 * B.half) + u * (2 * Real.sqrt (B.top - B.middle + B.half)) *
        (a + b)) * Real.sin (2 * Real.pi * s) = 0 := by
      linear_combination (a + b) * h1 - (1 - u) * (ha - hb)
    rcases mul_eq_zero.1 key with h' | h'
    · rcases eq_or_lt_of_le hu.2 with rfl | hu1
      · simp [hR.ne', hab.ne'] at h'
      · have := mul_pos (sub_pos.2 hu1) (mul_pos two_pos B.half_pos)
        nlinarith [mul_nonneg (mul_nonneg hu.1 (mul_pos two_pos hR).le) hab.le]
    · exact hne h'
  obtain ⟨m, hm⟩ := exists_int_of_sin_eq_zero hsin
  exact ⟨k - m, by push_cast; linarith⟩

/-- The sliding circle is regular. -/
theorem deriv_slide_ne_zero {ε u : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : deriv (B.slide ε u) t ≠ 0 := by
  set w := slideWidth ε t with hw
  set σ := B.position ε u t with hσ
  set s := Real.sin (2 * Real.pi * t) with hs
  set co := Real.cos (2 * Real.pi * t) with hco
  have hl : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hv : HasDerivAt (slideWidth ε) (ε * (s * (2 * Real.pi))) t := by
    refine (hl.cos.const_mul ε).fun_neg.congr_deriv ?_
    rw [hs]; ring
  have harg := (hv.const_add B.top).fun_sub ((hl.sin.const_mul B.half).const_sub B.middle)
  have hr0 : 0 < B.root ε t := lt_of_lt_of_le one_pos (B.one_le_root hε.le hε' t)
  have hroot := harg.sqrt (by linarith [B.one_le_arg hε.le hε' t])
  set σ' := (1 - u) * ((ε * (s * (2 * Real.pi)) - -(B.half * (co * (2 * Real.pi)))) /
    (2 * B.root ε t)) + u * (Real.sqrt (B.top - B.middle + B.half) * (co * (2 * Real.pi)))
    with hσ'
  have hpos : HasDerivAt (B.position ε u) σ' t :=
    (hroot.const_mul (1 - u)).fun_add
      ((hl.sin.const_mul (Real.sqrt (B.top - B.middle + B.half))).const_mul u)
  have hg := ((B.contDiff_profile.differentiable (by simp) σ).hasDerivAt.comp t hpos).ofReal_comp
  have hz := (hg.fun_mul ((hv.ofReal_comp.mul_const B.dir).const_add
    (B.point - B.centre))).const_add B.centre
  have hh := ((hpos.fun_pow 2).const_sub B.top).fun_add hv
  have hall : HasDerivAt (B.slide ε u)
      (((deriv B.profile σ * σ' : ℝ) : ℂ) * (B.point - B.centre + (w : ℂ) * B.dir) +
        (B.profile σ : ℂ) * (((ε * (s * (2 * Real.pi)) : ℝ) : ℂ) * B.dir),
        -(2 * σ * σ') + ε * (s * (2 * Real.pi))) t := by
    refine (hz.prodMk hh).congr_deriv ?_
    simp [hσ, hw, mul_assoc]
  rw [hall.deriv]
  intro h
  simp only [Prod.mk_eq_zero] at h
  have e : ((deriv B.profile σ * σ' : ℝ) : ℂ) * (B.point - B.centre) =
      ((-(deriv B.profile σ * σ' * w + B.profile σ * (ε * (s * (2 * Real.pi)))) : ℝ) : ℂ) *
        B.dir := by
    push_cast at h ⊢
    linear_combination h.1
  obtain ⟨h1, h2⟩ := eq_zero_of_ofReal_mul_eq B.independent e
  rw [h1, zero_mul, zero_add, neg_eq_zero, mul_eq_zero, B.profile_eq_zero_iff] at h2
  by_cases hs0 : s = 0
  · have hc : co ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [← hs, ← hco, hs0, hc] at this
      norm_num at this
    have hσ'0 : σ' ≠ 0 := by
      have h3 : σ' = ((1 - u) * (B.half / (2 * B.root ε t)) +
          u * Real.sqrt (B.top - B.middle + B.half)) * (co * (2 * Real.pi)) := by
        rw [hσ', hs0]; ring
      rw [h3]
      refine mul_ne_zero (ne_of_gt ?_) (mul_ne_zero hc Real.two_pi_pos.ne')
      have hR : 0 < Real.sqrt (B.top - B.middle + B.half) :=
        Real.sqrt_pos.2 (by linarith [B.le_top, B.half_pos])
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · have := B.half_pos
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        positivity
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 hu.2) (div_pos B.half_pos (by positivity)).le)
          (mul_pos hu0 hR)
    have hd : deriv B.profile σ = 0 := (mul_eq_zero.1 h1).resolve_right hσ'0
    have hσ0 : σ = 0 := by
      have := h.2
      rw [hs0] at this
      simpa [hσ'0] using this
    exact B.deriv_profile_zero (hσ0 ▸ hd)
  · have hv0 : ε * (s * (2 * Real.pi)) ≠ 0 :=
      mul_ne_zero hε.ne' (mul_ne_zero hs0 Real.two_pi_pos.ne')
    rcases h2 with h2 | h2
    · have := h.2
      rw [h2] at this
      exact hv0 (by simpa using this)
    · exact hv0 h2

/-- **The sliding circle misses a point below it which avoids the site or lies between the
heights of the circle.** -/
theorem slide_ne {ε u : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) {z : ℂ} {h : ℝ}
    (hh : h + 2 ≤ B.top) (hz : B.centre.re < z.re)
    (hside : ∀ v : ℝ, |v| ≤ ε → B.centre.re < (B.point + (v : ℂ) * B.dir).re)
    (hsite : ∀ v : ℝ, |v| ≤ ε → z = B.point + (v : ℂ) * B.dir → v = 0 ∧ |h - B.middle| < B.half)
    (t : ℝ) : B.slide ε u t ≠ (z, h) := by
  intro e
  simp only [slide, band, Prod.mk.injEq] at e
  set σ := B.position ε u t with hσ
  set v := slideWidth ε t with hv
  have hvε := abs_slideWidth_le hε.le t
  have hsq : 1 ≤ σ ^ 2 := by linarith [(abs_le.1 hvε).1, e.2]
  rcases le_abs.1 ((one_le_sq_iff_one_le_abs σ).1 hsq) with hσ1 | hσ1
  · rw [B.profile_eq_one σ hσ1, Complex.ofReal_one, one_mul] at e
    obtain ⟨hv0, hbetween⟩ := hsite v hvε (by rw [← e.1]; ring)
    rw [abs_lt] at hbetween
    have hcos : Real.cos (2 * Real.pi * t) = 0 := by
      simpa [hv, slideWidth, hε.ne'] using hv0
    have hsin := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    rw [hcos] at hsin
    rw [hv0] at e
    have hp1 : 0 ≤ B.top - B.middle + B.half := by linarith [B.le_top, B.half_pos]
    have hp2 : 0 ≤ B.top - B.middle - B.half := by linarith [B.le_top]
    rcases sq_eq_one_iff.1 (show Real.sin (2 * Real.pi * t) ^ 2 = 1 by linarith) with hs | hs
    · have : σ = Real.sqrt (B.top - B.middle + B.half) := by
        rw [hσ, position, root, ← hv, hv0, hs]
        ring_nf
      rw [this, Real.sq_sqrt hp1] at e
      linarith [e.2]
    · have hle : σ ≤ Real.sqrt (B.top - B.middle - B.half) := by
        rw [hσ, position, root, ← hv, hv0, hs,
          show B.top + 0 - (B.middle - B.half * -1) = B.top - B.middle - B.half by ring]
        have := mul_nonneg hu.1 (Real.sqrt_nonneg (B.top - B.middle + B.half))
        have := mul_nonneg hu.1 (Real.sqrt_nonneg (B.top - B.middle - B.half))
        linarith
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ σ) hle 2
      rw [Real.sq_sqrt hp2] at this
      linarith [e.2]
  · rw [← neg_neg σ, B.profile_neg, B.profile_eq_one (-σ) hσ1] at e
    have := hside v hvε
    rw [← e.1] at hz
    simp at hz this
    linarith

/-- The slide starts at the site circle, its parameter shifted by half a period. -/
theorem slide_zero {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (t : ℝ) :
    B.slide ε 0 t = (B.point + (slideWidth ε t : ℂ) * B.dir,
      B.middle - B.half * Real.sin (2 * Real.pi * t)) := by
  have hr := B.one_le_root hε hε' t
  simp only [slide, band, position, sub_zero, one_mul, zero_mul, add_zero,
    B.profile_eq_one _ hr, Complex.ofReal_one, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [root, Real.sq_sqrt (zero_le_one.trans (B.one_le_arg hε hε' t))]
  ring

/-- The last stage is symmetric about the centre. -/
theorem slide_one_neg (ε t : ℝ) :
    B.slide ε 1 (-t) = (2 * B.centre - (B.slide ε 1 t).1, (B.slide ε 1 t).2) := by
  simp only [slide, band, position, slideWidth, sub_self, zero_mul, zero_add, one_mul,
    mul_neg (2 * Real.pi), Real.sin_neg, Real.cos_neg, mul_neg, B.profile_neg, Prod.mk.injEq,
    Complex.ofReal_neg, neg_sq, and_true]
  ring

/-- The half between the fixed parameters lies on the open segments from the centre to the
circle's shadow. -/
theorem slide_one_mem {ε t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ g ∈ Ioc (0 : ℝ) 1, (B.slide ε 1 t).1 =
      B.centre + (g : ℂ) * (B.point + (slideWidth ε t : ℂ) * B.dir - B.centre) := by
  have hs : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [Real.pi_pos, ht.2])
  have hR : 0 < Real.sqrt (B.top - B.middle + B.half) :=
    Real.sqrt_pos.2 (by linarith [B.le_top, B.half_pos])
  refine ⟨_, B.profile_mem _ (mul_pos hR hs), ?_⟩
  simp only [slide, band, position, sub_self, zero_mul, zero_add, one_mul]
  ring

/-- The heights at the two fixed parameters of the last stage. -/
theorem slide_one_ends (ε : ℝ) :
    (B.slide ε 1 0).2 = B.top - ε ∧ (B.slide ε 1 (1 / 2)).2 = B.top + ε := by
  have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  simp only [slide, band, position, slideWidth, h]
  simp [sub_eq_add_neg]

end BandSetting

/-- **Sliding circles stay a link**: the shadows of two bands meet only at the centre, where
their levels differ. -/
theorem isLinkCurves_slide {ι : Type*} {B : ι → BandSetting} {c : ℂ} {ε u : ℝ}
    (hc : ∀ i, (B i).centre = c) (hε : 0 < ε) (hε' : ε ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (htop : ∀ i j, i ≠ j → 2 * ε < |(B i).top - (B j).top|)
    (hind : ∀ i j, i ≠ j → ∀ v v' : ℝ, |v| ≤ ε → |v'| ≤ ε →
      (((B i).point + (v : ℂ) * (B i).dir - c) *
        conj ((B j).point + (v' : ℂ) * (B j).dir - c)).im ≠ 0) :
    IsLinkCurves fun i => (B i).slide ε u where
  contDiff i := ((B i).contDiff_slide hε.le hε').comp (contDiff_const.prodMk contDiff_id)
  periodic i := (B i).periodic_slide ε u
  deriv_ne_zero i := (B i).deriv_slide_ne_zero hε hε' hu
  eq_imp i j s t h := by
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (B i).slide_eq_imp hε hε' hu h⟩
    exfalso
    simp only [BandSetting.slide, BandSetting.band, hc, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_ofReal_mul_eq
      (x := (B i).profile ((B i).position ε u s)) (y := (B j).profile ((B j).position ε u t))
      (hind i j hij _ _ (abs_slideWidth_le hε.le s) (abs_slideWidth_le hε.le t))
      (by linear_combination h.1)
    rw [(B i).profile_eq_zero_iff] at h1
    rw [(B j).profile_eq_zero_iff] at h2
    have e := h.2
    rw [h1, h2] at e
    have := htop i j hij
    have hs := abs_le.1 (abs_slideWidth_le hε.le s)
    have ht := abs_le.1 (abs_slideWidth_le hε.le t)
    rcases lt_abs.1 this with h' | h' <;> linarith

end BranchedCover

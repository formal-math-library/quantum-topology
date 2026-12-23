/-
Folding the shadow of a descending component about a point to its right.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.Fold.Curves
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Folding a component

The shadow of a descending component is run through by a parameter `t` whose half `0 < t < 1 / 2`
covers all of it but a short piece before the base point.  In three phases the piece and its
surroundings are straightened, pulled out to the right by a finger, and turned into the mirror
image of the rest about a centre further to the right and below, the two points at opposite
parameters staying apart.

## Main definitions

* `BranchedCover.FoldSetting`, `BranchedCover.FoldSetting.shadow`.

## Main results

* `BranchedCover.FoldSetting.shadow_ne_neg`, `BranchedCover.FoldSetting.deriv_shadow_zero_ne_zero`,
  `BranchedCover.FoldSetting.deriv_shadow_half_ne_zero`: the phases give curves over levels.
* `BranchedCover.FoldSetting.shadow_cases`: where the moving points are.
* `BranchedCover.FoldSetting.shadow_one_neg`, `BranchedCover.FoldSetting.shadow_one_mem`: the
  last stage is symmetric.
-/

open Set Function Filter Complex
open scoped ContDiff Topology

noncomputable section

namespace BranchedCover

/-- What is chosen to fold the shadow of one component. -/
structure FoldSetting where
  /-- The shadow. -/
  curve : ℝ → ℂ
  /-- The change of parameter. -/
  time : ℝ → ℝ
  /-- The cut-off for the straightening and the finger. -/
  inner : ℝ → ℝ
  /-- The cut-off for the reflection. -/
  outer : ℝ → ℝ
  /-- The size of the window at the base point. -/
  width : ℝ
  /-- The length of the piece before the base point. -/
  gap : ℝ
  /-- The size of the window in the plane. -/
  radius : ℝ
  /-- The length of the finger. -/
  length : ℝ
  /-- A bound for the shadow. -/
  bound : ℝ
  /-- The direction of the finger. -/
  dir : ℂ
  /-- The centre of the reflection. -/
  centre : ℂ
  contDiff_curve : ContDiff ℝ ∞ curve
  periodic_curve : Periodic curve 1
  contDiff_time : ContDiff ℝ ∞ time
  deriv_time_pos : ∀ t, 0 < deriv time t
  time_add_one : ∀ t, time (t + 1) = time t + 1
  time_zero : time 0 = 0
  time_half : time (1 / 2) = 1 - gap
  contDiff_inner : ContDiff ℝ ∞ inner
  periodic_inner : Periodic inner 1
  inner_mem : ∀ s, inner s ∈ Icc (0 : ℝ) 1
  inner_eq_one : ∀ s ∈ Icc (2 * width) (1 - 2 * width), inner s = 1
  inner_eq_zero : ∀ (s : ℝ) (k : ℤ), |s - k| ≤ width → inner s = 0
  contDiff_outer : ContDiff ℝ ∞ outer
  periodic_outer : Periodic outer 1
  outer_mem : ∀ s, outer s ∈ Icc (0 : ℝ) 1
  outer_eq_one : ∀ s ∈ Icc width (1 - width), outer s = 1
  outer_eq_zero : ∀ (s : ℝ) (k : ℤ), |s - k| ≤ (gap + width) / 2 → outer s = 0
  gap_pos : 0 < gap
  gap_lt_width : gap < width
  width_le : 4 * width ≤ 1
  radius_pos : 0 < radius
  length_nonneg : 0 ≤ length
  bound_lt : bound + 3 * radius < (curve 0).re + length
  norm_curve_le : ∀ s, ‖curve s‖ ≤ bound
  norm_sub_base_le : ∀ s, |s| ≤ 2 * width → ‖curve s - curve 0‖ ≤ radius
  injOn_im : InjOn (fun s => (curve s).im) (Icc (-(2 * width)) (2 * width))
  deriv_im_ne_zero : ∀ s, |s| ≤ gap → (deriv curve s).im ≠ 0
  ne_before : ∀ a ∈ Icc (-gap) 0, ∀ b ∈ Ioo a (a + 1), curve a ≠ curve b
  re_lt_before : ∀ a ∈ Icc (-gap) 0, ∀ b ∈ Icc width (1 - width), (curve b).re < (curve a).re
  dir_re : dir.re = 1
  centre_re : bound + length * ‖dir‖ + 3 * radius + 1 < centre.re
  centre_im : centre.im < -(bound + length * ‖dir‖ + 3 * radius)

/-- The weight of the `i`-th phase of the fold at the time `u`. -/
def foldPhase (i u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - i)

/-- The phases do not overlap. -/
theorem foldPhase_cases (u : ℝ) :
    (foldPhase 1 u = 0 ∧ foldPhase 2 u = 0) ∨ (foldPhase 0 u = 1 ∧ foldPhase 2 u = 0) ∨
      (foldPhase 0 u = 1 ∧ foldPhase 1 u = 1) := by
  rcases le_total (3 * u) 1 with h | h
  · exact .inl ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  rcases le_total (3 * u) 2 with h' | h'
  · exact .inr (.inl ⟨Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)⟩)
  · exact .inr (.inr ⟨Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)⟩)

/-- The phases are weights. -/
theorem foldPhase_mem (i u : ℝ) : foldPhase i u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

namespace FoldSetting

variable (F : FoldSetting)

/-- The shadow in the new parameter. -/
def base (t : ℝ) : ℂ :=
  F.curve (F.time t)

/-- The inner cut-off in the new parameter. -/
def inside (t : ℝ) : ℝ :=
  F.inner (F.time t)

/-- The outer cut-off in the new parameter. -/
def outside (t : ℝ) : ℝ :=
  F.outer (F.time t)

/-- The straightening. -/
def shear (t : ℝ) : ℂ :=
  ((1 - F.inside t - F.inside (-t) : ℝ) : ℂ) *
    (((-(F.radius * Real.sin (2 * Real.pi * t)) : ℝ) : ℂ) - (F.base t - F.base (-t)) / 2)

/-- The finger. -/
def finger (t : ℝ) : ℂ :=
  (((1 - F.inside t) * F.length : ℝ) : ℂ) * F.dir

/-- The shadow with the finger. -/
def pushed (t : ℝ) : ℂ :=
  F.base t + F.shear t + F.finger t

/-- The reflected shadow. -/
def folded (t : ℝ) : ℂ :=
  F.centre + (F.outside t : ℂ) * (F.pushed t - F.centre) -
    (F.outside (-t) : ℂ) * (F.pushed (-t) - F.centre) +
    (((1 - F.outside t - F.outside (-t)) * Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * (-1 + I)

/-- The shadow during the fold. -/
def shadow (u t : ℝ) : ℂ :=
  F.base t + (foldPhase 0 u : ℂ) * F.shear t + (foldPhase 1 u : ℂ) * F.finger t +
    (foldPhase 2 u : ℂ) * (F.folded t - F.pushed t)

/-- The width is positive. -/
theorem width_pos : 0 < F.width :=
  F.gap_pos.trans F.gap_lt_width

/-- The parameter is strictly increasing. -/
theorem strictMono_time : StrictMono F.time :=
  strictMono_of_deriv_pos F.deriv_time_pos

/-- The parameter commutes with integer shifts. -/
theorem time_add_int (t : ℝ) (k : ℤ) : F.time (t + k) = F.time t + k := by
  have h : Periodic (fun t => F.time t - t) 1 := fun t => by simp [F.time_add_one]
  have := (h.int_mul k) t
  simp only [mul_one] at this
  linarith

/-- The parameter sends the two halves to the two pieces. -/
theorem time_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    F.time t ∈ Icc 0 (1 - F.gap) ∧ F.time (-t) ∈ Icc (-F.gap) 0 := by
  have hh : F.time (-(1 / 2)) = -F.gap := by
    have := F.time_add_int (-(1 / 2)) 1
    norm_num [F.time_half] at this ⊢
    linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← F.time_zero]; exact F.strictMono_time.monotone ht.1
  · rw [← F.time_half]; exact F.strictMono_time.monotone ht.2
  · rw [← hh]; exact F.strictMono_time.monotone (neg_le_neg ht.2)
  · rw [← F.time_zero]; exact F.strictMono_time.monotone (neg_nonpos.2 ht.1)

/-- The base curve is periodic. -/
theorem periodic_base : Periodic F.base 1 := fun t => by
  simp only [base, F.time_add_one, F.periodic_curve (F.time t)]

/-- The inner weight is periodic. -/
theorem periodic_inside : Periodic F.inside 1 := fun t => by
  simp only [inside, F.time_add_one, F.periodic_inner (F.time t)]

/-- The outer weight is periodic. -/
theorem periodic_outside : Periodic F.outside 1 := fun t => by
  simp only [outside, F.time_add_one, F.periodic_outer (F.time t)]

/-- Of two opposite parameters one is in the short piece. -/
theorem eq_zero_or_eq_zero (t : ℝ) :
    (F.inside t = 0 ∧ F.outside t = 0) ∨ (F.inside (-t) = 0 ∧ F.outside (-t) = 0) := by
  have key : ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ k : ℤ,
      F.inside (-r + k) = 0 ∧ F.outside (-r + k) = 0 := fun r hr k => by
    have h := (F.time_mem hr).2
    have h' : |F.time (-r + k) - k| ≤ F.gap := by
      rw [F.time_add_int, add_sub_cancel_right, abs_le]
      exact ⟨h.1, h.2.trans F.gap_pos.le⟩
    exact ⟨F.inner_eq_zero _ k (h'.trans F.gap_lt_width.le),
      F.outer_eq_zero _ k (h'.trans (by linarith [F.gap_lt_width]))⟩
  rcases le_total (Int.fract t) (1 / 2) with h | h
  · refine .inr ?_
    have := key (Int.fract t) ⟨Int.fract_nonneg t, h⟩ (-⌊t⌋)
    rwa [show -Int.fract t + ((-⌊t⌋ : ℤ) : ℝ) = -t by push_cast; linarith [Int.fract_add_floor t]]
      at this
  · refine .inl ?_
    have := key (1 - Int.fract t) ⟨by linarith [Int.fract_lt_one t], by linarith⟩ (⌊t⌋ + 1)
    rwa [show -(1 - Int.fract t) + ((⌊t⌋ + 1 : ℤ) : ℝ) = t by
      push_cast; linarith [Int.fract_add_floor t]] at this

/-- Off the plateau of the inner cut-off the parameter is in the window. -/
theorem exists_window {t : ℝ} (h : F.inside t ≠ 1) :
    ∃ k : ℤ, |F.time t - k| ≤ 2 * F.width := by
  by_contra! hc
  refine h ?_
  have hf : F.inner (F.time t) = F.inner (Int.fract (F.time t)) := by
    have := (F.periodic_inner.int_mul ⌊F.time t⌋) (Int.fract (F.time t))
    rwa [mul_one, Int.fract_add_floor] at this
  rw [inside, hf]
  refine F.inner_eq_one _ ⟨?_, ?_⟩
  · have := hc ⌊F.time t⌋
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at this
    exact this.le
  · have := hc (⌊F.time t⌋ + 1)
    rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [Int.lt_floor_add_one (F.time t)])]
      at this
    linarith [Int.fract_add_floor (F.time t)]

/-- Off the plateau of the inner cut-off the shadow is near the base point. -/
theorem norm_base_sub_le {t : ℝ} (h : F.inside t ≠ 1) : ‖F.base t - F.curve 0‖ ≤ F.radius := by
  obtain ⟨k, hk⟩ := F.exists_window h
  have := F.periodic_curve.sub_int_mul_eq (x := F.time t) k
  rw [mul_one] at this
  rw [base, ← this]
  exact F.norm_sub_base_le _ hk

/-- Off the plateau of the outer cut-off the inner one vanishes. -/
theorem inside_eq_zero_of_outside {t : ℝ} (h : F.outside t ≠ 1) : F.inside t = 0 := by
  by_contra hc
  refine h ?_
  have hout : ∀ k : ℤ, F.width < |F.time t - k| := fun k => not_le.1 fun hk =>
    hc (F.inner_eq_zero _ k hk)
  have hf : F.outer (F.time t) = F.outer (Int.fract (F.time t)) := by
    have := (F.periodic_outer.int_mul ⌊F.time t⌋) (Int.fract (F.time t))
    rwa [mul_one, Int.fract_add_floor] at this
  rw [outside, hf]
  refine F.outer_eq_one _ ⟨?_, ?_⟩
  · have := hout ⌊F.time t⌋
    rw [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at this
    exact this.le
  · have := hout (⌊F.time t⌋ + 1)
    rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith [Int.lt_floor_add_one (F.time t)])]
      at this
    linarith [Int.fract_add_floor (F.time t)]

/-! ### Smoothness -/

/-- The base curve is smooth. -/
theorem contDiff_base : ContDiff ℝ ∞ F.base :=
  F.contDiff_curve.comp F.contDiff_time

/-- The inner weight is smooth. -/
theorem contDiff_inside : ContDiff ℝ ∞ F.inside :=
  F.contDiff_inner.comp F.contDiff_time

/-- The outer weight is smooth. -/
theorem contDiff_outside : ContDiff ℝ ∞ F.outside :=
  F.contDiff_outer.comp F.contDiff_time

/-- The shear is smooth. -/
theorem contDiff_shear : ContDiff ℝ ∞ F.shear :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub F.contDiff_inside).sub
    (F.contDiff_inside.comp contDiff_neg))).mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).neg).sub
    ((F.contDiff_base.sub (F.contDiff_base.comp contDiff_neg)).div_const _))

/-- The finger is smooth. -/
theorem contDiff_finger : ContDiff ℝ ∞ F.finger :=
  (Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.sub F.contDiff_inside).mul contDiff_const)).mul contDiff_const

/-- The pushed curve is smooth. -/
theorem contDiff_pushed : ContDiff ℝ ∞ F.pushed :=
  (F.contDiff_base.add F.contDiff_shear).add F.contDiff_finger

/-- The folded curve is smooth. -/
theorem contDiff_folded : ContDiff ℝ ∞ F.folded :=
  ((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp F.contDiff_outside).mul
      (F.contDiff_pushed.sub contDiff_const))).sub
    ((Complex.ofRealCLM.contDiff.comp (F.contDiff_outside.comp contDiff_neg)).mul
      ((F.contDiff_pushed.comp contDiff_neg).sub contDiff_const))).add
    ((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub F.contDiff_outside).sub
      (F.contDiff_outside.comp contDiff_neg)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const)

/-- The fold is a smooth family. -/
theorem contDiff_shadow : ContDiff ℝ ∞ (uncurry F.shadow) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ((foldPhase i q.1 : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const))
  exact (((F.contDiff_base.comp contDiff_snd).add
    ((hp 0).mul (F.contDiff_shear.comp contDiff_snd))).add
    ((hp 1).mul (F.contDiff_finger.comp contDiff_snd))).add
    ((hp 2).mul ((F.contDiff_folded.comp contDiff_snd).sub (F.contDiff_pushed.comp contDiff_snd)))

/-- The real part of the reflected shadow. -/
theorem folded_re (t : ℝ) : (F.folded t).re = F.centre.re +
    F.outside t * ((F.pushed t).re - F.centre.re) -
    F.outside (-t) * ((F.pushed (-t)).re - F.centre.re) -
    (1 - F.outside t - F.outside (-t)) * Real.sin (2 * Real.pi * t) := by
  simp only [folded, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.neg_re,
    Complex.one_re, Complex.I_re]
  ring

/-- The imaginary part of the reflected shadow. -/
theorem folded_im (t : ℝ) : (F.folded t).im = F.centre.im +
    F.outside t * ((F.pushed t).im - F.centre.im) -
    F.outside (-t) * ((F.pushed (-t)).im - F.centre.im) +
    (1 - F.outside t - F.outside (-t)) * Real.sin (2 * Real.pi * t) := by
  simp only [folded, Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.neg_im,
    Complex.one_im, Complex.I_im]
  ring

/-- A periodic function of the negative is periodic. -/
theorem periodic_neg {α : Type*} {f : ℝ → α} (hf : Periodic f 1) (t : ℝ) :
    f (-(t + 1)) = f (-t) := by
  rw [neg_add', hf.sub_eq]

/-- The pushed curve is periodic. -/
theorem periodic_pushed : Periodic F.pushed 1 := fun t => by
  simp only [pushed, shear, finger, F.periodic_base t, F.periodic_inside t,
    periodic_neg F.periodic_base t, periodic_neg F.periodic_inside t, mul_add, mul_one,
    Real.sin_add_two_pi]

/-- The shadows during the motion are periodic. -/
theorem periodic_shadow (u : ℝ) : Periodic (F.shadow u) 1 := fun t => by
  have h1 := periodic_neg F.periodic_base t
  simp only [shadow, folded, shear, finger, F.periodic_base t, F.periodic_inside t,
    F.periodic_pushed t, F.periodic_outside t, h1, periodic_neg F.periodic_inside t,
    periodic_neg F.periodic_pushed t, periodic_neg F.periodic_outside t, mul_add, mul_one,
    Real.sin_add_two_pi]

/-- The fold starts at the shadow. -/
theorem shadow_zero (t : ℝ) : F.shadow 0 t = F.base t := by
  simp [shadow, foldPhase, Real.smoothTransition.zero_of_nonpos]

/-- The fold ends at the reflected shadow. -/
theorem shadow_one (t : ℝ) : F.shadow 1 t = F.folded t := by
  have h : ∀ i : ℝ, i ≤ 2 → foldPhase i 1 = 1 := fun i hi =>
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [shadow, pushed, h 0 (by norm_num), h 1 (by norm_num), h 2 le_rfl]

/-! ### Where the points are -/

/-- The first two phases move points only inside the finger. -/
theorem two_phases_cases {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    F.base t + (a : ℂ) * F.shear t + (b : ℂ) * F.finger t = F.base t ∨
      ∃ r ∈ Icc 0 F.length, ‖F.base t + (a : ℂ) * F.shear t + (b : ℂ) * F.finger t -
        (F.curve 0 + (r : ℂ) * F.dir)‖ ≤ 3 * F.radius := by
  by_cases h : F.inside t = 1
  · have h' : F.inside (-t) = 0 := by
      rcases F.eq_zero_or_eq_zero t with e | e
      · exact absurd e.1 (by rw [h]; norm_num)
      · exact e.1
    exact .inl (by simp [shear, finger, h, h'])
  refine .inr ⟨b * ((1 - F.inside t) * F.length), ?_, ?_⟩
  · have hi := F.inner_mem (F.time t)
    have := F.length_nonneg
    have h1 : (1 - F.inside t) * F.length ≤ F.length :=
      mul_le_of_le_one_left this (by linarith [hi.1, show F.inside t = F.inner (F.time t) from rfl])
    have h2 : 0 ≤ (1 - F.inside t) * F.length :=
      mul_nonneg (by linarith [hi.2, show F.inside t = F.inner (F.time t) from rfl]) this
    exact ⟨mul_nonneg hb.1 h2, (mul_le_of_le_one_left h2 hb.2).trans h1⟩
  rw [show F.base t + (a : ℂ) * F.shear t + (b : ℂ) * F.finger t -
      (F.curve 0 + ((b * ((1 - F.inside t) * F.length) : ℝ) : ℂ) * F.dir) =
      (F.base t - F.curve 0) + (a : ℂ) * F.shear t by simp [finger]; ring]
  refine (norm_add_le _ _).trans ?_
  have hρ := F.radius_pos
  have h1 := F.norm_base_sub_le h
  suffices ‖(a : ℂ) * F.shear t‖ ≤ 2 * F.radius by linarith
  by_cases h' : F.inside (-t) = 1
  · have h0 : F.inside t = 0 := by
      rcases F.eq_zero_or_eq_zero t with e | e
      · exact e.1
      · exact absurd e.1 (by rw [h']; norm_num)
    simp [shear, h0, h', hρ.le]
  have h2 := F.norm_base_sub_le h'
  have hc : |1 - F.inside t - F.inside (-t)| ≤ 1 := by
    rcases F.eq_zero_or_eq_zero t with e | e <;> rw [e.1] <;> rw [abs_le] <;> constructor <;>
      first
      | linarith [(F.inner_mem (F.time t)).1, (F.inner_mem (F.time (-t))).1,
          (F.inner_mem (F.time t)).2, (F.inner_mem (F.time (-t))).2,
          show F.inside t = F.inner (F.time t) from rfl,
          show F.inside (-t) = F.inner (F.time (-t)) from rfl]
  rw [shear, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha.1]
  refine (mul_le_of_le_one_left (by positivity) ha.2).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans ((norm_sub_le _ _).trans ?_))
  have hs : ‖((-(F.radius * Real.sin (2 * Real.pi * t)) : ℝ) : ℂ)‖ ≤ F.radius := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)
  have hd : ‖(F.base t - F.base (-t)) / 2‖ ≤ F.radius := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F.curve 0) _).trans
      (by rw [norm_sub_rev (F.curve 0)]; linarith)
  linarith

/-- The pushed shadow is bounded. -/
theorem norm_pushed_le (t : ℝ) :
    ‖F.pushed t‖ ≤ F.bound + F.length * ‖F.dir‖ + 3 * F.radius := by
  have hρ := F.radius_pos
  have hl := mul_nonneg F.length_nonneg (norm_nonneg F.dir)
  have h := F.two_phases_cases (a := 1) (b := 1) (by simp) (by simp) t
  simp only [Complex.ofReal_one, one_mul] at h
  rcases h with h | ⟨r, hr, h⟩
  · rw [pushed, h]
    linarith [show ‖F.base t‖ ≤ F.bound from F.norm_curve_le (F.time t)]
  · have h1 := norm_le_norm_add_norm_sub' (F.pushed t) (F.curve 0 + (r : ℂ) * F.dir)
    have h2 : ‖F.curve 0 + (r : ℂ) * F.dir‖ ≤ F.bound + F.length * ‖F.dir‖ :=
      (norm_add_le _ _).trans (add_le_add (F.norm_curve_le 0) (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
        exact mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)))
    rw [pushed] at h1 ⊢
    linarith [norm_sub_rev (F.base t + F.shear t + F.finger t) (F.curve 0 + (r : ℂ) * F.dir)]

/-- The pushed shadow is to the left of the centre and above it. -/
theorem pushed_lt (t : ℝ) :
    (F.pushed t).re + 1 < F.centre.re ∧ F.centre.im < (F.pushed t).im := by
  have h := F.norm_pushed_le t
  have h1 := abs_le.1 (Complex.abs_re_le_norm (F.pushed t))
  have h2 := abs_le.1 (Complex.abs_im_le_norm (F.pushed t))
  exact ⟨by linarith [F.centre_re], by linarith [F.centre_im]⟩

/-- **Where the moving points are**: in the finger or to the right of the shadow. -/
theorem shadow_cases (u t : ℝ) :
    F.shadow u t = F.base t ∨
      (∃ r ∈ Icc 0 F.length, ‖F.shadow u t - (F.curve 0 + (r : ℂ) * F.dir)‖ ≤ 3 * F.radius) ∨
      F.bound < (F.shadow u t).re := by
  have two : foldPhase 2 u = 0 → F.shadow u t = F.base t ∨
      ∃ r ∈ Icc 0 F.length, ‖F.shadow u t - (F.curve 0 + (r : ℂ) * F.dir)‖ ≤ 3 * F.radius := by
    intro h
    have := F.two_phases_cases (foldPhase_mem 0 u) (foldPhase_mem 1 u) t
    simpa [shadow, h] using this
  rcases foldPhase_cases u with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h0, h1⟩
  · exact (two h).imp_right .inl
  · exact (two h).imp_right .inl
  have hw : F.shadow u t =
      F.pushed t + (foldPhase 2 u : ℂ) * (F.folded t - F.pushed t) := by
    simp [shadow, pushed, h0, h1]
  by_cases ho : F.outside t = 1
  · have ho' : F.outside (-t) = 0 := by
      rcases F.eq_zero_or_eq_zero t with e | e
      · exact absurd e.2 (by rw [ho]; norm_num)
      · exact e.2
    rw [hw, show F.folded t = F.pushed t by simp [folded, ho, ho'], sub_self, mul_zero, add_zero]
    have := F.two_phases_cases (a := 1) (b := 1) (by simp) (by simp) t
    simp only [Complex.ofReal_one, one_mul] at this
    exact this.imp_right .inl
  refine .inr (.inr ?_)
  have hi : F.inside t = 0 := F.inside_eq_zero_of_outside ho
  obtain ⟨hpt, -⟩ := F.pushed_lt t
  obtain ⟨hpn, -⟩ := F.pushed_lt (-t)
  -- the pushed point is to the right of the shadow
  have hpush : F.bound < (F.pushed t).re := by
    have h := F.two_phases_cases (a := 1) (b := 0) (by simp) (by simp) t
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero] at h
    have hfin : (F.finger t).re = F.length := by simp [finger, hi, F.dir_re]
    have hb : (F.curve 0).re - 3 * F.radius ≤ (F.base t + F.shear t).re := by
      rcases h with h | ⟨r, hr, h⟩
      · rw [h]
        have := (abs_le.1 ((Complex.abs_re_le_norm _).trans
          (F.norm_base_sub_le (t := t) (by rw [hi]; norm_num)))).1
        simp only [Complex.sub_re] at this
        linarith [F.radius_pos]
      · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
        simp [F.dir_re] at this ⊢
        linarith [hr.1]
    have : (F.pushed t).re = (F.base t + F.shear t).re + (F.finger t).re := by simp [pushed]
    linarith [F.bound_lt]
  have hfold : F.bound < (F.folded t).re := by
    have ho2 := F.outer_mem (F.time t)
    have hon := F.outer_mem (F.time (-t))
    rw [F.folded_re]
    have hlt : F.outside t < 1 := lt_of_le_of_ne ho2.2 ho
    have hs := (Real.abs_sin_le_one (2 * Real.pi * t))
    rw [abs_le] at hs
    rcases F.eq_zero_or_eq_zero t with e | e <;> rw [e.2]
    · rw [show F.outside (-t) = F.outer (F.time (-t)) from rfl]
      have h1 := mul_nonneg hon.1
        (show (0 : ℝ) ≤ F.centre.re - (F.pushed (-t)).re by linarith)
      have h2 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hon.2)
      linarith [hon.1]
    · have h2 := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 hlt.le)
      have h1 := mul_le_mul_of_nonneg_left
        (show F.bound - F.centre.re ≤ (F.pushed t).re - F.centre.re by linarith)
        (show (0 : ℝ) ≤ F.outside t from ho2.1)
      have h3 := mul_pos (sub_pos.2 hlt) (show 0 < F.centre.re - 1 - F.bound by linarith)
      linarith
  rw [hw]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
  have := foldPhase_mem 2 u
  rcases eq_or_lt_of_le this.2 with h | h
  · rw [h]; linarith
  · linarith [mul_pos (sub_pos.2 h) (sub_pos.2 hpush),
      mul_nonneg this.1 (sub_nonneg.2 hfold.le)]

/-- The fold stays to the right of a vertical line. -/
theorem neg_le_re_shadow (u t : ℝ) : -(F.bound + 3 * F.radius) ≤ (F.shadow u t).re := by
  have hρ := F.radius_pos
  have hb0 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (F.norm_curve_le 0))).1
  have hbt := (abs_le.1 ((Complex.abs_re_le_norm _).trans (F.norm_curve_le (F.time t)))).1
  rcases F.shadow_cases u t with h | ⟨r, hr, h⟩ | h
  · rw [h, base]; linarith
  · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h)).1
    simp [F.dir_re] at this
    linarith [hr.1]
  · linarith [(abs_nonneg _).trans ((Complex.abs_re_le_norm _).trans (F.norm_curve_le 0))]

/-! ### Opposite points stay apart -/

/-- **Opposite parameters have different shadows throughout the fold.** -/
theorem shadow_ne_neg (u : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    F.shadow u t ≠ F.shadow u (-t) := by
  have htI : t ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self ht
  obtain ⟨htt, htn⟩ := F.time_mem htI
  have hlt : F.time (-t) < F.time t := F.strictMono_time (by linarith [ht.1])
  have hlt1 : F.time t < F.time (-t) + 1 := by
    rw [← F.time_add_one]; exact F.strictMono_time (by linarith [ht.2])
  have hs : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [Real.pi_pos, ht.2])
  have hn : F.inside (-t) = 0 ∧ F.outside (-t) = 0 := by
    have h' : |F.time (-t) - ((0 : ℤ) : ℝ)| ≤ F.gap := by
      rw [Int.cast_zero, sub_zero, abs_le]
      exact ⟨htn.1, htn.2.trans F.gap_pos.le⟩
    exact ⟨F.inner_eq_zero _ 0 (h'.trans F.gap_lt_width.le),
      F.outer_eq_zero _ 0 (h'.trans (by linarith [F.gap_lt_width]))⟩
  have hm := F.inner_mem (F.time t)
  have hsn : Real.sin (2 * Real.pi * -t) = -Real.sin (2 * Real.pi * t) := by
    rw [mul_neg, Real.sin_neg]
  set d := F.base t - F.base (-t) with hd
  set β := F.inside t with hβ
  replace hm : β ∈ Icc (0 : ℝ) 1 := hm
  set s := Real.sin (2 * Real.pi * t) with hsdef
  -- the difference during the first two phases
  have hdiff : ∀ a b : ℝ,
      (F.base t + (a : ℂ) * F.shear t + (b : ℂ) * F.finger t) -
        (F.base (-t) + (a : ℂ) * F.shear (-t) + (b : ℂ) * F.finger (-t)) =
      ((1 - a * (1 - β) : ℝ) : ℂ) * d + ((a * (1 - β) * (-(2 * F.radius * s)) : ℝ) : ℂ) -
        ((b * β * F.length : ℝ) : ℂ) * F.dir := fun a b => by
    simp only [shear, finger, hn.1, hsn, neg_neg, ← hβ, ← hsdef, hd]
    push_cast
    ring
  have hne : d ≠ 0 := sub_ne_zero.2 fun h =>
    F.ne_before _ htn (F.time t) ⟨hlt, hlt1⟩ h.symm
  have him : β ≠ 1 → d.im ≠ 0 := fun hβ1 h => by
    obtain ⟨k, hk⟩ := F.exists_window (t := t) hβ1
    have h1 : F.time t - k ∈ Icc (-(2 * F.width)) (2 * F.width) := abs_le.1 hk
    have h2 : F.time (-t) ∈ Icc (-(2 * F.width)) (2 * F.width) :=
      ⟨by linarith [htn.1, F.gap_lt_width, F.width_pos], by linarith [htn.2, F.width_pos]⟩
    have h3 := F.injOn_im h1 h2 (by
      have := F.periodic_curve.sub_int_mul_eq (x := F.time t) k
      rw [mul_one] at this
      simp only [hd, Complex.sub_im, base] at h
      simp only [this]
      linarith)
    have h4 : ((k : ℤ) : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h5 : (0 : ℤ) < k := by exact_mod_cast h4.1
    have h6 : k < (1 : ℤ) := by exact_mod_cast h4.2
    omega
  have hre : β ≠ 0 → d.re < 0 := fun hβ0 => by
    have hout : ∀ k : ℤ, F.width < |F.time t - k| := fun k => not_le.1 fun hk =>
      hβ0 (F.inner_eq_zero _ k hk)
    have h0 := hout 0
    have h1 := hout 1
    rw [Int.cast_zero, sub_zero, abs_of_nonneg htt.1] at h0
    rw [Int.cast_one, abs_of_nonpos (by linarith [htt.2, F.gap_pos])] at h1
    have := F.re_lt_before _ htn _ (⟨h0.le, by linarith⟩ : F.time t ∈ Icc F.width (1 - F.width))
    simp only [hd, Complex.sub_re, base]
    linarith
  have hρ := F.radius_pos
  -- with the straightening finished the real part of the difference is negative
  have hneg : ∀ b ∈ Icc (0 : ℝ) 1,
      (((1 - 1 * (1 - β) : ℝ) : ℂ) * d + ((1 * (1 - β) * (-(2 * F.radius * s)) : ℝ) : ℂ) -
        ((b * β * F.length : ℝ) : ℂ) * F.dir).re < 0 := fun b hb => by
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, F.dir_re,
      one_mul, sub_sub_cancel, mul_one]
    have hb0 : 0 ≤ b * β * F.length :=
      mul_nonneg (mul_nonneg hb.1 hm.1) F.length_nonneg
    by_cases h0 : β = 0
    · rw [h0]
      nlinarith [mul_pos hρ hs]
    · have hβpos : 0 < β := lt_of_le_of_ne hm.1 (Ne.symm h0)
      nlinarith [mul_pos hρ hs, mul_neg_of_pos_of_neg hβpos (hre h0), hm.2]
  have hd2 : ∀ a b : ℝ, foldPhase 2 u = 0 → foldPhase 0 u = a → foldPhase 1 u = b →
      F.shadow u t - F.shadow u (-t) =
        ((1 - a * (1 - β) : ℝ) : ℂ) * d + ((a * (1 - β) * (-(2 * F.radius * s)) : ℝ) : ℂ) -
          ((b * β * F.length : ℝ) : ℂ) * F.dir := fun a b h2 h0 h1 => by
    rw [← hdiff a b]
    simp [shadow, h0, h1, h2]
  rw [← sub_ne_zero]
  rcases foldPhase_cases u with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · rw [hd2 (foldPhase 0 u) 0 h2 rfl h1, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul,
      sub_zero]
    have ha := foldPhase_mem 0 u
    set w := foldPhase 0 u * (1 - β) with hw
    have hwI : w ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 (sub_nonneg.2 hm.2),
      (mul_le_of_le_one_left (sub_nonneg.2 hm.2) ha.2).trans (by linarith [hm.1])⟩
    by_cases hw0 : w = 0
    · simp [hw0, hne]
    have h := segment_ne_zero_of_real (r := -(2 * F.radius * s))
      (.inl (him fun h => hw0 (by rw [hw, h, sub_self, mul_zero]))) (by nlinarith [mul_pos hρ hs])
      hwI
    simpa [Complex.real_smul] using h
  · rw [hd2 1 (foldPhase 1 u) h2 h0 rfl]
    exact fun h => by
      have := hneg _ (foldPhase_mem 1 u)
      rw [h] at this
      simp at this
  · have hp : (F.pushed t - F.pushed (-t)).re < 0 := by
      have h := hdiff 1 1
      simp only [Complex.ofReal_one, one_mul] at h
      rw [show F.pushed t - F.pushed (-t) = _ from h]
      simpa using hneg 1 (by simp)
    have hf : (F.folded t - F.folded (-t)).re < 0 := by
      simp only [folded, hn.2, hsn, neg_neg, ← hsdef]
      simp
      obtain ⟨hpt, -⟩ := F.pushed_lt t
      have ho := F.outer_mem (F.time t)
      rw [show F.outside t = F.outer (F.time t) from rfl]
      by_cases h : F.outer (F.time t) = 1
      · rw [h]; nlinarith
      · nlinarith [mul_pos (sub_pos.2 (lt_of_le_of_ne ho.2 h)) hs, ho.1]
    have h := segment_ne_zero_of_re_neg hp hf (foldPhase_mem 2 u)
    have e : F.shadow u t - F.shadow u (-t) =
        (1 - foldPhase 2 u) • (F.pushed t - F.pushed (-t)) +
          foldPhase 2 u • (F.folded t - F.folded (-t)) := by
      simp only [shadow, pushed, h0, h1, Complex.real_smul, Complex.ofReal_one, one_mul,
        Complex.ofReal_sub]
      ring
    rwa [e]

/-- Near a fixed parameter the cut-offs vanish. -/
theorem eventually_cutoffs_eq_zero {t₀ : ℝ} {k : ℤ} (h : |F.time t₀ - k| ≤ F.gap) :
    ∀ᶠ t in 𝓝 t₀, F.inside t = 0 ∧ F.outside t = 0 := by
  have hc : ContinuousAt (fun t => |F.time t - k|) t₀ :=
    ((F.contDiff_time.continuous.sub continuous_const).abs).continuousAt
  filter_upwards [hc.eventually_lt_const (show |F.time t₀ - k| < (F.gap + F.width) / 2 by
    linarith [F.gap_lt_width])] with t ht
  exact ⟨F.inner_eq_zero _ k (by linarith [F.gap_lt_width]), F.outer_eq_zero _ k ht.le⟩

/-- The velocity at the two fixed parameters. -/
theorem deriv_shadow_fixed {t₀ : ℝ} {k k' : ℤ} (hk : |F.time t₀ - k| ≤ F.gap)
    (hk' : |F.time (-t₀) - k'| ≤ F.gap) (hd : deriv F.base (-t₀) = deriv F.base t₀) (u : ℝ) :
    deriv (F.shadow u) t₀ = ((1 - foldPhase 0 u : ℝ) : ℂ) * deriv F.base t₀ +
      (((foldPhase 0 u - foldPhase 2 u) *
          (-(2 * Real.pi * F.radius * Real.cos (2 * Real.pi * t₀))) : ℝ) : ℂ) +
      ((foldPhase 2 u * (2 * Real.pi * Real.cos (2 * Real.pi * t₀)) : ℝ) : ℂ) * (-1 + I) := by
  set m : ℝ → ℂ := fun t => (F.base t + F.base (-t)) / 2 with hm
  set p : ℝ → ℂ := fun t =>
    ((-(F.radius * Real.sin (2 * Real.pi * t)) : ℝ) : ℂ) with hp
  set a := foldPhase 0 u
  set b := foldPhase 1 u
  set e := foldPhase 2 u
  have hev : F.shadow u =ᶠ[𝓝 t₀] fun t => F.base t + (a : ℂ) * (m t + p t - F.base t) +
      (b : ℂ) * ((F.length : ℂ) * F.dir) + (e : ℂ) * (F.centre +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * (-1 + I) -
        (m t + p t + (F.length : ℂ) * F.dir)) := by
    filter_upwards [F.eventually_cutoffs_eq_zero hk,
      (continuous_neg.tendsto t₀).eventually (F.eventually_cutoffs_eq_zero hk')] with t h h'
    simp only [shadow, folded, pushed, shear, finger, h.1, h.2, h'.1, h'.2, hm, hp]
    push_cast
    ring
  have hb0 : HasDerivAt F.base (deriv F.base t₀) t₀ :=
    (F.contDiff_base.differentiable (by simp) _).hasDerivAt
  have hb1 : HasDerivAt (fun t => F.base (-t)) (-deriv F.base t₀) t₀ := by
    have h := HasDerivAt.scomp t₀ ((F.contDiff_base.differentiable (by simp) (-t₀)).hasDerivAt)
      (hasDerivAt_neg t₀)
    simpa [hd, Function.comp_def] using h
  have hm' : HasDerivAt m 0 t₀ := by
    simpa using (hb0.fun_add hb1).div_const 2
  have hsin : HasDerivAt (fun t => Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t₀) * (2 * Real.pi)) t₀ := by
    simpa using ((hasDerivAt_id t₀).const_mul (2 * Real.pi)).sin
  have hp' := (hsin.const_mul F.radius).fun_neg.ofReal_comp
  have hmp := hm'.fun_add hp'
  have h := ((hb0.fun_add ((hmp.fun_sub hb0).const_mul (a : ℂ))).add_const
    ((b : ℂ) * ((F.length : ℂ) * F.dir))).fun_add
    ((((hsin.ofReal_comp.mul_const (-1 + I)).const_add F.centre).fun_sub
      (hmp.add_const ((F.length : ℂ) * F.dir))).const_mul (e : ℂ))
  rw [hev.deriv_eq, (show HasDerivAt _ _ t₀ from h).deriv]
  push_cast
  ring

/-- The velocity of the shadow in the new parameter is not horizontal at the fixed parameters. -/
theorem im_deriv_base_ne_zero {t : ℝ} {k : ℤ} (h : |F.time t - k| ≤ F.gap) :
    (deriv F.base t).im ≠ 0 := by
  have hd : deriv F.base t = deriv F.time t • deriv F.curve (F.time t) :=
    (((F.contDiff_curve.differentiable (by simp) _).hasDerivAt).scomp t
      (F.contDiff_time.differentiable (by simp) t).hasDerivAt).deriv
  rw [hd, show F.time t = (F.time t - k) + (k : ℤ) * (1 : ℝ) by ring,
    (periodic_deriv F.periodic_curve).int_mul, Complex.real_smul, Complex.im_ofReal_mul]
  exact mul_ne_zero (F.deriv_time_pos t).ne' (F.deriv_im_ne_zero _ h)

/-- The curve is regular at the top throughout the fold. -/
theorem deriv_shadow_zero_ne_zero (u : ℝ) : deriv (F.shadow u) 0 ≠ 0 := by
  have hk : |F.time 0 - ((0 : ℤ) : ℝ)| ≤ F.gap := by simp [F.time_zero, F.gap_pos.le]
  rw [F.deriv_shadow_fixed hk (by rwa [neg_zero]) (by rw [neg_zero]) u, mul_zero, Real.cos_zero]
  rcases foldPhase_cases u with ⟨-, h2⟩ | ⟨h0, h2⟩ | ⟨h0, -⟩
  · have h := segment_ne_zero_of_real (r := -(2 * Real.pi * F.radius))
      (.inl (F.im_deriv_base_ne_zero hk)) (by nlinarith [Real.pi_pos, F.radius_pos])
      (foldPhase_mem 0 u)
    simpa [h2, Complex.real_smul] using h
  · simpa [h0, h2, Real.pi_pos.ne'] using F.radius_pos.ne'
  · have h := segment_ne_zero_of_re_neg (d := ((-(2 * Real.pi * F.radius) : ℝ) : ℂ))
      (d' := ((2 * Real.pi : ℝ) : ℂ) * (-1 + I)) (by simp; have := F.radius_pos; positivity)
      (by simp; positivity) (foldPhase_mem 2 u)
    simp [h0, Complex.real_smul] at h ⊢
    convert h using 1
    ring_nf

/-- The curve is regular at the bottom throughout the fold. -/
theorem deriv_shadow_half_ne_zero (u : ℝ) : deriv (F.shadow u) (1 / 2) ≠ 0 := by
  have hk : |F.time (1 / 2) - ((1 : ℤ) : ℝ)| ≤ F.gap := by
    rw [F.time_half, Int.cast_one, sub_sub_cancel_left, abs_neg, abs_of_pos F.gap_pos]
  have hk' : |F.time (-(1 / 2)) - ((0 : ℤ) : ℝ)| ≤ F.gap := by
    rw [Int.cast_zero, sub_zero, show -(1 / 2 : ℝ) = 1 / 2 + ((-1 : ℤ) : ℝ) by norm_num,
      F.time_add_int, F.time_half, Int.cast_neg, Int.cast_one, abs_le]
    constructor <;> linarith [F.gap_pos]
  have hd : deriv F.base (-(1 / 2)) = deriv F.base (1 / 2) := by
    rw [← periodic_deriv F.periodic_base (-(1 / 2))]
    norm_num
  rw [F.deriv_shadow_fixed hk hk' hd u, show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Real.cos_pi]
  rcases foldPhase_cases u with ⟨-, h2⟩ | ⟨h0, h2⟩ | ⟨h0, -⟩
  · have h := segment_ne_zero_of_im (u := foldPhase 0 u) (r := 2 * Real.pi * F.radius)
      (F.im_deriv_base_ne_zero hk) (by have := F.radius_pos; positivity)
    simpa [h2, Complex.real_smul] using h
  · simpa [h0, h2, Real.pi_pos.ne'] using F.radius_pos.ne'
  · have h := segment_ne_zero_of_re_pos (d := ((2 * Real.pi * F.radius : ℝ) : ℂ))
      (d' := ((2 * Real.pi : ℝ) : ℂ) * (1 - I))
      (by simp; have := F.radius_pos; positivity) (by simp; positivity) (foldPhase_mem 2 u)
    simp [h0, Complex.real_smul] at h ⊢
    convert h using 1
    ring_nf

/-! ### The last stage -/

/-- The last stage is symmetric about the centre. -/
theorem shadow_one_neg (t : ℝ) : F.shadow 1 (-t) = 2 * F.centre - F.shadow 1 t := by
  simp only [shadow_one, folded, neg_neg, mul_neg (2 * Real.pi), Real.sin_neg]
  push_cast
  ring

/-- The half between the fixed parameters ends up to the left of the centre and above it. -/
theorem shadow_one_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    (F.shadow 1 t).re < F.centre.re ∧ F.centre.im < (F.shadow 1 t).im := by
  have hs : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith [Real.pi_pos, ht.2])
  have hn : F.outside (-t) = 0 := by
    refine F.outer_eq_zero _ 0 ?_
    have h := (F.time_mem (Ioo_subset_Icc_self ht)).2
    rw [Int.cast_zero, sub_zero, abs_le]
    constructor <;> linarith [h.1, h.2, F.gap_pos, F.gap_lt_width]
  obtain ⟨h1, h2⟩ := F.pushed_lt t
  have ho := F.outer_mem (F.time t)
  rw [shadow_one, F.folded_re, F.folded_im, hn, show F.outside t = F.outer (F.time t) from rfl]
  by_cases h : F.outer (F.time t) = 1
  · rw [h]; constructor <;> linarith
  · have := mul_pos (sub_pos.2 (lt_of_le_of_ne ho.2 h)) hs
    constructor <;> nlinarith [ho.1]

end FoldSetting

end BranchedCover

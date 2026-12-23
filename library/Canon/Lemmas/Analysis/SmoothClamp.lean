/-
Smooth increasing maps of the real line into a bounded interval that are the identity on a
smaller interval.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Smooth clamps of the line

A chart of a manifold that is defined on a box is turned into a chart defined on the whole
coordinate space by a map of the line into an open interval which is the identity on a smaller
interval and has positive derivative everywhere.  This file constructs such maps.

## Main results

* `SmoothReparam.exists_clamp_above`: for `a < b` a smooth function with positive derivative
  which is the identity on `(-∞, a]` and takes all its values below `b`.
* `SmoothReparam.exists_clamp`: for `0 < a < b` a smooth function with positive derivative which
  is the identity on `[-a, a]` and takes all its values in `(-b, b)`.
* `SmoothReparam.exists_eq_near_zero_eq_linear`: a smooth function `h` with `h 0 = 0`, `h' 0 > 0`
  agrees near `0` with a smooth function with positive derivative that is linear where `1 ≤ |x|`.
-/

open scoped ContDiff

namespace SmoothReparam

/-- For `a < b` there is a smooth function on the line with positive derivative which is the
identity on `(-∞, a]` and whose values are all smaller than `b`: beyond `(a + b) / 2` it is a
multiple of the arc tangent plus a constant. -/
theorem exists_clamp_above {a b : ℝ} (hab : a < b) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, 0 < deriv s u) ∧ (∀ u, u ≤ a → s u = u) ∧
      ∀ u, s u < b := by
  set m : ℝ := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  set ε : ℝ := (b - a) / (2 * Real.pi) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hεpi : ε * Real.pi = (b - a) / 2 := by
    rw [hε]; field_simp
  set g : ℝ → ℝ := fun u => m + ε * (Real.pi / 2 + Real.arctan u) with hg
  have hgm : ∀ u, m < g u := by
    intro u
    have h1 := Real.neg_pi_div_two_lt_arctan u
    have h2 : 0 < ε * (Real.pi / 2 + Real.arctan u) := mul_pos hεpos (by linarith)
    rw [hg]; linarith
  have hgb : ∀ u, g u < b := by
    intro u
    have h1 := Real.arctan_lt_pi_div_two u
    have h2 : ε * (Real.pi / 2 + Real.arctan u) < ε * Real.pi :=
      mul_lt_mul_of_pos_left (by linarith) hεpos
    rw [hg]; simp only; rw [hm]; linarith
  have hgd : ∀ u, HasDerivAt g (ε * (1 / (1 + u ^ 2))) u := by
    intro u
    have h1 : HasDerivAt (fun u => Real.pi / 2 + Real.arctan u) (1 / (1 + u ^ 2)) u :=
      (Real.hasDerivAt_arctan u).const_add _
    exact (h1.const_mul ε).const_add m
  set χ : ℝ → ℝ := step a m with hχ
  refine ⟨fun u => u + χ u * (g u - u), ?_, ?_, ?_, ?_⟩
  · have e1 : ContDiff ℝ ∞ χ := contDiff_step _ _
    have e2 : ContDiff ℝ ∞ g :=
      contDiff_const.add (contDiff_const.mul (contDiff_const.add Real.contDiff_arctan))
    exact contDiff_id.add (e1.mul (e2.sub contDiff_id))
  · intro u
    have hd : HasDerivAt (fun u => u + χ u * (g u - u))
        (1 + (deriv χ u * (g u - u) + χ u * (ε * (1 / (1 + u ^ 2)) - 1))) u :=
      (hasDerivAt_id u).add ((hasDerivAt_step a m u).mul ((hgd u).sub (hasDerivAt_id u)))
    rw [hd.deriv]
    have b1 : 0 ≤ deriv χ u * (g u - u) := by
      rcases le_or_gt u a with hu | hu
      · rw [hχ, deriv_step_of_le ham hu]; simp
      rcases le_or_gt m u with hu' | hu'
      · rw [hχ, deriv_step_of_ge ham hu']; simp
      · exact mul_nonneg (deriv_step_nonneg ham u) (by have := hgm u; linarith)
    have c0 : 0 ≤ χ u := step_nonneg _ _ _
    have c1 : χ u ≤ 1 := step_le_one _ _ _
    have hpos : 0 < ε * (1 / (1 + u ^ 2)) := mul_pos hεpos (by positivity)
    have key : 0 < (1 - χ u) * 1 + χ u * (ε * (1 / (1 + u ^ 2))) := by
      rcases eq_or_lt_of_le c1 with e | e
      · rw [e]; simpa using hpos
      · have h1 : 0 < (1 - χ u) * 1 := by linarith
        have h2 : 0 ≤ χ u * (ε * (1 / (1 + u ^ 2))) := mul_nonneg c0 hpos.le
        linarith
    linarith
  · intro u hu
    simp only [hχ]
    rw [step_of_le ham hu]
    ring
  · intro u
    have c0 : 0 ≤ χ u := step_nonneg _ _ _
    have c1 : χ u ≤ 1 := step_le_one _ _ _
    rcases le_or_gt u m with hu | hu
    · have h1 : u + χ u * (g u - u) = (1 - χ u) * u + χ u * g u := by ring
      have h2 : (1 - χ u) * u ≤ (1 - χ u) * m := mul_le_mul_of_nonneg_left hu (by linarith)
      have h3 : χ u * g u ≤ χ u * b := mul_le_mul_of_nonneg_left (hgb u).le c0
      show u + χ u * (g u - u) < b
      rw [h1]
      rcases eq_or_lt_of_le c1 with e | e
      · rw [e]
        have := hgb u
        linarith
      · have h4 : (1 - χ u) * m < (1 - χ u) * b := mul_lt_mul_of_pos_left hmb (by linarith)
        linarith
    · show u + χ u * (g u - u) < b
      simp only [hχ]
      rw [step_of_ge ham hu.le]
      have := hgb u
      linarith

/-- A **smooth clamp**: for `0 < a < b` there is a smooth function on the line with positive
derivative which is the identity on `[-a, a]` and takes all its values in the open interval
`(-b, b)`. -/
theorem exists_clamp {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ u, 0 < deriv s u) ∧ (∀ u, |u| ≤ a → s u = u) ∧
      ∀ u, |s u| < b := by
  obtain ⟨p, hp, hpd, hpid, hpb⟩ := exists_clamp_above hab
  have hpdiff : ∀ u, HasDerivAt p (deriv p u) u := fun u =>
    ((hp.differentiable (by simp)) u).hasDerivAt
  have hpmono : StrictMono p := strictMono_of_deriv_pos hpd
  -- the mirror image of `p` is the identity on `[-a, ∞)` and stays above `-b`
  set q : ℝ → ℝ := fun u => -p (-u) with hq
  have hqd : ∀ u, HasDerivAt q (deriv p (-u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -u) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun u : ℝ => p (-u)) (deriv p (-u) * -1) u :=
      (hpdiff (-u)).comp u h1
    have h3 : HasDerivAt (fun u : ℝ => -p (-u)) (-(deriv p (-u) * -1)) u := h2.neg
    convert h3 using 1
    ring
  have hqid : ∀ u, -a ≤ u → q u = u := by
    intro u hu
    rw [hq]; simp only
    rw [hpid (-u) (by linarith)]
    ring
  have hqb : ∀ u, -b < q u := by
    intro u
    have := hpb (-u)
    rw [hq]; simp only; linarith
  refine ⟨fun u => p (q u), ?_, ?_, ?_, ?_⟩
  · have e1 : ContDiff ℝ ∞ q := (hp.comp contDiff_neg).neg
    exact hp.comp e1
  · intro u
    have hd : HasDerivAt (fun u => p (q u)) (deriv p (q u) * deriv p (-u)) u :=
      (hpdiff (q u)).comp u (hqd u)
    rw [hd.deriv]
    exact mul_pos (hpd _) (hpd _)
  · intro u hu
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    show p (q u) = u
    rw [hqid u h1, hpid u h2]
  · intro u
    rw [abs_lt]
    refine ⟨?_, hpb _⟩
    show -b < p (q u)
    rcases le_or_gt (q u) a with h | h
    · rw [hpid _ h]; exact hqb u
    · have h1 : p a < p (q u) := hpmono h
      rw [hpid a le_rfl] at h1
      linarith

/-- **A germ of an increasing function, made linear far out.**  A smooth function `h` on the
line with `h 0 = 0` and `h' 0 > 0` agrees near `0` with a smooth function `k` with positive
derivative everywhere which is the linear function `x ↦ C * x` where `1 ≤ |x|`; here `C` is any
number with `2 * h' 0 ≤ C`. -/
theorem exists_eq_near_zero_eq_linear {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : 0 < deriv h 0) {C : ℝ} (hC : 2 * deriv h 0 ≤ C) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ x, 0 < deriv k x) ∧ (∃ δ > 0, ∀ x, |x| ≤ δ → k x = h x) ∧
      ∀ x, 1 ≤ |x| → k x = C * x := by
  set c : ℝ := deriv h 0 with hc
  have hCpos : 0 < C := by linarith
  have hdiff : ∀ x, HasDerivAt h (deriv h x) x := fun x =>
    ((hh.differentiable (by simp)) x).hasDerivAt
  -- near `0` the derivative of `h` is positive and `h x` is between `0` and `2 * c * x`
  have hev1 : ∀ᶠ x in nhds (0 : ℝ), 0 < deriv h x :=
    (hh.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hd)
  have hev2 : ∀ᶠ x in nhds (0 : ℝ), |h x - c * x| ≤ c * |x| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 (hdiff 0)).bound hd
    filter_upwards [h1] with x hx
    simp only [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hx
    rw [mul_comm c x]
    exact hx
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  have hnear : ∀ x, |x| < δ₀ → 0 < deriv h x ∧ |h x - c * x| ≤ c * |x| := by
    intro x hx
    exact hball (by simpa [Real.dist_eq] using hx)
  set δ : ℝ := min δ₀ 1 / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 3 * δ ≤ δ₀ := by
    have := min_le_left δ₀ 1
    rw [hδ]; linarith
  have hδ2 : 3 * δ ≤ 1 := by
    have := min_le_right δ₀ 1
    rw [hδ]; linarith
  have h12 : δ < 2 * δ := by linarith
  set χ : ℝ → ℝ := step δ (2 * δ) with hχ
  have hχd : ∀ x, HasDerivAt χ (deriv χ x) x := fun x => hasDerivAt_step _ _ _
  have hχneg : ∀ x, HasDerivAt (fun x => χ (-x)) (-deriv χ (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun x : ℝ => χ (-x)) (deriv χ (-x) * -1) x := (hχd (-x)).comp x h1
    convert h2 using 1
    ring
  refine ⟨fun x => h x + (χ x + χ (-x)) * (C * x - h x), ?_, ?_, ⟨δ, hδpos, ?_⟩, ?_⟩
  · have e1 : ContDiff ℝ ∞ χ := contDiff_step _ _
    have e2 : ContDiff ℝ ∞ fun x : ℝ => χ (-x) := e1.comp contDiff_neg
    exact hh.add ((e1.add e2).mul ((contDiff_const.mul contDiff_id).sub hh))
  · intro x
    have hlin : HasDerivAt (fun x : ℝ => C * x) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    have hd' : HasDerivAt (fun x => h x + (χ x + χ (-x)) * (C * x - h x))
        (deriv h x + ((deriv χ x + -deriv χ (-x)) * (C * x - h x) +
          (χ x + χ (-x)) * (C - deriv h x))) x :=
      (hdiff x).add (((hχd x).add (hχneg x)).mul (hlin.sub (hdiff x)))
    rw [hd'.deriv]
    rcases le_or_gt x (-(2 * δ)) with hx1 | hx1
    · -- far left: the function is linear
      have e1 : χ x = 0 := step_of_le h12 (by linarith)
      have e2 : χ (-x) = 1 := step_of_ge h12 (by linarith)
      have e3 : deriv χ x = 0 := deriv_step_of_le h12 (by linarith)
      have e4 : deriv χ (-x) = 0 := deriv_step_of_ge h12 (by linarith)
      rw [e1, e2, e3, e4]
      simpa using hCpos
    rcases lt_or_ge x (-δ) with hx2 | hx2
    · -- left transition
      have e1 : χ x = 0 := step_of_le h12 (by linarith)
      have e3 : deriv χ x = 0 := deriv_step_of_le h12 (by linarith)
      obtain ⟨hp, hb⟩ := hnear x (by rw [abs_lt]; constructor <;> linarith)
      have hb' : c * x - c * |x| ≤ h x := by
        have := (abs_le.1 hb).1
        linarith
      have habs : |x| = -x := abs_of_neg (by linarith)
      have hle : C * x - h x ≤ 0 := by
        have h3 : C * x ≤ 2 * c * x := by nlinarith
        rw [habs] at hb'
        linarith
      have hs : 0 ≤ deriv χ (-x) := deriv_step_nonneg h12 _
      have c0 : 0 ≤ χ (-x) := step_nonneg _ _ _
      have c1 : χ (-x) ≤ 1 := step_le_one _ _ _
      rw [e1, e3]
      have t1 : 0 ≤ -deriv χ (-x) * (C * x - h x) := by nlinarith
      have t2 : 0 < (1 - χ (-x)) * deriv h x + χ (-x) * C := by
        rcases eq_or_lt_of_le c1 with e | e
        · rw [e]; simpa using hCpos
        · have : 0 < (1 - χ (-x)) * deriv h x := mul_pos (by linarith) hp
          have : 0 ≤ χ (-x) * C := mul_nonneg c0 hCpos.le
          linarith
      linarith
    rcases le_or_gt x δ with hx3 | hx3
    · -- the middle: the function is `h`
      have e1 : χ x = 0 := step_of_le h12 hx3
      have e2 : χ (-x) = 0 := step_of_le h12 (by linarith)
      have e3 : deriv χ x = 0 := deriv_step_of_le h12 hx3
      have e4 : deriv χ (-x) = 0 := deriv_step_of_le h12 (by linarith)
      rw [e1, e2, e3, e4]
      simpa using (hnear x (by rw [abs_lt]; constructor <;> linarith)).1
    rcases lt_or_ge x (2 * δ) with hx4 | hx4
    · -- right transition
      have e2 : χ (-x) = 0 := step_of_le h12 (by linarith)
      have e4 : deriv χ (-x) = 0 := deriv_step_of_le h12 (by linarith)
      obtain ⟨hp, hb⟩ := hnear x (by rw [abs_lt]; constructor <;> linarith)
      have habs : |x| = x := abs_of_pos (by linarith)
      have hge : 0 ≤ C * x - h x := by
        have h3 : 2 * c * x ≤ C * x := by nlinarith
        have := (abs_le.1 hb).2
        rw [habs] at this
        linarith
      have hs : 0 ≤ deriv χ x := deriv_step_nonneg h12 _
      have c0 : 0 ≤ χ x := step_nonneg _ _ _
      have c1 : χ x ≤ 1 := step_le_one _ _ _
      rw [e2, e4]
      have t1 : 0 ≤ deriv χ x * (C * x - h x) := mul_nonneg hs hge
      have t2 : 0 < (1 - χ x) * deriv h x + χ x * C := by
        rcases eq_or_lt_of_le c1 with e | e
        · rw [e]; simpa using hCpos
        · have : 0 < (1 - χ x) * deriv h x := mul_pos (by linarith) hp
          have : 0 ≤ χ x * C := mul_nonneg c0 hCpos.le
          linarith
      linarith
    · -- far right: the function is linear
      have e1 : χ x = 1 := step_of_ge h12 hx4
      have e2 : χ (-x) = 0 := step_of_le h12 (by linarith)
      have e3 : deriv χ x = 0 := deriv_step_of_ge h12 hx4
      have e4 : deriv χ (-x) = 0 := deriv_step_of_le h12 (by linarith)
      rw [e1, e2, e3, e4]
      simpa using hCpos
  · intro x hx
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have e1 : χ x = 0 := step_of_le h12 hx2
    have e2 : χ (-x) = 0 := step_of_le h12 (by linarith)
    show h x + (χ x + χ (-x)) * (C * x - h x) = h x
    rw [e1, e2]
    ring
  · intro x hx
    show h x + (χ x + χ (-x)) * (C * x - h x) = C * x
    rcases le_abs'.1 hx with hx1 | hx1
    · have e1 : χ x = 0 := step_of_le h12 (by linarith)
      have e2 : χ (-x) = 1 := step_of_ge h12 (by linarith)
      rw [e1, e2]
      ring
    · have e1 : χ x = 1 := step_of_ge h12 (by linarith)
      have e2 : χ (-x) = 0 := step_of_le h12 (by linarith)
      rw [e1, e2]
      ring

end SmoothReparam

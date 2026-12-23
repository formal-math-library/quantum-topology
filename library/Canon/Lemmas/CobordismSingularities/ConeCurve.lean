import Canon.CobordismSingularities.ConeModel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The curve of a cone

A cone is drawn in the plane of its radial coordinate and of one time coordinate along the curve
`s ↦ (coneRadial s, 1/2 + coneRise s)`.  It starts at the vertex with the time standing still,
`coneRise s = 0` for `|s| ≤ 1`, and from `5/4` on the radial coordinate stands still at `1` while
the time rises, `coneRise s = s - 1`.  The sum of the two coordinates is always `s`, so the
parameter of the curve has unit speed for the sum of the two speeds.  The curve is continued to
negative parameters by point symmetry; the two branches of the double of a cone are
`s ↦ (± coneRadial s, 1/2 + coneRise s)` for `s ≥ 0`.
-/

open scoped ContDiff

namespace CobordismSingularities

open Real

/-- The two coordinates of the curve add up to the parameter. -/
theorem coneRadial_add_coneRise (s : ℝ) : coneRadial s + coneRise s = s := sub_add_cancel s _

/-- The rise is an odd function. -/
theorem coneRise_neg (s : ℝ) : coneRise (-s) = -coneRise s := by
  unfold coneRise
  rw [show 4 * (-s - 1) = -(4 * (s + 1)) by ring, show -(4 * (-s + 1)) = 4 * (s - 1) by ring]
  ring

/-- The rise is smooth. -/
theorem contDiff_coneRise : ContDiff ℝ ∞ coneRise :=
  ((contDiff_id.sub contDiff_const).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))).add
  ((contDiff_id.add contDiff_const).mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const)).neg))

/-- The rise vanishes near the vertex. -/
theorem coneRise_eq_zero {s : ℝ} (h : |s| ≤ 1) : coneRise s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [coneRise, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- For positive parameters only the first summand of the rise is left. -/
theorem coneRise_of_neg_one_le {s : ℝ} (h : -1 ≤ s) :
    coneRise s = (s - 1) * smoothTransition (4 * (s - 1)) := by
  rw [coneRise, smoothTransition.zero_of_nonpos (x := -(4 * (s + 1))) (by linarith)]
  ring

/-- From `5/4` on the rise is `s - 1`. -/
theorem coneRise_of_le {s : ℝ} (h : 5 / 4 ≤ s) : coneRise s = s - 1 := by
  rw [coneRise_of_neg_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The rise is not negative at non-negative parameters. -/
theorem coneRise_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ coneRise s := by
  rcases le_or_gt s 1 with h1 | h1
  · rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, h1⟩)]
  · rw [coneRise_of_neg_one_le (by linarith)]
    exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

/-- The rise lies below `s - 1` at parameters from `1` on. -/
theorem coneRise_le_sub_one {s : ℝ} (h : 1 ≤ s) : coneRise s ≤ s - 1 := by
  rw [coneRise_of_neg_one_le (by linarith)]
  exact mul_le_of_le_one_right (by linarith) (smoothTransition.le_one _)

/-- The radial coordinate is positive at positive parameters. -/
theorem coneRadial_pos {s : ℝ} (h : 0 < s) : 0 < coneRadial s := by
  unfold coneRadial
  rcases le_or_gt s 1 with h1 | h1
  · rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, h1⟩)]
    linarith
  · linarith [coneRise_le_sub_one h1.le]

/-- The radial coordinate is the parameter near the vertex. -/
theorem coneRadial_eq_self {s : ℝ} (h : |s| ≤ 1) : coneRadial s = s := by
  rw [coneRadial, coneRise_eq_zero h, sub_zero]

/-- The radial coordinate is `1` from `5/4` on. -/
theorem coneRadial_of_le {s : ℝ} (h : 5 / 4 ≤ s) : coneRadial s = 1 := by
  rw [coneRadial, coneRise_of_le h]
  ring

/-- A point of the curve with radial coordinate below `1` is near the vertex. -/
theorem lt_one_of_coneRadial_lt_one {s : ℝ} (h : coneRadial s < 1) : s < 1 := by
  by_contra hs
  rw [not_lt] at hs
  have := coneRise_le_sub_one hs
  unfold coneRadial at h
  linarith

/-- The radial coordinate is an odd function. -/
theorem coneRadial_neg (s : ℝ) : coneRadial (-s) = -coneRadial s := by
  rw [coneRadial, coneRadial, coneRise_neg]
  ring

/-- The radial coordinate is non-negative exactly at non-negative parameters. -/
theorem coneRadial_nonneg_iff {s : ℝ} : 0 ≤ coneRadial s ↔ 0 ≤ s := by
  constructor
  · intro h
    by_contra hs
    have := coneRadial_pos (show 0 < -s by linarith)
    rw [coneRadial_neg] at this
    linarith
  · intro h
    rcases h.eq_or_lt with rfl | h
    · simp [coneRadial_eq_self]
    · exact (coneRadial_pos h).le

/-- The radial coordinate stays within `[-5/4, 5/4]`. -/
theorem abs_coneRadial_le (s : ℝ) : |coneRadial s| ≤ 5 / 4 := by
  suffices ∀ t : ℝ, 0 ≤ t → |coneRadial t| ≤ 5 / 4 by
    rcases le_total 0 s with h | h
    · exact this s h
    · have := this (-s) (by linarith)
      rwa [coneRadial_neg, abs_neg] at this
  intro t ht
  rcases le_or_gt (5 / 4) t with h | h
  · rw [coneRadial_of_le h, abs_one]
    norm_num
  · rw [abs_of_nonneg (coneRadial_nonneg_iff.2 ht), coneRadial]
    linarith [coneRise_nonneg ht]

/-- A rise of at least `1/4` happens only from `5/4` on, where the radial coordinate is `1`. -/
theorem le_of_quarter_le_coneRise {s : ℝ} (h : 1 / 4 ≤ coneRise s) : 5 / 4 ≤ s := by
  rcases le_or_gt s 1 with h1 | h1
  · rcases le_or_gt (-1) s with h2 | h2
    · rw [coneRise_eq_zero (abs_le.2 ⟨h2, h1⟩)] at h
      linarith
    · have := coneRise_nonneg (show 0 ≤ -s by linarith)
      rw [coneRise_neg] at this
      linarith
  · linarith [coneRise_le_sub_one h1.le]

/-- A non-negative parameter has rise below `1/2` exactly when it is below `3/2`. -/
theorem coneRise_lt_half_iff {s : ℝ} (hs : 0 ≤ s) : coneRise s < 1 / 2 ↔ s < 3 / 2 := by
  constructor
  · intro h
    by_contra hs'
    rw [coneRise_of_le (by linarith)] at h
    linarith
  · intro h
    rcases le_or_gt s 1 with h1 | h1
    · rw [coneRise_eq_zero (abs_le.2 ⟨by linarith, h1⟩)]
      norm_num
    · linarith [coneRise_le_sub_one h1.le]

/-- The derivative of the rise is positive beyond `1`. -/
theorem deriv_coneRise_pos {s : ℝ} (h : 1 < s) : 0 < deriv coneRise s := by
  have hd : DifferentiableAt ℝ (fun t => smoothTransition (4 * (t - 1))) s :=
    ((smoothTransition.contDiff (n := 1)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).differentiable (by simp) s
  have h2 : 0 ≤ deriv (fun t => smoothTransition (4 * (t - 1))) s :=
    (smoothTransition.monotone.comp fun a b hab => by linarith).deriv_nonneg
  have heq : coneRise =ᶠ[nhds s] fun t => (t - 1) * smoothTransition (4 * (t - 1)) :=
    (Ioi_mem_nhds (show -1 < s by linarith) |> Filter.mem_of_superset) fun t ht =>
      coneRise_of_neg_one_le (le_of_lt ht)
  have hmul : HasDerivAt (fun t => (t - 1) * smoothTransition (4 * (t - 1)))
      (1 * smoothTransition (4 * (s - 1)) +
        (s - 1) * deriv (fun t => smoothTransition (4 * (t - 1))) s) s :=
    ((hasDerivAt_id s).sub_const 1).mul hd.hasDerivAt
  rw [heq.deriv_eq, hmul.deriv]
  have := smoothTransition.pos_of_pos (show 0 < 4 * (s - 1) by linarith)
  nlinarith

/-- The derivative of the rise is positive where the rise is not zero. -/
theorem deriv_coneRise_pos_of_ne_zero {s : ℝ} (h : coneRise s ≠ 0) : 0 < deriv coneRise s := by
  rcases le_or_gt |s| 1 with h1 | h1
  · exact absurd (coneRise_eq_zero h1) h
  · rcases lt_abs.1 h1 with h2 | h2
    · exact deriv_coneRise_pos h2
    · have h3 := deriv_coneRise_pos h2
      have h4 : deriv (fun t => coneRise (-t)) s = deriv (fun t => -coneRise t) s := by
        simp only [coneRise_neg]
      rw [deriv_comp_neg, deriv.fun_neg] at h4
      linarith

/-- The rise stands still near the vertex. -/
theorem deriv_coneRise_eq_zero {s : ℝ} (h : |s| < 1) : deriv coneRise s = 0 := by
  have : coneRise =ᶠ[nhds s] fun _ => 0 :=
    Filter.mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds h)
      fun t ht => coneRise_eq_zero (le_of_lt ht)
  rw [this.deriv_eq, deriv_const]

/-- The rise has speed one beyond `5/4`. -/
theorem deriv_coneRise_eq_one {s : ℝ} (h : 5 / 4 < s) : deriv coneRise s = 1 := by
  have : coneRise =ᶠ[nhds s] fun t => t - 1 :=
    Filter.mem_of_superset (Ioi_mem_nhds h) fun t ht => coneRise_of_le (le_of_lt ht)
  rw [this.deriv_eq, deriv_sub_const, deriv_id'']

end CobordismSingularities

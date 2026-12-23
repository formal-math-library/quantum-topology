/-
The conformal map of the closed quarter of the unit disc onto the closed disc with three marked
points.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-!
# The quarter disc is a triangular region

With `G = u²`, `N = 1 + G` and `D = 1 - G` the rational function
`i (N² - (1 + i) D²) / (N² - (1 - i) D²)` carries the closed quarter of the unit disc onto the
closed disc, conformally inside, with `0`, `i`, `1` going to `-i`, `-1`, `i`.  The three edges of
the quarter lie on arcs that are short extensions of them.

## Main results

* `FloerAnalysis.QuarterDisc.isTriangleRegion`: the region, with
  `FloerAnalysis.QuarterDisc.fromDisc_mem_arcs` for its edges.
-/

noncomputable section

namespace FloerAnalysis

namespace QuarterDisc

open Complex Metric Set Filter Topology
open scoped Manifold

/-- The closed quarter of the unit disc. -/
def quarter : Set ℂ := {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.re ∧ 0 ≤ u.im}

/-- An arc of the real axis about the segment from `0` to `1`. -/
def realArc : Set ℂ := {u | u.im = 0 ∧ -(1 / 4) < u.re ∧ u.re < 5 / 4}

/-- An arc of the imaginary axis about the segment from `0` to `i`. -/
def imagArc : Set ℂ := {u | u.re = 0 ∧ -(1 / 4) < u.im ∧ u.im < 5 / 4}

/-- An arc of the unit circle about the quarter from `1` to `i`. -/
def roundArc : Set ℂ := {u | ‖u‖ = 1 ∧ -(1 / 4) < u.re ∧ -(1 / 4) < u.im}

/-- The square of `1 + u²`. -/
def posSq (u : ℂ) : ℂ := (1 + u ^ 2) ^ 2

/-- The square of `1 - u²`. -/
def negSq (u : ℂ) : ℂ := (1 - u ^ 2) ^ 2

/-- The denominator of the conformal map. -/
def denom (u : ℂ) : ℂ := posSq u - (1 - I) * negSq u

/-- The conformal map of the quarter onto the disc. -/
def toDisc (u : ℂ) : ℂ := I * ((posSq u - (1 + I) * negSq u) / denom u)

theorem normSq_sq_le_one {u : ℂ} (hu : u ∈ quarter) : normSq (u ^ 2) ≤ 1 := by
  rw [normSq_eq_norm_sq, norm_pow, ← pow_mul]
  exact pow_le_one₀ (norm_nonneg u) hu.1

/-- The product `(1 + u²)² conj (1 - u²)²` is the square of `1 - |u|⁴ + 2 i im u²`. -/
theorem posSq_mul_conj (u : ℂ) :
    posSq u * starRingEnd ℂ (negSq u) =
      ((1 - normSq (u ^ 2) : ℝ) + (2 * (u ^ 2).im : ℝ) * I) ^ 2 := by
  have h : (1 + u ^ 2) * starRingEnd ℂ (1 - u ^ 2) =
      ((1 - normSq (u ^ 2) : ℝ) : ℂ) + (2 * (u ^ 2).im : ℝ) * I := by
    apply Complex.ext <;> simp [normSq_apply, sq] <;> ring
  rw [posSq, negSq, map_pow, ← mul_pow, h]

theorem im_posSq_mul_conj (u : ℂ) :
    (posSq u * starRingEnd ℂ (negSq u)).im = 4 * (1 - normSq (u ^ 2)) * (u ^ 2).im := by
  rw [posSq_mul_conj]
  simp [sq]
  ring

theorem im_posSq_mul_conj_nonneg {u : ℂ} (hu : u ∈ quarter) :
    0 ≤ (posSq u * starRingEnd ℂ (negSq u)).im := by
  rw [im_posSq_mul_conj]
  have h1 := normSq_sq_le_one hu
  have h2 : 0 ≤ (u ^ 2).im := by
    simp [sq]
    nlinarith [mul_nonneg hu.2.1 hu.2.2]
  exact mul_nonneg (by linarith) h2

/-- The denominator has no zero on the quarter. -/
theorem denom_ne_zero {u : ℂ} (hu : u ∈ quarter) : denom u ≠ 0 := by
  intro h
  have hX : posSq u = (1 - I) * negSq u := sub_eq_zero.1 h
  have hY : negSq u = 0 := by
    have h0 := im_posSq_mul_conj_nonneg hu
    rw [hX, mul_assoc, mul_conj] at h0
    simp at h0
    exact normSq_eq_zero.1 (le_antisymm h0 (normSq_nonneg _))
  rw [hY, mul_zero] at hX
  have h1 : (1 + u ^ 2 : ℂ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hX
  have h2 : (1 - u ^ 2 : ℂ) = 0 := pow_eq_zero_iff two_ne_zero |>.1 hY
  have : (2 : ℂ) = 0 := by linear_combination h1 + h2
  norm_num at this

theorem normSq_denom_sub (u : ℂ) :
    normSq (denom u) - normSq (posSq u - (1 + I) * negSq u) =
      4 * (posSq u * starRingEnd ℂ (negSq u)).im := by
  simp [denom, normSq_apply]
  ring

theorem one_sub_normSq_toDisc {u : ℂ} (hu : u ∈ quarter) :
    1 - normSq (toDisc u) =
      16 * (1 - normSq (u ^ 2)) * (u ^ 2).im / normSq (denom u) := by
  have hd : normSq (denom u) ≠ 0 := fun h => denom_ne_zero hu (normSq_eq_zero.1 h)
  have h := normSq_denom_sub u
  rw [im_posSq_mul_conj] at h
  rw [toDisc, map_mul, map_div₀, normSq_I, one_mul, eq_div_iff hd, sub_mul, one_mul,
    div_mul_cancel₀ _ hd]
  linear_combination h

theorem toDisc_mem {u : ℂ} (hu : u ∈ quarter) : toDisc u ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  have h := one_sub_normSq_toDisc hu
  have h1 : 0 ≤ 16 * (1 - normSq (u ^ 2)) * (u ^ 2).im / normSq (denom u) := by
    have := im_posSq_mul_conj_nonneg hu
    rw [im_posSq_mul_conj] at this
    exact div_nonneg (by linarith) (normSq_nonneg _)
  rw [normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (toDisc u)]

/-- Only the edges go to the circle. -/
theorem mem_interior_iff {u : ℂ} (hu : u ∈ quarter) :
    toDisc u ∈ ball (0 : ℂ) 1 ↔ ‖u‖ < 1 ∧ 0 < u.re ∧ 0 < u.im := by
  have hd : 0 < normSq (denom u) := normSq_pos.2 (denom_ne_zero hu)
  have h := one_sub_normSq_toDisc hu
  rw [normSq_eq_norm_sq, map_pow, normSq_eq_norm_sq u] at h
  rw [mem_ball_zero_iff]
  have him : (u ^ 2).im = 2 * (u.re * u.im) := by simp [sq]; ring
  rw [him] at h
  constructor
  · intro hlt
    have hpos : 0 < 16 * (1 - (‖u‖ ^ 2) ^ 2) * (2 * (u.re * u.im)) / normSq (denom u) := by
      rw [← h]
      nlinarith [norm_nonneg (toDisc u)]
    refine ⟨hu.1.lt_of_ne fun e => ?_, hu.2.1.lt_of_ne fun e => ?_, hu.2.2.lt_of_ne fun e => ?_⟩
    · rw [e] at hpos; norm_num at hpos
    · rw [← e] at hpos; norm_num at hpos
    · rw [← e] at hpos; norm_num at hpos
  · rintro ⟨h1, h2, h3⟩
    have h4 : (‖u‖ ^ 2) ^ 2 < 1 := by
      rw [← pow_mul]
      exact pow_lt_one₀ (norm_nonneg u) h1 (by norm_num)
    have hpos : 0 < 16 * (1 - (‖u‖ ^ 2) ^ 2) * (2 * (u.re * u.im)) / normSq (denom u) :=
      div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)) hd
    rw [← h] at hpos
    nlinarith [norm_nonneg (toDisc u)]

theorem toDisc_vertices : toDisc 0 = -I ∧ toDisc I = -1 ∧ toDisc 1 = I := by
  refine ⟨?_, ?_, ?_⟩
  all_goals simp [toDisc, denom, posSq, negSq, I_sq]
  all_goals apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, normSq_apply] <;> norm_num

/-- The real and imaginary part of the map, up to the positive denominator. -/
theorem toDisc_parts (u : ℂ) :
    (toDisc u).re * normSq (denom u) =
        2 * ((posSq u * starRingEnd ℂ (negSq u)).re - normSq (negSq u)) * normSq (denom u) /
          normSq (denom u) ∧
      (toDisc u).im * normSq (denom u) =
        (normSq (posSq u) - 2 * (posSq u * starRingEnd ℂ (negSq u)).re) * normSq (denom u) /
          normSq (denom u) := by
  constructor <;>
  · simp [toDisc, denom, Complex.div_re, Complex.div_im, normSq_apply]
    ring

theorem re_toDisc_eq {u : ℂ} (hu : u ∈ quarter) :
    (toDisc u).re * normSq (denom u) =
      2 * ((posSq u * starRingEnd ℂ (negSq u)).re - normSq (negSq u)) := by
  rw [(toDisc_parts u).1, mul_div_cancel_right₀]
  exact fun h => denom_ne_zero hu (normSq_eq_zero.1 h)

theorem re_toDisc_nonneg_of_realArc {u : ℂ} (hu : u ∈ quarter) (h : u ∈ realArc) :
    0 ≤ (toDisc u).re := by
  have hd : 0 < normSq (denom u) := normSq_pos.2 (denom_ne_zero hu)
  have key := re_toDisc_eq hu
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r := ⟨u.re, Complex.ext rfl (by simpa using h.1)⟩
  have e : 0 ≤ (toDisc (r : ℂ)).re * normSq (denom (r : ℂ)) := by
    rw [key]
    simp [posSq, negSq, normSq_apply, sq]
    nlinarith [mul_nonneg (mul_self_nonneg r) (mul_self_nonneg (1 - r * r))]
  exact nonneg_of_mul_nonneg_left e hd

theorem re_toDisc_nonpos_of_left {u : ℂ} (hu : u ∈ quarter) (h : u ∈ imagArc ∪ roundArc) :
    (toDisc u).re ≤ 0 := by
  have hd : 0 < normSq (denom u) := normSq_pos.2 (denom_ne_zero hu)
  have key := re_toDisc_eq hu
  suffices e : (toDisc u).re * normSq (denom u) ≤ 0 by
    by_contra hne
    push Not at hne
    linarith [mul_pos hne hd]
  rw [key]
  rcases h with h | h
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r * I :=
      ⟨u.im, Complex.ext (by simpa using h.1) (by simp)⟩
    simp [posSq, negSq, normSq_apply, sq]
    nlinarith [mul_nonneg (mul_self_nonneg r) (mul_self_nonneg (1 + r * r))]
  · rw [posSq_mul_conj, map_pow, normSq_eq_norm_sq u, h.1]
    have : 0 ≤ normSq (negSq u) := normSq_nonneg _
    simp [sq]
    nlinarith [mul_self_nonneg (u.re * u.im + u.im * u.re)]

theorem im_toDisc_eq {u : ℂ} (hu : u ∈ quarter) :
    (toDisc u).im * normSq (denom u) =
      normSq (posSq u) - 2 * (posSq u * starRingEnd ℂ (negSq u)).re := by
  rw [(toDisc_parts u).2, mul_div_cancel_right₀]
  exact fun h => denom_ne_zero hu (normSq_eq_zero.1 h)

theorem im_toDisc_nonneg_of_roundArc {u : ℂ} (hu : u ∈ quarter) (h : u ∈ roundArc) :
    0 ≤ (toDisc u).im := by
  refine nonneg_of_mul_nonneg_left ?_ (normSq_pos.2 (denom_ne_zero hu))
  rw [im_toDisc_eq hu, posSq_mul_conj, map_pow, normSq_eq_norm_sq u, h.1]
  have : 0 ≤ normSq (posSq u) := normSq_nonneg _
  simp [sq]
  nlinarith [mul_self_nonneg (u.re * u.im + u.im * u.re)]

theorem im_toDisc_nonpos_of_imagArc {u : ℂ} (hu : u ∈ quarter) (h : u ∈ imagArc) :
    (toDisc u).im ≤ 0 := by
  suffices e : (toDisc u).im * normSq (denom u) ≤ 0 by
    by_contra hne
    push Not at hne
    linarith [mul_pos hne (normSq_pos.2 (denom_ne_zero hu))]
  rw [im_toDisc_eq hu]
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, u = r * I :=
    ⟨u.im, Complex.ext (by simpa using h.1) (by simp)⟩
  have hr0 : 0 ≤ r := by simpa using hu.2.2
  simp [posSq, negSq, normSq_apply, sq]
  nlinarith [mul_self_nonneg (1 - r * r), mul_self_nonneg r,
    mul_nonneg (mul_self_nonneg (1 - r * r)) (mul_self_nonneg r),
    mul_nonneg (mul_self_nonneg (1 - r * r)) (mul_self_nonneg (1 + r * r))]

theorem injOn_toDisc : InjOn toDisc quarter := by
  intro u hu v hv h
  rw [toDisc, toDisc, mul_right_inj' I_ne_zero,
    div_eq_div_iff (denom_ne_zero hu) (denom_ne_zero hv)] at h
  have h2 : 2 * I * (posSq u * negSq v - posSq v * negSq u) = 0 := by
    simp only [denom] at h
    linear_combination h
  have hX : ((1 + u ^ 2) * (1 - v ^ 2)) ^ 2 = ((1 + v ^ 2) * (1 - u ^ 2)) ^ 2 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simp at h3
    · rw [mul_pow, mul_pow]
      exact sub_eq_zero.1 h3
  have hsq : u ^ 2 = v ^ 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hX with h3 | h3
    · linear_combination h3 / 2
    · have h4 : u ^ 2 * v ^ 2 = 1 := by linear_combination -h3 / 2
      have hnu : normSq (u ^ 2) ≤ 1 := normSq_sq_le_one hu
      have hnv : normSq (v ^ 2) ≤ 1 := normSq_sq_le_one hv
      have hp : normSq (u ^ 2) * normSq (v ^ 2) = 1 := by rw [← map_mul, h4, map_one]
      have hu1 : normSq (u ^ 2) = 1 := le_antisymm hnu
        (by nlinarith [normSq_nonneg (u ^ 2)])
      have hconj : v ^ 2 = starRingEnd ℂ (u ^ 2) := by
        calc v ^ 2 = ((normSq (u ^ 2) : ℝ) : ℂ) * v ^ 2 := by rw [hu1]; simp
          _ = starRingEnd ℂ (u ^ 2) * (u ^ 2 * v ^ 2) := by rw [normSq_eq_conj_mul_self]; ring
          _ = starRingEnd ℂ (u ^ 2) := by rw [h4, mul_one]
      have hiu : 0 ≤ (u ^ 2).im := by simp [sq]; nlinarith [mul_nonneg hu.2.1 hu.2.2]
      have hiv : 0 ≤ (v ^ 2).im := by simp [sq]; nlinarith [mul_nonneg hv.2.1 hv.2.2]
      rw [hconj, conj_im] at hiv
      refine hconj ▸ Complex.ext (conj_re _).symm ?_
      rw [conj_im]
      linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h3 | h3
  · exact h3
  · have e1 := congrArg Complex.re h3
    have e2 := congrArg Complex.im h3
    simp at e1 e2
    exact Complex.ext (by linarith [hu.2.1, hv.2.1]) (by linarith [hu.2.2, hv.2.2])

theorem differentiable_parts :
    Differentiable ℂ (fun u => posSq u - (1 + I) * negSq u) ∧ Differentiable ℂ denom := by
  refine ⟨?_, ?_⟩
  · simp only [posSq, negSq]
    fun_prop
  · show Differentiable ℂ fun u : ℂ =>
      (1 + u ^ 2) ^ 2 - (1 - I) * (1 - u ^ 2) ^ 2
    fun_prop

theorem isCompact_quarter : IsCompact quarter := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun u hu => mem_closedBall_zero_iff.2 hu.1
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_const continuous_im))

theorem continuousOn_toDisc : ContinuousOn toDisc quarter :=
  continuousOn_const.mul (differentiable_parts.1.continuous.continuousOn.div
    differentiable_parts.2.continuous.continuousOn fun _ hu => denom_ne_zero hu)

theorem differentiableAt_toDisc {u : ℂ} (hu : u ∈ quarter) : DifferentiableAt ℂ toDisc u :=
  ((differentiable_parts.1 u).div (differentiable_parts.2 u) (denom_ne_zero hu)).const_mul I

/-- Inside the quarter the derivative is not zero. -/
theorem exists_hasDerivAt {u : ℂ} (h1 : ‖u‖ < 1) (h2 : 0 < u.re) (h3 : 0 < u.im) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt toDisc c u := by
  have hu : u ∈ quarter := ⟨h1.le, h2.le, h3.le⟩
  have hX : HasDerivAt posSq (2 * (1 + u ^ 2) * (2 * u)) u := by
    simpa [show posSq = fun x => (1 + x ^ 2) ^ 2 from rfl]
      using (((hasDerivAt_id u).fun_pow 2).const_add 1).fun_pow 2
  have hY : HasDerivAt negSq (-(2 * (1 - u ^ 2) * (2 * u))) u := by
    simpa [show negSq = fun x => (1 - x ^ 2) ^ 2 from rfl]
      using (((hasDerivAt_id u).fun_pow 2).const_sub 1).fun_pow 2
  have hq := ((hX.sub (hY.const_mul (1 + I))).div (hX.sub (hY.const_mul (1 - I)))
    (denom_ne_zero hu)).const_mul I
  refine ⟨_, ?_, hq⟩
  have hu0 : u ≠ 0 := fun h => by simp [h] at h2
  have hne : ∀ s : ℂ, ‖s‖ = 1 → u ^ 2 + s ≠ 0 := fun s hs h => by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_pow, norm_neg, hs] at this
    nlinarith [norm_nonneg u]
  have hp : 1 + u ^ 2 ≠ 0 := fun h => hne 1 (by simp) (by linear_combination h)
  have hm : 1 - u ^ 2 ≠ 0 := fun h => hne (-1) (by simp) (by linear_combination -h)
  simp only [Pi.sub_apply, posSq, negSq]
  rw [show ∀ A B : ℂ, I * (A / B) = I * A / B from fun A B => (mul_div_assoc I A B).symm]
  refine div_ne_zero (mul_ne_zero I_ne_zero ?_) (pow_ne_zero 2 (denom_ne_zero hu))
  rw [show (2 * (1 + u ^ 2) * (2 * u) - (1 + I) * -(2 * (1 - u ^ 2) * (2 * u))) *
      ((1 + u ^ 2) ^ 2 - (1 - I) * (1 - u ^ 2) ^ 2) -
      ((1 + u ^ 2) ^ 2 - (1 + I) * (1 - u ^ 2) ^ 2) *
        (2 * (1 + u ^ 2) * (2 * u) - (1 - I) * -(2 * (1 - u ^ 2) * (2 * u))) =
      16 * I * u * (1 + u ^ 2) * (1 - u ^ 2) by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hu0) hp) hm

/-- The open quarter. -/
def openQuarter : Set ℂ := {u | ‖u‖ < 1 ∧ 0 < u.re ∧ 0 < u.im}

theorem isOpen_openQuarter : IsOpen openQuarter :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im))

/-- The map is onto the closed disc. -/
theorem image_toDisc : toDisc '' quarter = closedBall 0 1 := by
  refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact toDisc_mem hu) ?_
  have himg : toDisc '' openQuarter = toDisc '' quarter ∩ ball 0 1 := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hq : u ∈ quarter := ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩
      exact ⟨⟨u, hq, rfl⟩, (mem_interior_iff hq).2 hu⟩
    · rintro ⟨⟨u, hu, rfl⟩, hz⟩
      exact ⟨u, (mem_interior_iff hu).1 hz, rfl⟩
  have hconv : IsPreconnected openQuarter := by
    have e : openQuarter = ball 0 1 ∩ ((reLm ⁻¹' Ioi 0) ∩ (imLm ⁻¹' Ioi 0)) := by
      ext u
      simp [openQuarter]
    rw [e]
    exact ((convex_ball (0 : ℂ) 1).inter (((convex_Ioi (0 : ℝ)).linear_preimage reLm).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage imLm))).isPreconnected
  have hd : AnalyticOnNhd ℂ toDisc openQuarter :=
    DifferentiableOn.analyticOnNhd (fun u hu => (differentiableAt_toDisc
      ⟨hu.1.le, hu.2.1.le, hu.2.2.le⟩).differentiableWithinAt) isOpen_openQuarter
  have hw : (1 / 4 + 1 / 4 * I : ℂ) ∈ openQuarter := by
    refine ⟨?_, by simp, by simp⟩
    refine (norm_add_le _ _).trans_lt ?_
    simp
    norm_num
  have hopen : IsOpen (toDisc '' openQuarter) := by
    rcases hd.is_constant_or_isOpen hconv with ⟨w, hconst⟩ | ho
    · obtain ⟨c, hc, hder⟩ := exists_hasDerivAt hw.1 hw.2.1 hw.2.2
      refine absurd (hder.unique ?_) hc
      refine (hasDerivAt_const (1 / 4 + 1 / 4 * I : ℂ) w).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_openQuarter.mem_nhds hw] with z hz using hconst z hz
    · exact ho _ Subset.rfl isOpen_openQuarter
  have hclosed : IsClosed (toDisc '' quarter) :=
    (isCompact_quarter.image_of_continuousOn continuousOn_toDisc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ toDisc '' quarter := by
    intro z hz
    by_contra hne
    obtain ⟨p, -, hp, hp'⟩ := (convex_ball (0 : ℂ) 1).isPreconnected _ _ hopen hclosed.isOpen_compl
      (fun p hp => (em (p ∈ toDisc '' quarter)).imp (fun h => himg ▸ ⟨h, hp⟩) id)
      ⟨_, (himg ▸ mem_image_of_mem toDisc hw : _ ∈ toDisc '' quarter ∩ ball 0 1).2,
        mem_image_of_mem toDisc hw⟩ ⟨z, hz, hne⟩
    exact hp' (himg ▸ hp).1
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal hball hclosed

/-- The inverse of the conformal map. -/
def fromDisc : ℂ → ℂ := Function.invFunOn toDisc quarter

theorem fromDisc_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    fromDisc z ∈ quarter ∧ toDisc (fromDisc z) = z := by
  rw [← image_toDisc] at hz
  exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem fromDisc_toDisc {u : ℂ} (hu : u ∈ quarter) : fromDisc (toDisc u) = u :=
  injOn_toDisc (fromDisc_mem (toDisc_mem hu)).1 hu (fromDisc_mem (toDisc_mem hu)).2

theorem continuousOn_fromDisc : ContinuousOn fromDisc (closedBall 0 1) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨toDisc '' (s ∩ quarter),
    ((isCompact_quarter.inter_left hs).image_of_continuousOn
      (continuousOn_toDisc.mono inter_subset_right)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hzb⟩
    exact ⟨⟨fromDisc z, ⟨hz, (fromDisc_mem hzb).1⟩, (fromDisc_mem hzb).2⟩, hzb⟩
  · rintro ⟨⟨u, ⟨hus, huq⟩, rfl⟩, hzb⟩
    exact ⟨by rw [mem_preimage, fromDisc_toDisc huq]; exact hus, hzb⟩

theorem differentiableAt_fromDisc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ fromDisc z := by
  obtain ⟨hq, he⟩ := fromDisc_mem (ball_subset_closedBall hz)
  obtain ⟨h1, h2, h3⟩ := (mem_interior_iff hq).1 (by rw [he]; exact hz)
  obtain ⟨c, hc, hder⟩ := exists_hasDerivAt h1 h2 h3
  refine (HasDerivAt.of_local_left_inverse ?_ hder hc ?_).differentiableAt
  · exact continuousOn_fromDisc.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (fromDisc_mem (ball_subset_closedBall hy)).2

/-- The values at the vertices. -/
theorem fromDisc_vertices : fromDisc (-I) = 0 ∧ fromDisc (-1) = I ∧ fromDisc I = 1 := by
  obtain ⟨h0, hI, h1⟩ := toDisc_vertices
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0]; exact fromDisc_toDisc ⟨by simp, by simp, by simp⟩
  · rw [← hI]; exact fromDisc_toDisc ⟨by simp, by simp, by simp⟩
  · rw [← h1]; exact fromDisc_toDisc ⟨by simp, by simp, by simp⟩

/-- The quarter with the conformal map is a triangular region for the three arcs. -/
theorem isTriangleRegion :
    IsTriangleRegion quarter realArc (imagArc ∪ roundArc) toDisc fromDisc where
  continuousOn := continuousOn_toDisc
  mapsTo _ hp := toDisc_mem hp
  left_inv _ hp := fromDisc_toDisc hp
  inv_continuousOn := continuousOn_fromDisc
  inv_mapsTo _ hz := (fromDisc_mem hz).1
  right_inv _ hz := (fromDisc_mem hz).2
  mdifferentiable _ hp :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_toDisc (interior_subset hp))
  inv_mdifferentiable _ hz :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_fromDisc hz)
  side_right p hp hA := ⟨le_antisymm (mem_closedBall_zero_iff.1 (toDisc_mem hp))
    (le_of_not_gt fun h => by
      obtain ⟨-, -, h3⟩ := (mem_interior_iff hp).1 (mem_ball_zero_iff.2 h)
      exact h3.ne' hA.1), re_toDisc_nonneg_of_realArc hp hA⟩
  side_left p hp hB := ⟨le_antisymm (mem_closedBall_zero_iff.1 (toDisc_mem hp))
    (le_of_not_gt fun h => by
      obtain ⟨h1, h2, -⟩ := (mem_interior_iff hp).1 (mem_ball_zero_iff.2 h)
      rcases hB with hB | hB
      · exact h2.ne' hB.1
      · exact h1.ne hB.1), re_toDisc_nonpos_of_left hp hB⟩

/-- The edges go to the arcs. -/
theorem fromDisc_mem_arcs {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → fromDisc z ∈ realArc) ∧
      (z.re ≤ 0 → z.im ≤ 0 → fromDisc z ∈ imagArc) ∧
      (z.re ≤ 0 → 0 ≤ z.im → fromDisc z ∈ roundArc) := by
  obtain ⟨hq, he⟩ := fromDisc_mem (mem_closedBall_zero_iff.2 hz.le)
  set u := fromDisc z
  have hd : 0 < normSq (denom u) := normSq_pos.2 (denom_ne_zero hq)
  have hedge : ‖u‖ = 1 ∨ u.re = 0 ∨ u.im = 0 := by
    by_contra hne
    simp only [not_or] at hne
    have := (mem_interior_iff hq).2 ⟨hq.1.lt_of_ne hne.1, hq.2.1.lt_of_ne (Ne.symm hne.2.1),
      hq.2.2.lt_of_ne (Ne.symm hne.2.2)⟩
    rw [he, mem_ball_zero_iff, hz] at this
    exact lt_irrefl _ this
  have hb : u.re ≤ 1 ∧ u.im ≤ 1 :=
    ⟨(re_le_norm u).trans hq.1, (le_abs_self _).trans ((abs_im_le_norm u).trans hq.1)⟩
  have hre : (toDisc u).re = z.re := by rw [he]
  have him : (toDisc u).im = z.im := by rw [he]
  have ha : u.im = 0 → u ∈ realArc := fun h => ⟨h, by linarith [hq.2.1], by linarith [hb.1]⟩
  have hb' : u.re = 0 → u ∈ imagArc := fun h => ⟨h, by linarith [hq.2.2], by linarith [hb.2]⟩
  have hc : ‖u‖ = 1 → u ∈ roundArc := fun h => ⟨h, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hvert : z.re = 0 → z = I ∨ z = -I := fun h0 => by
    have h1 : z.im ^ 2 = 1 := by
      have := normSq_eq_norm_sq z
      rw [normSq_apply, h0, hz] at this
      nlinarith
    rcases sq_eq_one_iff.1 h1 with e | e
    · exact Or.inl (Complex.ext (by simpa using h0) (by simpa using e))
    · exact Or.inr (Complex.ext (by simpa using h0) (by simpa using e))
  have hneg : z.re ≤ 0 → z.im = 0 → z = -1 := fun h0 h1 => by
    have := normSq_eq_norm_sq z
    rw [normSq_apply, h1, hz] at this
    refine Complex.ext ?_ (by simpa using h1)
    rcases mul_self_eq_one_iff.1 (by linarith : z.re * z.re = 1) with e | e
    · linarith
    · simpa using e
  obtain ⟨v0, vm, v1⟩ := fromDisc_vertices
  refine ⟨fun h => ?_, fun h hi => ?_, fun h hi => ?_⟩
  · have left : ∀ (_ : u ∈ imagArc ∪ roundArc), u ∈ realArc := fun hl => by
      have h0 : z.re = 0 := le_antisymm (hre ▸ re_toDisc_nonpos_of_left hq hl) h
      rcases hvert h0 with e | e <;> norm_num [u, e, v0, v1, realArc]
    rcases hedge with e | e | e
    exacts [left (Or.inr (hc e)), left (Or.inl (hb' e)), ha e]
  · rcases hedge with e | e | e
    · have h0 : z = -1 :=
        hneg h (le_antisymm hi (him ▸ im_toDisc_nonneg_of_roundArc hq (hc e)))
      norm_num [u, h0, vm, imagArc]
    · exact hb' e
    · have h0 : z.re = 0 := le_antisymm h (hre ▸ re_toDisc_nonneg_of_realArc hq (ha e))
      rcases hvert h0 with e' | e'
      · simp [e'] at hi
        linarith
      · norm_num [u, e', v0, imagArc]
  · rcases hedge with e | e | e
    · exact hc e
    · have h0 : z = -1 :=
        hneg h (le_antisymm (him ▸ im_toDisc_nonpos_of_imagArc hq (hb' e)) hi)
      norm_num [u, h0, vm, roundArc]
    · have h0 : z.re = 0 := le_antisymm h (hre ▸ re_toDisc_nonneg_of_realArc hq (ha e))
      rcases hvert h0 with e' | e'
      · norm_num [u, e', v1, roundArc]
      · simp [e'] at hi
        linarith

end QuarterDisc

end FloerAnalysis

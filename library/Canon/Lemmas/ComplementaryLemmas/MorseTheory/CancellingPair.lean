/-
A cancelling pair of critical points on the line, with a gradient-like field.
-/
import Canon.Lemmas.Links2.MorseOnLine
import Canon.Published2.Morse.GradientLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cancelling pair on the line

A smooth function on the line that is the identity outside the unit interval `[-1, 1]`, with exactly
two critical points, a maximum at `0` and a minimum at `1/2`, and a field that is gradient-like for
it in Milnor's sense. Outside `[-1, 1]` the field is constant, and near the critical points it is
the field `2 w² - w`, the trajectories of which are sigmoids.

The coordinate `u = w / (1 - 2 w)` makes this field linear: `u' = -u`, and its inverse `1 / u` has
the rate `1`. So `-u² / 9` near `0` and `1 / (144 u²) - 1/2` near `1/2` are in normal form for the
field. The function blends these two, and each of them with the identity. The upper one of two
increasing functions is the one it passes to, and the lower one of two decreasing functions, so that
no other critical point arises.

## Main definitions

* `ComplementaryLemmas.CancellingPair.pair`: the function;
* `ComplementaryLemmas.CancellingPair.field`: the field.

## Main statements

* `ComplementaryLemmas.CancellingPair.isGradientLike`: the field is gradient-like for the function;
* `ComplementaryLemmas.CancellingPair.deriv_pair_eq_zero_iff`: the critical points are `0` and `1/2`;
* `ComplementaryLemmas.CancellingPair.deriv_deriv_pair_zero`, `deriv_deriv_pair_half`: the second
  derivatives there;
* `ComplementaryLemmas.CancellingPair.pair_of_one_le_abs`, `field_of_one_le_abs`,
  `field_of_sq_le_half`: the explicit values.
-/

open Filter Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.CancellingPair

/-! ### The field -/

/-- The field on the line: constant outside `[-1, 1]`, and `2 w² - w` where `w² ≤ 1/2`. -/
def field (w : ℝ) : ℝ := 1 + Real.smoothTransition (2 - 2 * w ^ 2) * (2 * w ^ 2 - w - 1)

/-- The field is smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ field := by
  have h : ContDiff ℝ ∞ fun w : ℝ => 2 - 2 * w ^ 2 := by fun_prop
  have h' : ContDiff ℝ ∞ fun w : ℝ => 2 * w ^ 2 - w - 1 := by fun_prop
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp h).mul h')

/-- Outside `[-1, 1]` the field is constant. -/
theorem field_of_one_le_abs {w : ℝ} (h : 1 ≤ |w|) : field w = 1 := by
  have : 1 ≤ w ^ 2 := by rw [← sq_abs]; nlinarith
  rw [field, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Where `w² ≤ 1/2` the field is `2 w² - w`. -/
theorem field_of_sq_le_half {w : ℝ} (h : w ^ 2 ≤ 1 / 2) : field w = 2 * w ^ 2 - w := by
  rw [field, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem field_pos_of_pos {w : ℝ} (h : 0 < 2 * w ^ 2 - w) : 0 < field w := by
  have h0 := Real.smoothTransition.nonneg (2 - 2 * w ^ 2)
  have h1 := Real.smoothTransition.le_one (2 - 2 * w ^ 2)
  have : field w = (1 - Real.smoothTransition (2 - 2 * w ^ 2)) +
      Real.smoothTransition (2 - 2 * w ^ 2) * (2 * w ^ 2 - w) := by rw [field]; ring
  rw [this]
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    norm_num
  · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h2 h)

/-- On the left of `0` the field is positive. -/
theorem field_pos_of_neg {w : ℝ} (h : w < 0) : 0 < field w :=
  field_pos_of_pos (by nlinarith)

/-- On the right of `1/2` the field is positive. -/
theorem field_pos_of_half_lt {w : ℝ} (h : 1 / 2 < w) : 0 < field w :=
  field_pos_of_pos (by nlinarith)

/-- Between `0` and `1/2` the field is negative. -/
theorem field_neg {w : ℝ} (h : 0 < w) (h' : w < 1 / 2) : field w < 0 := by
  rw [field_of_sq_le_half (by nlinarith)]
  nlinarith

/-! ### The function -/

/-- The normal form near the maximum `0`. -/
def top (w : ℝ) : ℝ := -(w / (1 - 2 * w) / 3) ^ 2

/-- The normal form near the minimum `1/2`. -/
def bottom (w : ℝ) : ℝ := -(1 / 2) + ((1 - 2 * w) / w / 12) ^ 2

/-- A step from `0` to `1` of width `1/4`, which begins at `-c / 4`. -/
def step (c w : ℝ) : ℝ := Real.smoothTransition (4 * w + c)

/-- The function on the line: the identity outside `[-1, 1]`, with a maximum at `0` and a minimum at
`1/2`. -/
def pair (w : ℝ) : ℝ :=
  (1 - step 4 w) * w + step 4 w * (1 - step (-1 / 2) w) * top w +
    step (-1 / 2) w * (1 - step (-3) w) * bottom w + step (-3) w * w

private theorem contDiff_step (c : ℝ) : ContDiff ℝ ∞ (step c) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem step_eq_zero {c w : ℝ} (h : 4 * w + c ≤ 0) : step c w = 0 :=
  Real.smoothTransition.zero_of_nonpos h

private theorem step_eq_one {c w : ℝ} (h : 1 ≤ 4 * w + c) : step c w = 1 :=
  Real.smoothTransition.one_of_one_le h

private theorem deriv_step_nonneg (c w : ℝ) : 0 ≤ deriv (step c) w := by
  have h : Monotone (step c) := fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  exact h.deriv_nonneg

private theorem pair_of_le {w : ℝ} (h : w ≤ 1 / 8) :
    pair w = (1 - step 4 w) * w + step 4 w * top w := by
  rw [pair, step_eq_zero (c := -1 / 2) (by linarith), step_eq_zero (c := -3) (by linarith)]
  ring

private theorem pair_of_mem {w : ℝ} (h : -(3 / 4) ≤ w) (h' : w ≤ 3 / 4) :
    pair w = (1 - step (-1 / 2) w) * top w + step (-1 / 2) w * bottom w := by
  rw [pair, step_eq_one (c := 4) (by linarith), step_eq_zero (c := -3) (by linarith)]
  ring

private theorem pair_of_ge {w : ℝ} (h : 3 / 8 ≤ w) :
    pair w = (1 - step (-3) w) * bottom w + step (-3) w * w := by
  rw [pair, step_eq_one (c := 4) (by linarith), step_eq_one (c := -1 / 2) (by linarith)]
  ring

/-- Outside `[-1, 1]` the function is the identity. -/
theorem pair_of_one_le_abs {w : ℝ} (h : 1 ≤ |w|) : pair w = w := by
  rcases le_abs.1 h with h | h
  · rw [pair_of_ge (by linarith), step_eq_one (by linarith)]
    ring
  · rw [pair_of_le (by linarith), step_eq_zero (by linarith)]
    ring

private theorem pair_eq_top {w : ℝ} (h : -(3 / 4) ≤ w) (h' : w ≤ 1 / 8) : pair w = top w := by
  rw [pair_of_le h', step_eq_one (by linarith)]
  ring

private theorem pair_eq_bottom {w : ℝ} (h : 3 / 8 ≤ w) (h' : w ≤ 3 / 4) : pair w = bottom w := by
  rw [pair_of_ge h, step_eq_zero (by linarith)]
  ring

private theorem contDiffAt_top {w : ℝ} (h : w < 1 / 2) : ContDiffAt ℝ ∞ top w := by
  have h0 : 1 - 2 * w ≠ 0 := by linarith
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ => 1 - 2 * w) w := by fun_prop
  exact (((contDiffAt_id.div h1 h0).div_const 3).pow 2).neg

private theorem contDiffAt_bottom {w : ℝ} (h : 0 < w) : ContDiffAt ℝ ∞ bottom w := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℝ => 1 - 2 * w) w := by fun_prop
  exact contDiffAt_const.add (((h1.div contDiffAt_id h.ne').div_const 12).pow 2)

private theorem hasDerivAt_top {w : ℝ} (h : w < 1 / 2) :
    HasDerivAt top (-(2 / 9 * w / (1 - 2 * w) ^ 3)) w := by
  have h0 : 1 - 2 * w ≠ 0 := by linarith
  have h1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) w := by
    simpa using ((hasDerivAt_id w).const_mul 2).const_sub 1
  refine ((((hasDerivAt_id w).fun_div h1 h0).div_const 3).fun_pow 2).fun_neg.congr_deriv ?_
  simp only [id, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

private theorem hasDerivAt_bottom {w : ℝ} (h : 0 < w) :
    HasDerivAt bottom (-((1 - 2 * w) / (72 * w ^ 3))) w := by
  have h1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) w := by
    simpa using ((hasDerivAt_id w).const_mul 2).const_sub 1
  refine ((((h1.fun_div (hasDerivAt_id w) h.ne').div_const 12).fun_pow 2).const_add
    (-(1 / 2))).congr_deriv ?_
  simp only [id, Nat.add_one_sub_one, pow_one]
  have := h.ne'
  field_simp
  ring

private theorem hasDerivAt_blend {a b : ℝ → ℝ} {a' b' c w : ℝ} (ha : HasDerivAt a a' w)
    (hb : HasDerivAt b b' w) : HasDerivAt (fun x => (1 - step c x) * a x + step c x * b x)
      ((1 - step c w) * a' + step c w * b' + deriv (step c) w * (b w - a w)) w := by
  have hs : HasDerivAt (step c) (deriv (step c) w) w :=
    ((contDiff_step c).differentiable (by simp) w).hasDerivAt
  refine (((hs.const_sub 1).fun_mul ha).fun_add (hs.fun_mul hb)).congr_deriv ?_
  ring

private theorem pos_blend {a b a' b' c w : ℝ} (ha : 0 < a') (hb : 0 < b') (h : a ≤ b) :
    0 < (1 - step c w) * a' + step c w * b' + deriv (step c) w * (b - a) := by
  have h0 : 0 ≤ step c w := Real.smoothTransition.nonneg _
  have h1 : step c w ≤ 1 := Real.smoothTransition.le_one _
  have h2 := mul_nonneg (deriv_step_nonneg c w) (sub_nonneg.2 h)
  rcases h0.eq_or_lt with h3 | h3
  · rw [← h3]
    linarith
  · nlinarith [mul_pos h3 hb, mul_nonneg (sub_nonneg.2 h1) ha.le]

private theorem contDiffAt_blend {a b : ℝ → ℝ} {c w : ℝ} (ha : ContDiffAt ℝ ∞ a w)
    (hb : ContDiffAt ℝ ∞ b w) :
    ContDiffAt ℝ ∞ (fun x => (1 - step c x) * a x + step c x * b x) w :=
  ((contDiffAt_const.sub (contDiff_step c).contDiffAt).mul ha).add
    ((contDiff_step c).contDiffAt.mul hb)

/-- The function is smooth. -/
theorem contDiff_pair : ContDiff ℝ ∞ pair := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  rcases lt_or_ge w (1 / 8) with h | h
  · refine (contDiffAt_blend (c := 4) contDiffAt_fun_id
      (contDiffAt_top (by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using pair_of_le (mem_Iio.1 hx).le
  rcases lt_or_ge w (1 / 2) with h' | h'
  · refine (contDiffAt_blend (c := -1 / 2) (contDiffAt_top h')
      (contDiffAt_bottom (by linarith))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < w by linarith) h'] with x hx using
      pair_of_mem (by linarith [hx.1]) (by linarith [hx.2])
  · refine (contDiffAt_blend (c := -3) (contDiffAt_bottom (by linarith))
      contDiffAt_fun_id).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show 3 / 8 < w by linarith)] with x hx using
      pair_of_ge (mem_Ioi.1 hx).le

/-! ### The critical points -/

private theorem deriv_pair_of_neg {w : ℝ} (h : w < 0) : 0 < deriv pair w := by
  have h0 : 0 < 1 - 2 * w := by linarith
  have h1 := hasDerivAt_blend (c := 4) (hasDerivAt_id' w) (hasDerivAt_top (by linarith))
  have h2 : pair =ᶠ[𝓝 w] fun x => (1 - step 4 x) * x + step 4 x * top x := by
    filter_upwards [Iio_mem_nhds h] with x hx using pair_of_le (by linarith [mem_Iio.1 hx])
  rw [h2.deriv_eq, h1.deriv]
  refine pos_blend one_pos ?_ ?_
  · have : 0 < 2 / 9 * -w / (1 - 2 * w) ^ 3 := div_pos (by linarith) (pow_pos h0 3)
    rwa [mul_neg, neg_div] at this
  · have h3 : (w / (1 - 2 * w) / 3) ^ 2 ≤ -w := by
      rw [div_div, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (neg_nonneg.2 h.le) (sq_nonneg (1 - 2 * w)), mul_pos_of_neg_of_neg h h]
    rw [top]
    linarith

private theorem hasDerivAt_pair_top {w : ℝ} (h : -(3 / 4) < w) (h' : w < 1 / 8) :
    HasDerivAt pair (-(2 / 9 * w / (1 - 2 * w) ^ 3)) w := by
  refine (hasDerivAt_top (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h h'] with x hx using pair_eq_top hx.1.le hx.2.le

private theorem hasDerivAt_pair_bottom {w : ℝ} (h : 3 / 8 < w) (h' : w < 3 / 4) :
    HasDerivAt pair (-((1 - 2 * w) / (72 * w ^ 3))) w := by
  refine (hasDerivAt_bottom (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h h'] with x hx using pair_eq_bottom hx.1.le hx.2.le

private theorem deriv_pair_of_mem {w : ℝ} (h : 0 < w) (h' : w < 1 / 2) : deriv pair w < 0 := by
  have h0 : 0 < 1 - 2 * w := by linarith
  have ha : 0 < 2 / 9 * w / (1 - 2 * w) ^ 3 := by positivity
  have hb : 0 < (1 - 2 * w) / (72 * w ^ 3) := by positivity
  rcases lt_or_ge w (1 / 8) with h1 | h1
  · rw [(hasDerivAt_pair_top (by linarith) h1).deriv]
    linarith
  rcases lt_or_ge (3 / 8) w with h2 | h2
  · rw [(hasDerivAt_pair_bottom h2 (by linarith)).deriv]
    linarith
  have h3 := hasDerivAt_blend (c := -1 / 2) (hasDerivAt_top h') (hasDerivAt_bottom h)
  have h4 : pair =ᶠ[𝓝 w] fun x => (1 - step (-1 / 2) x) * top x + step (-1 / 2) x * bottom x := by
    filter_upwards [Ioo_mem_nhds h h'] with x hx using
      pair_of_mem (by linarith [hx.1]) (by linarith [hx.2])
  have h5 : -top w ≤ -bottom w := by
    have h6 : (w / (1 - 2 * w) / 3) ^ 2 ≤ (1 / 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_div, div_le_iff₀ (by positivity)]
      linarith
    have h7 : ((1 - 2 * w) / w / 12) ^ 2 ≤ (1 / 2) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_div, div_le_iff₀ (by positivity)]
      linarith
    rw [top, bottom]
    linarith
  have h6 := pos_blend (c := -1 / 2) (w := w) ha hb h5
  rw [h4.deriv_eq, h3.deriv]
  linarith

private theorem deriv_pair_of_half_lt {w : ℝ} (h : 1 / 2 < w) : 0 < deriv pair w := by
  have h0 : 0 < w := by linarith
  have h1 := hasDerivAt_blend (c := -3) (hasDerivAt_bottom h0) (hasDerivAt_id' w)
  have h2 : pair =ᶠ[𝓝 w] fun x => (1 - step (-3) x) * bottom x + step (-3) x * x := by
    filter_upwards [Ioi_mem_nhds h] with x hx using pair_of_ge (by linarith [mem_Ioi.1 hx])
  rw [h2.deriv_eq, h1.deriv]
  refine pos_blend ?_ one_pos ?_
  · have : 0 < (2 * w - 1) / (72 * w ^ 3) := div_pos (by linarith) (by positivity)
    rwa [← neg_div, neg_sub]
  · have h3 : ((2 * w - 1) / w / 12) ^ 2 ≤ (1 / 2) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (div_nonneg (by linarith) h0.le) (by norm_num)) ?_ 2
      rw [div_div, div_le_iff₀ (by positivity)]
      linarith
    have h4 : ((1 - 2 * w) / w / 12) ^ 2 = ((2 * w - 1) / w / 12) ^ 2 := by ring
    rw [bottom, h4]
    linarith

/-- The critical points of the function are `0` and `1/2`. -/
theorem deriv_pair_eq_zero_iff {w : ℝ} : deriv pair w = 0 ↔ w = 0 ∨ w = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy w 0 with h1 | h1 | h1
    · exact absurd h (deriv_pair_of_neg h1).ne'
    · exact .inl h1
    rcases lt_trichotomy w (1 / 2) with h2 | h2 | h2
    · exact absurd h (deriv_pair_of_mem h1 h2).ne
    · exact .inr h2
    · exact absurd h (deriv_pair_of_half_lt h2).ne'
  · rintro (rfl | rfl)
    · rw [(hasDerivAt_pair_top (by norm_num) (by norm_num)).deriv]
      norm_num
    · rw [(hasDerivAt_pair_bottom (by norm_num) (by norm_num)).deriv]
      norm_num

/-- At `0` the second derivative is negative: a maximum. -/
theorem deriv_deriv_pair_zero : deriv (deriv pair) 0 < 0 := by
  have h : deriv pair =ᶠ[𝓝 0] fun w => -(2 / 9 * w / (1 - 2 * w) ^ 3) := by
    filter_upwards [Ioo_mem_nhds (show (-(3 / 4) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)] with x hx using (hasDerivAt_pair_top hx.1 hx.2).deriv
  have h1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1
  have h2 := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 / 9)).fun_div (h1.fun_pow 3)
    (by norm_num)).fun_neg
  rw [h.deriv_eq, h2.deriv]
  norm_num

/-- At `1/2` the second derivative is positive: a minimum. -/
theorem deriv_deriv_pair_half : 0 < deriv (deriv pair) (1 / 2) := by
  have h : deriv pair =ᶠ[𝓝 (1 / 2)] fun w => -((1 - 2 * w) / (72 * w ^ 3)) := by
    filter_upwards [Ioo_mem_nhds (show (3 / 8 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with x hx using
      (hasDerivAt_pair_bottom hx.1 hx.2).deriv
  have h1 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 1
  have h2 := (h1.fun_div (((hasDerivAt_id' (1 / 2 : ℝ)).fun_pow 3).const_mul 72)
    (by norm_num)).fun_neg
  rw [h.deriv_eq, h2.deriv]
  norm_num

/-! ### The charts -/

/-- The real line as Euclidean space. -/
private def line : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm

/-- A coordinate on an interval of the line that puts a function in its normal form and makes a
field linear gives the chart that the definition of a gradient-like field asks for. -/
theorem exists_chart_of_coordinate {f ξ : ℝ → ℝ} {p : ℝ} {k : ℕ} (hk : k ≤ 1)
    (e : OpenPartialHomeomorph ℝ ℝ) (he : ContDiffOn ℝ ∞ e e.source)
    (he' : ContDiffOn ℝ ∞ e.symm e.target) (hp : p ∈ e.source) (h0 : e p = 0)
    (hf : ∀ x ∈ e.source, f x = f p + if 0 < k then -e x ^ 2 else e x ^ 2)
    (hξ : ∀ x ∈ e.source, ξ x * deriv e x = if 0 < k then -e x else e x) :
    ∃ (n k : ℕ) (φ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin n))),
      Published2.Morse.IsMorseChart 𝓘(ℝ, ℝ) f p k φ ∧
        Published2.Morse.IsLinearChart 𝓘(ℝ, ℝ) ξ p k φ := by
  have hc : Published2.Morse.IsCentredChart 𝓘(ℝ, ℝ) p (e.transHomeomorph line.toHomeomorph) := by
    refine ⟨(line.contDiff.comp_contDiffOn he).contMDiffOn, ?_, hp, ?_⟩
    · exact (he'.comp line.symm.contDiff.contDiffOn fun x hx => hx).contMDiffOn
    · change line (e p) = 0
      rw [h0, map_zero]
  refine ⟨1, k, e.transHomeomorph line.toHomeomorph, ⟨hc, hk, fun x hx => ?_⟩,
    ⟨hc, hk, fun x hx => ?_⟩⟩
  · rw [Fin.sum_univ_one, hf x hx]
    rfl
  · have h1 : DifferentiableAt ℝ e x :=
      (he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
    have h2 : HasFDerivAt (e.transHomeomorph line.toHomeomorph)
        ((line : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp (fderiv ℝ e x)) x :=
      line.hasFDerivAt.comp x h1.hasFDerivAt
    rw [mfderiv_eq_fderiv, h2.fderiv]
    refine PiLp.ext fun i => ?_
    obtain rfl := Subsingleton.elim i 0
    exact (fderiv_eq_smul_deriv (ξ x)).trans (hξ x hx)

/-- The linear coordinate near the maximum. -/
private def topChart : OpenPartialHomeomorph ℝ ℝ where
  toFun w := w / (1 - 2 * w) / 3
  invFun v := 3 * v / (1 + 6 * v)
  source := Ioo (-(1 / 2)) (1 / 8)
  target := Ioo (-(1 / 12)) (1 / 18)
  map_source' w hw := by
    have h0 : 0 < 1 - 2 * w := by linarith [hw.2]
    rw [div_div]
    exact ⟨(lt_div_iff₀ (by linarith)).2 (by linarith [hw.1]),
      (div_lt_iff₀ (by linarith)).2 (by linarith [hw.2])⟩
  map_target' v hv := by
    have h0 : 0 < 1 + 6 * v := by linarith [hv.1]
    exact ⟨(lt_div_iff₀ h0).2 (by linarith [hv.1]), (div_lt_iff₀ h0).2 (by linarith [hv.2])⟩
  left_inv' w hw := by
    have h0 : 1 - w * 2 ≠ 0 := by linarith [hw.2]
    have h1 : 1 + 6 * (w / (1 - 2 * w) / 3) = 1 / (1 - 2 * w) := by
      field_simp
      ring
    rw [h1]
    field_simp
  right_inv' v hv := by
    have h0 : 1 + v * 6 ≠ 0 := by linarith [hv.1]
    have h1 : 1 - 2 * (3 * v / (1 + 6 * v)) = 1 / (1 + 6 * v) := by
      field_simp
      ring
    rw [h1]
    field_simp
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    refine (continuousOn_id.div (by fun_prop) fun w hw => ?_).div_const 3
    linarith [hw.2]
  continuousOn_invFun := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    linarith [hv.1]

/-- The linear coordinate near the minimum. -/
private def bottomChart : OpenPartialHomeomorph ℝ ℝ where
  toFun w := (1 - 2 * w) / w / 12
  invFun v := 1 / (2 + 12 * v)
  source := Ioo (3 / 8) (5 / 8)
  target := Ioo (-(1 / 30)) (1 / 18)
  map_source' w hw := by
    have h0 : 0 < w := by linarith [hw.1]
    rw [div_div]
    exact ⟨(lt_div_iff₀ (by linarith)).2 (by linarith [hw.2]),
      (div_lt_iff₀ (by linarith)).2 (by linarith [hw.1])⟩
  map_target' v hv := by
    have h0 : 0 < 2 + 12 * v := by linarith [hv.1]
    exact ⟨(lt_div_iff₀ h0).2 (by linarith [hv.2]), (div_lt_iff₀ h0).2 (by linarith [hv.1])⟩
  left_inv' w hw := by
    have h0 : w ≠ 0 := by linarith [hw.1]
    have h1 : 2 + 12 * ((1 - 2 * w) / w / 12) = 1 / w := by
      field_simp
      ring
    rw [h1, one_div_one_div]
  right_inv' v hv := by
    have h0 : 2 + 12 * v ≠ 0 := by linarith [hv.1]
    field_simp
    ring
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    refine (ContinuousOn.div (by fun_prop) continuousOn_id fun w hw => ?_).div_const 12
    exact (show (0 : ℝ) < w by linarith [hw.1]).ne'
  continuousOn_invFun := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    linarith [hv.1]

/-- The field is gradient-like for the function. -/
theorem isGradientLike : Published2.Morse.IsGradientLike 𝓘(ℝ, ℝ) pair field := by
  have hd : Differentiable ℝ pair := contDiff_pair.differentiable (by simp)
  refine ⟨contDiff_pair.contMDiff, ?_, fun w hw => ?_, fun p hp => ?_⟩
  · exact contMDiff_vectorSpace_iff_contDiff.2 contDiff_field
  · rw [Published2.Morse.Line.isCriticalPoint_iff hd, deriv_pair_eq_zero_iff, not_or] at hw
    rw [mfderiv_eq_fderiv]
    refine lt_of_lt_of_eq ?_ (fderiv_eq_smul_deriv (field w)).symm
    rcases lt_or_gt_of_ne hw.1 with h1 | h1
    · exact mul_pos (field_pos_of_neg h1) (deriv_pair_of_neg h1)
    rcases lt_or_gt_of_ne hw.2 with h2 | h2
    · exact mul_pos_of_neg_of_neg (field_neg h1 h2) (deriv_pair_of_mem h1 h2)
    · exact mul_pos (field_pos_of_half_lt h2) (deriv_pair_of_half_lt h2)
  · rw [Published2.Morse.Line.isCriticalPoint_iff hd, deriv_pair_eq_zero_iff] at hp
    rcases hp with rfl | rfl
    · have h0 : ∀ w ∈ topChart.source, 1 - 2 * w ≠ 0 := fun w hw => by linarith [hw.2]
      have h1 : ∀ v ∈ topChart.target, 1 + 6 * v ≠ 0 := fun v hv => by linarith [hv.1]
      have h2 : pair 0 = 0 := by
        rw [pair_eq_top (by norm_num) (by norm_num), top]
        norm_num
      refine exists_chart_of_coordinate (k := 1) le_rfl topChart
        ((contDiffOn_id.div (by fun_prop) h0).div_const 3)
        (ContDiffOn.div (by fun_prop) (by fun_prop) h1) ⟨by norm_num, by norm_num⟩
        (show (0 : ℝ) / (1 - 2 * 0) / 3 = 0 by norm_num) (fun w hw => ?_) fun w hw => ?_
      · rw [if_pos one_pos, h2, zero_add]
        exact pair_eq_top (by linarith [hw.1]) hw.2.le
      · have h3 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) w := by
          simpa using ((hasDerivAt_id w).const_mul 2).const_sub 1
        have h4 : deriv topChart w = 1 / (1 - 2 * w) ^ 2 / 3 := by
          refine (((hasDerivAt_id' w).fun_div h3 (h0 w hw)).div_const 3).deriv.trans ?_
          ring
        have h5 := h0 w hw
        rw [if_pos one_pos, h4, field_of_sq_le_half (by nlinarith [hw.1, hw.2])]
        change _ = -(w / (1 - 2 * w) / 3)
        field_simp
        ring
    · have h0 : ∀ w ∈ bottomChart.source, w ≠ 0 := fun w hw =>
        (show (0 : ℝ) < w by linarith [hw.1]).ne'
      have h1 : ∀ v ∈ bottomChart.target, 2 + 12 * v ≠ 0 := fun v hv => by linarith [hv.1]
      have h2 : pair (1 / 2) = -(1 / 2) := by
        rw [pair_eq_bottom (by norm_num) (by norm_num), bottom]
        norm_num
      refine exists_chart_of_coordinate (k := 0) zero_le_one bottomChart
        ((ContDiffOn.div (by fun_prop) contDiffOn_id h0).div_const 12)
        (contDiffOn_const.div (by fun_prop) h1) ⟨by norm_num, by norm_num⟩
        (show (1 - 2 * (1 / 2 : ℝ)) / (1 / 2) / 12 = 0 by norm_num) (fun w hw => ?_) fun w hw => ?_
      · rw [if_neg (lt_irrefl 0), h2]
        exact pair_eq_bottom hw.1.le (by linarith [hw.2])
      · have h3 : HasDerivAt (fun w : ℝ => 1 - 2 * w) (-2) w := by
          simpa using ((hasDerivAt_id w).const_mul 2).const_sub 1
        have h4 : deriv bottomChart w = -1 / w ^ 2 / 12 := by
          refine ((h3.fun_div (hasDerivAt_id' w) (h0 w hw)).div_const 12).deriv.trans ?_
          ring
        have h5 := h0 w hw
        rw [if_neg (lt_irrefl 0), h4, field_of_sq_le_half (by nlinarith [hw.1, hw.2])]
        change _ = (1 - 2 * w) / w / 12
        field_simp
        ring

end ComplementaryLemmas.CancellingPair

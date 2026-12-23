/-
Functions of one variable for the maps between the models of graph claspers in the two parts of the library.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Oval
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement

/-!
# Functions of one variable for the bridge between the clasper models

The maps which carry the box model of a graph clasper into the star charts are built from
functions of one variable: smooth interpolations between two increasing functions, which are
increasing again where the second is the larger, and a squeeze of the line that is the identity
on `[-1, 1]`.

## Main results

* `Clasper.ModelBridge.exists_hasDerivAt_mix`: an interpolation between increasing functions
  increases.
* `Clasper.ModelBridge.stretch`, `nodeU`, `endU`, `edgeU`: the changes of the coordinate along an
  arm, with their positive derivatives.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.ClaspModel (clamp clamp_props contDiff_clamp exists_hasDerivAt_clamp)

/-! ### Steps and interpolations -/

/-- The smooth step from `0` at `lo` to `1` at `hi`. -/
def step (lo hi x : ℝ) : ℝ := Real.smoothTransition ((x - lo) / (hi - lo))

variable {lo hi x : ℝ}

theorem step_nonneg : 0 ≤ step lo hi x := Real.smoothTransition.nonneg _

theorem step_le_one : step lo hi x ≤ 1 := Real.smoothTransition.le_one _

theorem step_eq_zero (h : lo < hi) (hx : x ≤ lo) : step lo hi x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_eq_one (h : lo < hi) (hx : hi ≤ x) : step lo hi x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem monotone_step (h : lo < hi) : Monotone (step lo hi) := fun x y hxy =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 h.le))

theorem contDiff_step : ContDiff ℝ ∞ (step lo hi) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step has a derivative, which is nonnegative and vanishes outside the interval. -/
theorem exists_hasDerivAt_step (h : lo < hi) :
    ∃ d, 0 ≤ d ∧ HasDerivAt (step lo hi) d x ∧ (d ≠ 0 → x ∈ Ioo lo hi) := by
  have hd : HasDerivAt (step lo hi) (deriv (step lo hi) x) x :=
    (contDiff_step.differentiable (by simp) x).hasDerivAt
  refine ⟨_, (monotone_step h).deriv_nonneg, hd, fun hne => ⟨?_, ?_⟩⟩
  · by_contra hx
    exact hne (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [step_eq_zero h (not_lt.1 hx)]; exact step_nonneg))
  · by_contra hx
    exact hne (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [step_eq_one h (not_lt.1 hx)]; exact step_le_one))

/-- The interpolation from `f` below `lo` to `g` above `hi`. -/
def mix (lo hi : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - step lo hi x) * f x + step lo hi x * g x

variable {f g : ℝ → ℝ}

theorem mix_eq_left (h : lo < hi) (hx : x ≤ lo) : mix lo hi f g x = f x := by
  simp [mix, step_eq_zero h hx]

theorem mix_eq_right (h : lo < hi) (hx : hi ≤ x) : mix lo hi f g x = g x := by
  simp [mix, step_eq_one h hx]

theorem contDiff_mix (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (mix lo hi f g) :=
  ((contDiff_const.sub contDiff_step).mul hf).add (contDiff_step.mul hg)

theorem mix_le {c : ℝ} (hf : f x ≤ c) (hg : g x ≤ c) : mix lo hi f g x ≤ c := by
  have h0 : 0 ≤ step lo hi x := step_nonneg
  have h1 : step lo hi x ≤ 1 := step_le_one
  rw [mix]
  nlinarith

theorem le_mix {c : ℝ} (hf : c ≤ f x) (hg : c ≤ g x) : c ≤ mix lo hi f g x := by
  have h0 : 0 ≤ step lo hi x := step_nonneg
  have h1 : step lo hi x ≤ 1 := step_le_one
  rw [mix]
  nlinarith

/-- An interpolation between two functions of positive derivative, the second one the larger
where both count, has a positive derivative. -/
theorem exists_hasDerivAt_mix (h : lo < hi) {df dg : ℝ} (hf : HasDerivAt f df x) (hdf : 0 < df)
    (hg : HasDerivAt g dg x) (hdg : 0 < dg) (hle : x ∈ Ioo lo hi → f x ≤ g x) :
    ∃ d, 0 < d ∧ HasDerivAt (mix lo hi f g) d x := by
  obtain ⟨s, hs0, hs, hsupp⟩ := exists_hasDerivAt_step (x := x) h
  refine ⟨(1 - step lo hi x) * df + step lo hi x * dg + s * (g x - f x), ?_,
    (((hs.const_sub 1).mul hf).add (hs.mul hg)).congr_deriv (by ring)⟩
  have h0 : 0 ≤ step lo hi x := step_nonneg
  have h1 : step lo hi x ≤ 1 := step_le_one
  have h2 : 0 ≤ s * (g x - f x) := by
    rcases eq_or_ne s 0 with h0 | h0
    · simp [h0]
    · exact mul_nonneg hs0 (sub_nonneg.2 (hle (hsupp h0)))
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left df dg) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (min_le_right df dg) h0, lt_min hdf hdg]

/-- A function with a positive derivative everywhere is strictly increasing. -/
theorem strictMono_of_exists_hasDerivAt {F : ℝ → ℝ}
    (h : ∀ x, ∃ d, 0 < d ∧ HasDerivAt F d x) : StrictMono F :=
  strictMono_of_deriv_pos fun x => by
    obtain ⟨d, hd, hF⟩ := h x
    rwa [hF.deriv]

/-! ### The squeeze of the coordinates -/

/-- The squeeze of a coordinate into `(-101/100, 101/100)`, the identity on `[-1, 1]`. -/
def squeeze : ℝ → ℝ := clamp 1 (101 / 100)

theorem squeeze_eq_self (h : |x| ≤ 1) : squeeze x = x :=
  (clamp_props zero_le_one (by norm_num) x).1 h

theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 101 / 100 :=
  (clamp_props zero_le_one (by norm_num) x).2

theorem exists_hasDerivAt_squeeze (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt squeeze d x :=
  exists_hasDerivAt_clamp zero_le_one (by norm_num) x

theorem strictMono_squeeze : StrictMono squeeze :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_squeeze

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := contDiff_clamp

/-- The squeeze of a point off `(-c, c)` stays off `(-c, c)` when `c ≤ 1`. -/
theorem le_abs_squeeze {c : ℝ} (hc : c ≤ 1) (h : c ≤ |x|) : c ≤ |squeeze x| := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact hc0.trans (abs_nonneg _)
  have e : squeeze c = c := squeeze_eq_self (by rw [abs_of_pos hc0]; exact hc)
  rcases le_abs'.1 h with h | h
  · have e' : squeeze (-c) = -c := squeeze_eq_self (by rw [abs_neg, abs_of_pos hc0]; exact hc)
    have := strictMono_squeeze.monotone h
    rw [e'] at this
    linarith [neg_le_abs (squeeze x)]
  · have := strictMono_squeeze.monotone h
    rw [e] at this
    exact this.trans (le_abs_self _)

/-! ### The coordinate along an arm -/

/-- The squeeze in the middle of a node, followed by a stretch along the arms. -/
def stretch : ℝ → ℝ := mix (103 / 50) (5 / 2) squeeze fun a => 2 * (1 + a)

theorem stretch_eq_squeeze (h : x ≤ 103 / 50) : stretch x = squeeze x :=
  mix_eq_left (by norm_num) h

theorem stretch_eq_line (h : 5 / 2 ≤ x) : stretch x = 2 * (1 + x) :=
  mix_eq_right (by norm_num) h

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_mix contDiff_squeeze (contDiff_const.mul (contDiff_const.add contDiff_id))

theorem exists_hasDerivAt_stretch (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt stretch d x := by
  obtain ⟨d, hd, hq⟩ := exists_hasDerivAt_squeeze x
  exact exists_hasDerivAt_mix (by norm_num) hq hd
    ((((hasDerivAt_id x).const_add 1).const_mul 2).congr_deriv (by ring)) two_pos
    fun hx => by linarith [(abs_lt.1 (abs_squeeze_lt x)).2, hx.1]

theorem strictMono_stretch : StrictMono stretch :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_stretch

theorem neg_lt_stretch (x : ℝ) : -101 / 100 < stretch x := by
  rcases le_or_gt x (103 / 50) with h | h
  · rw [stretch_eq_squeeze h]
    linarith [(abs_lt.1 (abs_squeeze_lt x)).1]
  · have := strictMono_stretch h
    rw [stretch_eq_squeeze le_rfl] at this
    linarith [(abs_lt.1 (abs_squeeze_lt (103 / 50))).1]

/-- The step along the stretched arm over which the skew coordinates of a node are straightened. -/
def ramp : ℝ → ℝ := step (21 / 10) (61 / 10)

theorem ramp_eq_zero (h : x ≤ 21 / 10) : ramp x = 0 := step_eq_zero (by norm_num) h

theorem ramp_eq_one (h : 61 / 10 ≤ x) : ramp x = 1 := step_eq_one (by norm_num) h

/-! ### Positions along the band -/

/-- The ratio between the height of a coordinate over the plane and its distance from the axis:
the two lines of a hairpin lie at distance `249 / 200` from the axis of their slot. -/
def breadth : ℝ := 249 / 200

/-- The scale of the coordinate along a slot in the middle of a node. -/
def reach : ℝ := 2 * breadth / √3

theorem reach_sq : reach ^ 2 = 4 / 3 * breadth ^ 2 := by
  rw [reach, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem reach_pos : 0 < reach := by
  rw [reach, breadth]; positivity

theorem reach_bounds : 14375 / 10000 < reach ∧ reach < 14378 / 10000 := by
  have h := reach_sq
  have h0 := reach_pos
  rw [breadth] at h
  constructor <;> nlinarith

/-- The position along a slot of a node, in units of `reach`, before and after compression.  It
is almost constant over the places where the hairpins of the other slots pass, which so stay short
of the box around the band. -/
def nodeU : ℝ → ℝ :=
  mix (141 / 100) (29 / 20)
    (mix 0 (1 / 2) id (clamp (213 / 200) (43 / 40)))
    fun x => (417 / 200 + x / 400) / reach

theorem nodeU_eq_self (h : x ≤ 213 / 200) : nodeU x = x := by
  rw [nodeU, mix_eq_left (by norm_num) (by linarith)]
  rcases le_or_gt x 0 with h0 | h0
  · exact mix_eq_left (by norm_num) h0
  · rw [mix, (clamp_props (by norm_num) (by norm_num) x).1 (by rwa [abs_of_pos h0]), id]
    ring

/-- Short of the far part of an arm the compression moves nothing outwards. -/
theorem nodeU_le (h : x ≤ 141 / 100) : nodeU x ≤ x := by
  rcases le_or_gt x (213 / 200) with h' | h'
  · exact (nodeU_eq_self h').le
  rw [nodeU, mix_eq_left (by norm_num) h, mix_eq_right (by norm_num) (by linarith), clamp]
  have h1 : Canon.ClaspModel.pushBack ((-x - 213 / 200) / (43 / 40 - 213 / 200)) = 0 :=
    ((Canon.ClaspModel.pushBack_props _).1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))).1
  have h2 : 0 ≤ Canon.ClaspModel.pushBack ((x - 213 / 200) / (43 / 40 - 213 / 200)) := by
    have hg := expNegInvGlue.nonneg ((x - 213 / 200) / (43 / 40 - 213 / 200))
    exact div_nonneg (mul_nonneg (sq_nonneg _) hg) (Canon.ClaspModel.pushBack_den_pos _).le
  rw [h1]
  linarith [mul_nonneg (show (0 : ℝ) ≤ 43 / 40 - 213 / 200 by norm_num) h2]

theorem reach_mul_nodeU (h : 29 / 20 ≤ x) : reach * nodeU x = 417 / 200 + x / 400 := by
  rw [nodeU, mix_eq_right (by norm_num) h, mul_div_cancel₀ _ reach_pos.ne']

theorem contDiff_nodeU : ContDiff ℝ ∞ nodeU :=
  contDiff_mix
    (contDiff_mix contDiff_id contDiff_clamp)
    ((contDiff_const.add (contDiff_id.div_const _)).div_const _)

theorem exists_hasDerivAt_nodeU (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt nodeU d x := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_clamp (b := (213 : ℝ) / 200) (B := 43 / 40)
    (by norm_num) (by norm_num) x
  obtain ⟨d, hd, hin⟩ := exists_hasDerivAt_mix (lo := 0) (hi := 1 / 2) (by norm_num)
    (hasDerivAt_id x) one_pos hcd hc fun hx => by
      rw [(clamp_props (by norm_num) (by norm_num) x).1 (abs_le.2 ⟨by linarith [hx.1],
        by linarith [hx.2]⟩), id]
  refine exists_hasDerivAt_mix (by norm_num) hin hd
    (((((hasDerivAt_id x).div_const 400).const_add _).div_const reach)) ?_ fun hx => ?_
  · have := reach_pos
    positivity
  · rw [mix_eq_right (by norm_num) (by linarith [hx.1]), le_div_iff₀ reach_pos]
    have := (abs_lt.1 (clamp_props (b := (213 : ℝ) / 200) (B := 43 / 40)
      (by norm_num) (by norm_num) x).2).2
    nlinarith [reach_bounds.2, hx.1, hx.2, reach_pos]

theorem strictMono_nodeU : StrictMono nodeU :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_nodeU

/-- The push of the half line never decreases. -/
theorem deriv_pushBack_nonneg (u : ℝ) : 0 ≤ deriv Canon.ClaspModel.pushBack u := by
  rcases le_or_gt u 0 with h | h
  · rw [((Canon.ClaspModel.pushBack_props u).1 h).2]
  · have hg := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X] at hg
    set g := expNegInvGlue u
    have hp : HasDerivAt Canon.ClaspModel.pushBack _ u :=
      (((hasDerivAt_id u).pow 2).mul hg).div (((hasDerivAt_id u).mul hg).const_add 1)
        (Canon.ClaspModel.pushBack_den_pos u).ne'
    rw [hp.deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    have h0 : 0 ≤ g := expNegInvGlue.nonneg u
    have e : u * u⁻¹ = 1 := mul_inv_cancel₀ h.ne'
    simp
    rw [show expNegInvGlue u = g from rfl]
    field_simp
    nlinarith [mul_nonneg h0 h.le, mul_nonneg (mul_nonneg h0 h0) (sq_nonneg u), mul_nonneg h0 h0]

/-- Over the places of the other hairpins the compression has slope at most one. -/
theorem deriv_nodeU_le_one {x : ℝ} (h : x < 141 / 100) : deriv nodeU x ≤ 1 := by
  rcases lt_or_ge x (213 / 200) with h' | h'
  · rw [Filter.EventuallyEq.deriv_eq (f := id)
      (by filter_upwards [gt_mem_nhds h'] with y hy using nodeU_eq_self hy.le), deriv_id]
  · have e : nodeU =ᶠ[𝓝 x] clamp (213 / 200) (43 / 40) := by
      filter_upwards [gt_mem_nhds h, lt_mem_nhds (show (1 / 2 : ℝ) < x by linarith)] with y hy hy'
      rw [nodeU, mix_eq_left (by norm_num) hy.le, mix_eq_right (by norm_num) hy'.le]
    have hp : ∀ u, HasDerivAt Canon.ClaspModel.pushBack (deriv Canon.ClaspModel.pushBack u) u :=
      fun u => (Canon.ClaspModel.contDiff_pushBack.differentiable (by simp) u).hasDerivAt
    set w : ℝ := 43 / 40 - 213 / 200 with hw
    have hw0 : w ≠ 0 := by norm_num [hw]
    have hd : HasDerivAt (clamp (213 / 200) (43 / 40))
        (1 - deriv Canon.ClaspModel.pushBack ((x - 213 / 200) / w) -
          deriv Canon.ClaspModel.pushBack ((-x - 213 / 200) / w)) x :=
      (((hasDerivAt_id x).sub (((hp _).comp x
        (((hasDerivAt_id x).sub_const (213 / 200)).div_const w)).const_mul w)).add
        (((hp _).comp x ((((hasDerivAt_id x).neg).sub_const (213 / 200)).div_const w)).const_mul
          w)).congr_deriv (by simp; field_simp; ring)
    rw [e.deriv_eq, hd.deriv]
    linarith [deriv_pushBack_nonneg ((x - 213 / 200) / w),
      deriv_pushBack_nonneg ((-x - 213 / 200) / w)]

/-- The position along the band of a point of a leaf or of a disk-leaf. -/
def endU : ℝ → ℝ := mix 1 (8 / 5) squeeze fun a => 419 / 200 + a / 200

theorem endU_eq_squeeze (h : x ≤ 1) : endU x = squeeze x := mix_eq_left (by norm_num) h

theorem endU_eq_line (h : 8 / 5 ≤ x) : endU x = 419 / 200 + x / 200 :=
  mix_eq_right (by norm_num) h

theorem contDiff_endU : ContDiff ℝ ∞ endU :=
  contDiff_mix contDiff_squeeze (contDiff_const.add (contDiff_id.div_const _))

theorem exists_hasDerivAt_endU (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt endU d x := by
  obtain ⟨d, hd, hq⟩ := exists_hasDerivAt_squeeze x
  exact exists_hasDerivAt_mix (by norm_num) hq hd
    (((hasDerivAt_id x).div_const 200).const_add _) (by norm_num)
    fun hx => by linarith [(abs_lt.1 (abs_squeeze_lt x)).2, hx.1]

theorem strictMono_endU : StrictMono endU :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_endU

/-- The position along the band of a point in the middle of an edge, over its first half. -/
def edgeU : ℝ → ℝ :=
  mix (-17 / 10) (-8 / 5) (fun x => 429 / 200 + x / 200) fun x => 13 / 5 + 4 * x / 15

theorem edgeU_eq_outer (h : x ≤ -17 / 10) : edgeU x = 429 / 200 + x / 200 :=
  mix_eq_left (by norm_num) h

theorem edgeU_eq_middle (h : -8 / 5 ≤ x) : edgeU x = 13 / 5 + 4 * x / 15 :=
  mix_eq_right (by norm_num) h

theorem contDiff_edgeU : ContDiff ℝ ∞ edgeU :=
  contDiff_mix (contDiff_const.add (contDiff_id.div_const _))
    (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _))

theorem exists_hasDerivAt_edgeU (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt edgeU d x :=
  exists_hasDerivAt_mix (by norm_num) (((hasDerivAt_id x).div_const 200).const_add _)
    (by norm_num) ((((hasDerivAt_id x).const_mul 4).div_const 15).const_add _) (by norm_num)
    fun hx => by linarith [hx.1]

theorem strictMono_edgeU : StrictMono edgeU :=
  strictMono_of_exists_hasDerivAt exists_hasDerivAt_edgeU

end Clasper.ModelBridge

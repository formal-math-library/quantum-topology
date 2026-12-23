/-
A chart that takes the lens to the half disc.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The lens and the half disc

The model lens of bigons is bounded by two parabolas through `-1` and `1`.  A scaling of each
vertical line makes them arcs of the two circles of radius `√2` about `± i`, and the Möbius map
that fixes `± 1` and turns their tangents there by an eighth of a turn takes the result onto the
upper half disc.  The composite is smooth near the lens with positive Jacobian.

## Main definitions

* `BorderedFloer.CurveFloer.lensC`: the lens in the complex plane, with its sides `lensTop` and
  `lensBot`.
* `BorderedFloer.CurveFloer.lensToHalfDisc`: the chart.
-/

open Complex Set FloerAnalysis.CPT
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The model bigon in the complex plane. -/
def lensC : Set ℂ := {z | |z.im| ≤ lensHeight z.re}

/-- The upper side of the model bigon. -/
def lensTop (u : ℝ) : ℂ := u + (lensHeight u : ℂ) * I

/-- The lower side of the model bigon. -/
def lensBot (u : ℝ) : ℂ := u - (lensHeight u : ℂ) * I

/-- The first coordinate of a point of the upper side. -/
@[simp] theorem lensTop_re (u : ℝ) : (lensTop u).re = u := by simp [lensTop]

/-- The second coordinate of a point of the upper side. -/
@[simp] theorem lensTop_im (u : ℝ) : (lensTop u).im = lensHeight u := by simp [lensTop]

/-- The first coordinate of a point of the lower side. -/
@[simp] theorem lensBot_re (u : ℝ) : (lensBot u).re = u := by simp [lensBot]

/-- The second coordinate of a point of the lower side. -/
@[simp] theorem lensBot_im (u : ℝ) : (lensBot u).im = -lensHeight u := by simp [lensBot]

/-- The height is not negative on the interval of the lens. -/
theorem lensHeight_nonneg {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : 0 ≤ lensHeight u := by
  unfold lensHeight
  nlinarith [hu.1, hu.2]

/-- The upper side is in the lens. -/
theorem lensTop_mem {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : lensTop u ∈ lensC := by
  simp [lensC, abs_of_nonneg (lensHeight_nonneg hu)]

/-- The lower side is in the lens. -/
theorem lensBot_mem {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : lensBot u ∈ lensC := by
  simp [lensC, abs_of_nonneg (lensHeight_nonneg hu)]

/-- The lens is compact. -/
theorem isCompact_lensC : IsCompact lensC := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_im.abs (by unfold lensHeight; fun_prop))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
  refine mem_closedBall_zero_iff.2 ((norm_le_abs_re_add_abs_im z).trans ?_)
  have hz' : |z.im| ≤ (1 - z.re ^ 2) / 2 := hz
  nlinarith [sq_abs z.re, abs_nonneg z.im, abs_nonneg z.re]

/-- The scaling of the vertical lines that makes the sides of the lens circular. -/
def lensScale (x : ℝ) : ℝ := 2 / (√(2 - x ^ 2) + 1)

/-- The lens with circular sides. -/
def roundLens (z : ℂ) : ℂ := (z.re : ℂ) + ((z.im * lensScale z.re : ℝ) : ℂ) * I

/-- A square root of `1 / 2`, the real and imaginary part of an eighth of a turn. -/
def halfRoot : ℝ := √2 / 2

/-- An eighth of a turn. -/
def eighthTurn : ℂ := (halfRoot : ℂ) + (halfRoot : ℂ) * I

/-- The Möbius map that fixes `± 1` and takes the lens with circular sides to the half disc. -/
def halfDiscMoebius (w : ℂ) : ℂ :=
  ((eighthTurn - 1) + (eighthTurn + 1) * w) / ((eighthTurn + 1) + (eighthTurn - 1) * w)

/-- The chart from the lens to the half disc. -/
def lensToHalfDisc (z : ℂ) : ℂ := halfDiscMoebius (roundLens z)

/-- Where the chart is used: near the lens. -/
def lensDomain : Set ℂ := {z | z.re ^ 2 < 2 ∧ |z.im * lensScale z.re| < 2}

theorem halfRoot_pos : 0 < halfRoot := by
  unfold halfRoot
  positivity

theorem halfRoot_sq : halfRoot * halfRoot = 1 / 2 := by
  unfold halfRoot
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem lensScale_pos (x : ℝ) : 0 < lensScale x := by
  unfold lensScale
  positivity

@[simp]
theorem eighthTurn_re : eighthTurn.re = halfRoot := by simp [eighthTurn]

@[simp]
theorem eighthTurn_im : eighthTurn.im = halfRoot := by simp [eighthTurn]

@[simp]
theorem roundLens_re (z : ℂ) : (roundLens z).re = z.re := by simp [roundLens]

@[simp]
theorem roundLens_im (z : ℂ) : (roundLens z).im = z.im * lensScale z.re := by simp [roundLens]

/-- The pole of the Möbius map is more than two above the axis. -/
theorem moebius_denom_ne_zero {w : ℂ} (hw : |w.im| < 2) :
    (eighthTurn + 1) + (eighthTurn - 1) * w ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, eighthTurn_re, eighthTurn_im, one_re,
    one_im, zero_re, zero_im] at hr hi
  have h1 := halfRoot_pos
  have h2 := halfRoot_sq
  have key : (2 - 2 * halfRoot) * w.im = 2 * halfRoot := by
    linear_combination (-halfRoot) * hr + (halfRoot - 1) * hi + (-2 * w.im) * h2
  nlinarith [(abs_lt.1 hw).1, (abs_lt.1 hw).2]

/-- Between the two circles the Möbius map lands in the half disc, and the circles go to the axis
and to the unit circle. -/
theorem moebius_mem (w : ℂ) (hw : |w.im| < 2) :
    ((w.re ^ 2 + (w.im - 1) ^ 2 ≤ 2 → 0 ≤ (halfDiscMoebius w).im) ∧
      (w.re ^ 2 + (w.im + 1) ^ 2 ≤ 2 → ‖halfDiscMoebius w‖ ≤ 1)) ∧
    (w.re ^ 2 + (w.im - 1) ^ 2 = 2 → (halfDiscMoebius w).im = 0) ∧
      (w.re ^ 2 + (w.im + 1) ^ 2 = 2 → ‖halfDiscMoebius w‖ = 1) := by
  have hden := moebius_denom_ne_zero hw
  have hn : 0 < normSq ((eighthTurn + 1) + (eighthTurn - 1) * w) := normSq_pos.2 hden
  have h1 := halfRoot_pos
  have him : (halfDiscMoebius w).im * normSq ((eighthTurn + 1) + (eighthTurn - 1) * w) =
      2 * halfRoot * (2 - (w.re ^ 2 + (w.im - 1) ^ 2)) := by
    rw [halfDiscMoebius, div_im, sub_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne']
    simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, eighthTurn_re, eighthTurn_im, one_re,
      one_im]
    ring
  have hnorm : (1 - normSq (halfDiscMoebius w)) *
      normSq ((eighthTurn + 1) + (eighthTurn - 1) * w) =
        4 * halfRoot * (2 - (w.re ^ 2 + (w.im + 1) ^ 2)) := by
    rw [halfDiscMoebius, map_div₀, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, eighthTurn_re,
      eighthTurn_im, one_re, one_im]
    ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hn]
  · have : normSq (halfDiscMoebius w) ≤ 1 := by
      by_contra hneg
      nlinarith [mul_neg_of_neg_of_pos (show 1 - normSq (halfDiscMoebius w) < 0 by linarith) hn]
    rw [norm_def]
    exact Real.sqrt_le_one.2 this
  · rw [h, sub_self, mul_zero] at him
    exact (mul_eq_zero.1 him).resolve_right hn.ne'
  · rw [h, sub_self, mul_zero] at hnorm
    rw [norm_def, show normSq (halfDiscMoebius w) = 1 by
      linarith [(mul_eq_zero.1 hnorm).resolve_right hn.ne'], Real.sqrt_one]

/-- The chart's domain is open. -/
theorem isOpen_lensDomain : IsOpen lensDomain := by
  have hc : Continuous lensScale := continuous_const.div (by fun_prop) fun x => by positivity
  exact (isOpen_lt (continuous_re.pow 2) continuous_const).inter
    (isOpen_lt (continuous_im.mul (hc.comp continuous_re)).abs continuous_const)

/-- A point of the lens is in the domain, between the two circles after scaling. -/
theorem lensC_bounds {z : ℂ} (hz : z ∈ lensC) :
    z ∈ lensDomain ∧ (roundLens z).re ^ 2 + (|(roundLens z).im| + 1) ^ 2 ≤ 2 ∧
      (|z.im| = lensHeight z.re → (roundLens z).re ^ 2 + (|(roundLens z).im| + 1) ^ 2 = 2) := by
  have hz' : |z.im| ≤ (1 - z.re ^ 2) / 2 := hz
  have hx : z.re ^ 2 ≤ 1 := by linarith [abs_nonneg z.im]
  set k := √(2 - z.re ^ 2) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = 2 - z.re ^ 2 := Real.sq_sqrt (by linarith)
  have habs : |z.im * lensScale z.re| = |z.im| * (2 / (k + 1)) := by
    rw [abs_mul, abs_of_pos (lensScale_pos _)]
    rfl
  have heq : (1 - z.re ^ 2) / 2 * (2 / (k + 1)) = k - 1 := by
    field_simp
    linarith
  have hY : |z.im * lensScale z.re| ≤ k - 1 := by
    rw [habs, ← heq]
    exact mul_le_mul_of_nonneg_right hz' (by positivity)
  refine ⟨⟨by linarith, hY.trans_lt (by nlinarith)⟩, ?_, fun h => ?_⟩
  · rw [roundLens_re, roundLens_im]
    nlinarith [abs_nonneg (z.im * lensScale z.re)]
  · rw [roundLens_re, roundLens_im, habs, h, lensHeight, heq]
    nlinarith

/-- The chart lands in the half disc. -/
theorem lensToHalfDisc_mem {z : ℂ} (hz : z ∈ lensC) :
    0 ≤ (lensToHalfDisc z).im ∧ ‖lensToHalfDisc z‖ ≤ 1 := by
  obtain ⟨hdom, hb, -⟩ := lensC_bounds hz
  have hY : |(roundLens z).im| < 2 := by rw [roundLens_im]; exact hdom.2
  obtain ⟨⟨h1, h2⟩, -⟩ := moebius_mem (roundLens z) hY
  refine ⟨h1 ?_, h2 ?_⟩ <;>
    nlinarith [le_abs_self (roundLens z).im, neg_abs_le (roundLens z).im,
      sq_abs (roundLens z).im]

/-- The lower side goes to the axis. -/
theorem lensToHalfDisc_lower {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (lensToHalfDisc (lensBot x)).im = 0 := by
  obtain ⟨hdom, -, he⟩ := lensC_bounds (lensBot_mem hx)
  have hY : |(roundLens (lensBot x)).im| < 2 := by rw [roundLens_im]; exact hdom.2
  refine (moebius_mem _ hY).2.1 ?_
  have hneg : (roundLens (lensBot x)).im ≤ 0 := by
    rw [roundLens_im, lensBot_im]
    nlinarith [lensScale_pos (lensBot x).re, lensHeight_nonneg hx]
  have := he (by simp [abs_of_nonneg (lensHeight_nonneg hx)])
  rw [abs_of_nonpos hneg] at this
  linarith

/-- The upper side goes to the unit circle. -/
theorem lensToHalfDisc_upper {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖lensToHalfDisc (lensTop x)‖ = 1 := by
  obtain ⟨hdom, -, he⟩ := lensC_bounds (lensTop_mem hx)
  have hY : |(roundLens (lensTop x)).im| < 2 := by rw [roundLens_im]; exact hdom.2
  refine (moebius_mem _ hY).2.2 ?_
  have hpos : 0 ≤ (roundLens (lensTop x)).im := by
    rw [roundLens_im, lensTop_im]
    exact mul_nonneg (lensHeight_nonneg hx) (lensScale_pos _).le
  have := he (by simp [abs_of_nonneg (lensHeight_nonneg hx)])
  rw [abs_of_nonneg hpos] at this
  linarith

/-- The chart fixes the two corners. -/
theorem lensToHalfDisc_corners :
    lensToHalfDisc (-1) = -1 ∧ lensToHalfDisc 1 = 1 := by
  have h : eighthTurn ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [halfRoot_pos.ne'] at this
  constructor
  · have : roundLens (-1) = -1 := by apply Complex.ext <;> simp
    rw [lensToHalfDisc, halfDiscMoebius, this,
      show (eighthTurn + 1) + (eighthTurn - 1) * (-1) = 2 by ring,
      show (eighthTurn - 1) + (eighthTurn + 1) * (-1) = -2 by ring]
    norm_num
  · have : roundLens 1 = 1 := by apply Complex.ext <;> simp
    rw [lensToHalfDisc, halfDiscMoebius, this,
      show (eighthTurn + 1) + (eighthTurn - 1) * 1 = 2 * eighthTurn by ring,
      show (eighthTurn - 1) + (eighthTurn + 1) * 1 = 2 * eighthTurn by ring]
    exact div_self (mul_ne_zero two_ne_zero h)

/-- The chart is smooth near the lens. -/
theorem contDiffOn_lensToHalfDisc : ContDiffOn ℝ ∞ lensToHalfDisc lensDomain := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hpos : 0 < 2 - z.re ^ 2 := by linarith [hz.1]
  have hsc : ContDiffAt ℝ ∞ lensScale z.re :=
    contDiffAt_const.div
      (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos.ne').add contDiffAt_const)
      (by positivity)
  have hround : ContDiffAt ℝ ∞ roundLens z :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (Complex.imCLM.contDiff.contDiffAt.mul
          (hsc.comp z Complex.reCLM.contDiff.contDiffAt))).mul contDiffAt_const)
  have hm : ContDiffAt ℝ ∞ halfDiscMoebius (roundLens z) :=
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).mul
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv
        (moebius_denom_ne_zero (by show |(roundLens z).im| < 2; rw [roundLens_im]; exact hz.2))))
  exact hm.comp z hround

/-- The Jacobian of the chart is positive near the lens. -/
theorem planeDet_lensToHalfDisc_pos {z : ℂ} (hz : z ∈ lensDomain) :
    0 < planeDet (fderiv ℝ lensToHalfDisc z) := by
  have hden : (eighthTurn + 1) + (eighthTurn - 1) * roundLens z ≠ 0 :=
    moebius_denom_ne_zero (by rw [roundLens_im]; exact hz.2)
  have hd := ((hasDerivAt_id (roundLens z)).const_mul (eighthTurn + 1) |>.const_add
    (eighthTurn - 1)).div ((hasDerivAt_id (roundLens z)).const_mul (eighthTurn - 1) |>.const_add
    (eighthTurn + 1)) hden
  have hm : HasDerivAt halfDiscMoebius
      (4 * eighthTurn / ((eighthTurn + 1) + (eighthTurn - 1) * roundLens z) ^ 2) (roundLens z) := by
    refine hd.congr_deriv ?_
    simp only [id]
    ring
  set c : ℂ := 4 * eighthTurn / ((eighthTurn + 1) + (eighthTurn - 1) * roundLens z) ^ 2 with hc
  have hc0 : c ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (by norm_num) fun h => ?_) (pow_ne_zero _ hden)
    have := congrArg Complex.re h
    simp [halfRoot_pos.ne'] at this
  have hpos : 0 < 2 - z.re ^ 2 := by linarith [hz.1]
  have hsc : DifferentiableAt ℝ lensScale z.re :=
    (contDiffAt_const.div
      (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hpos.ne').add contDiffAt_const)
      (by positivity) : ContDiffAt ℝ ∞ lensScale z.re).differentiableAt (by simp)
  have hround : HasFDerivAt roundLens _ z :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (Complex.reCLM.hasFDerivAt (x := z))).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z ((Complex.imCLM.hasFDerivAt (x := z)).mul
        (hsc.hasDerivAt.comp_hasFDerivAt z (Complex.reCLM.hasFDerivAt (x := z))))).mul_const I)
  have hcomp : HasFDerivAt lensToHalfDisc _ z :=
    (hm.hasFDerivAt.restrictScalars ℝ).comp z hround
  rw [hcomp.fderiv, planeDet_comp]
  refine mul_pos ?_ ?_
  · have h2 : 0 < normSq c := normSq_pos.2 hc0
    rw [normSq_apply] at h2
    simpa [planeDet, ← hc] using h2
  · simpa [planeDet] using lensScale_pos z.re

end BorderedFloer.CurveFloer

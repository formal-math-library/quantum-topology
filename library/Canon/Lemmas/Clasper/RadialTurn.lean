/-
A squeeze of the plane about a point, with a turn.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Monotone.Union
import Mathlib.RingTheory.Complex

/-!
# A squeeze of the plane with a turn

The map `Clasper.LeafSqueeze.radialTurn α` of the plane sends the circle of radius `r` to the circle of radius
`r + 4/5 · w r · (1 - r)`, where the weight `w` is `1` on `[9/20, 29/10]` and `0` outside
`(1/5, 16/5)`, and turns it by the angle `α` for `r ≤ 3/2` and not at all for `r ≥ 39/20`.  So it
is affine in the radius where the leaves of a clasper live, it fixes the unit circle up to the
turn, and it is the identity outside the disc of radius `16/5`.

## Main results

* `Clasper.LeafSqueeze.contDiff_radialTurn`,
  `Clasper.LeafSqueeze.injective_radialTurn`, `Clasper.LeafSqueeze.det_fderiv_radialTurn_pos`: it is an injective smooth map that preserves orientation.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Clasper.LeafSqueeze

/-- The weight of the squeeze at radius `r`. -/
def turnWeight (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 1 / 5) * 4) * Real.smoothTransition ((16 / 5 - r) * (10 / 3))

/-- The radius of the image of the circle of radius `r`. -/
def turnRadius (r : ℝ) : ℝ := r + 4 / 5 * turnWeight r * (1 - r)

/-- The factor by which the circle of radius `r` is scaled. -/
def turnScale (r : ℝ) : ℝ := 1 + 4 / 5 * turnWeight r * (r⁻¹ - 1)

/-- The angle by which the circle of radius `r` is turned. -/
def turnAngle (α r : ℝ) : ℝ := α * Real.smoothTransition ((39 / 20 - r) * (20 / 9))

/-- The complex factor at radius `r`. -/
def turnFactor (α r : ℝ) : ℂ := (turnScale r : ℂ) * Complex.exp (turnAngle α r * Complex.I)

/-- The squeeze of the plane about the origin with a turn by `α` near it. -/
def radialTurn (α : ℝ) (z : ℂ) : ℂ := turnFactor α ‖z‖ * z

theorem turnWeight_eq_zero_of_le {r : ℝ} (h : r ≤ 1 / 5) : turnWeight r = 0 := by
  rw [turnWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem turnWeight_eq_zero_of_ge {r : ℝ} (h : 16 / 5 ≤ r) : turnWeight r = 0 := by
  rw [turnWeight, Real.smoothTransition.zero_of_nonpos (x := (16 / 5 - r) * (10 / 3))
    (by linarith), mul_zero]

theorem turnWeight_eq_one {r : ℝ} (h : 9 / 20 ≤ r) (h' : r ≤ 29 / 10) : turnWeight r = 1 := by
  rw [turnWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem turnWeight_nonneg (r : ℝ) : 0 ≤ turnWeight r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem turnWeight_le_one (r : ℝ) : turnWeight r ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem turnRadius_eq {r : ℝ} (h : 9 / 20 ≤ r) (h' : r ≤ 29 / 10) :
    turnRadius r = 4 / 5 + r / 5 := by
  rw [turnRadius, turnWeight_eq_one h h']; ring

/-- The radius of the image increases at least by a fifth of the increase of the radius. -/
theorem monotone_turnRadius_sub : Monotone fun r => turnRadius r - r / 5 := by
  have e : ∀ r, turnRadius r - r / 5 = 4 / 5 * (1 - (1 - r) * (1 - turnWeight r)) := fun r => by
    rw [turnRadius]; ring
  refine MonotoneOn.Iic_union_Ici (a := (1 : ℝ)) (fun a ha b hb hab => ?_) fun a ha b hb hab => ?_
  · simp only [e]
    have hw : turnWeight a ≤ turnWeight b := by
      rw [turnWeight, turnWeight,
        Real.smoothTransition.one_of_one_le (x := (16 / 5 - a) * (10 / 3))
          (by rw [mem_Iic] at ha; linarith),
        Real.smoothTransition.one_of_one_le (x := (16 / 5 - b) * (10 / 3))
          (by rw [mem_Iic] at hb; linarith), mul_one, mul_one]
      exact Real.smoothTransition.monotone (by linarith)
    have : (1 - b) * (1 - turnWeight b) ≤ (1 - a) * (1 - turnWeight a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [turnWeight_le_one b])
        (by rw [mem_Iic] at ha; linarith)
    linarith
  · simp only [e]
    have hw : turnWeight b ≤ turnWeight a := by
      rw [turnWeight, turnWeight,
        Real.smoothTransition.one_of_one_le (x := (a - 1 / 5) * 4)
          (by rw [mem_Ici] at ha; linarith),
        Real.smoothTransition.one_of_one_le (x := (b - 1 / 5) * 4)
          (by rw [mem_Ici] at hb; linarith), one_mul, one_mul]
      exact Real.smoothTransition.monotone (by linarith)
    have : (a - 1) * (1 - turnWeight a) ≤ (b - 1) * (1 - turnWeight b) :=
      mul_le_mul (by linarith) (by linarith) (by linarith [turnWeight_le_one a])
        (by rw [mem_Ici] at hb; linarith)
    linarith

theorem strictMono_turnRadius : StrictMono turnRadius := fun a b hab => by
  have := monotone_turnRadius_sub hab.le
  simp only at this
  linarith

theorem turnScale_mul {r : ℝ} (hr : r ≠ 0) : turnScale r * r = turnRadius r := by
  rw [turnScale, turnRadius]; field_simp

theorem turnScale_pos {r : ℝ} (hr : 0 ≤ r) : 0 < turnScale r := by
  rcases hr.eq_or_lt with rfl | h
  · simp [turnScale, turnWeight_eq_zero_of_le (r := 0) (by norm_num)]
  · have h' : 0 < turnRadius r := by
      have := strictMono_turnRadius h
      rwa [show turnRadius 0 = 0 by
        simp [turnRadius, turnWeight_eq_zero_of_le (r := 0) (by norm_num)]] at this
    rw [← turnScale_mul h.ne'] at h'
    exact pos_of_mul_pos_left h' h.le

theorem norm_radialTurn (α : ℝ) (z : ℂ) : ‖radialTurn α z‖ = turnRadius ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [radialTurn, turnRadius, turnWeight_eq_zero_of_le (r := 0) (by norm_num)]
  · rw [radialTurn, turnFactor, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg (turnScale_pos (norm_nonneg z)).le, mul_one,
      turnScale_mul (norm_ne_zero_iff.2 hz)]

theorem turnFactor_ne_zero (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : turnFactor α r ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (turnScale_pos hr).ne') (Complex.exp_ne_zero _)

theorem injective_radialTurn (α : ℝ) : Function.Injective (radialTurn α) := fun z z' h => by
  have hn : turnRadius ‖z‖ = turnRadius ‖z'‖ := by
    rw [← norm_radialTurn α, h, norm_radialTurn]
  have hr := strictMono_turnRadius.injective hn
  rw [radialTurn, radialTurn, hr] at h
  exact mul_left_cancel₀ (turnFactor_ne_zero α (norm_nonneg z')) h

theorem radialTurn_eq_self (α : ℝ) {z : ℂ} (h : 16 / 5 ≤ ‖z‖) : radialTurn α z = z := by
  rw [radialTurn, turnFactor, turnScale, turnWeight_eq_zero_of_ge h, turnAngle,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem radialTurn_norm_lt (α : ℝ) {z : ℂ} (h : ‖z‖ < 16 / 5) : ‖radialTurn α z‖ < 16 / 5 := by
  rw [norm_radialTurn]
  refine (strictMono_turnRadius h).trans_le (le_of_eq ?_)
  simp [turnRadius, turnWeight_eq_zero_of_ge (r := 16 / 5) le_rfl]

/-- On the circles of radius between `9/20` and `3/2` the map scales and turns by `α`. -/
theorem radialTurn_inner (α : ℝ) {z : ℂ} (h : 9 / 20 ≤ ‖z‖) (h' : ‖z‖ ≤ 3 / 2) :
    radialTurn α z =
      (((4 / 5 + ‖z‖ / 5) / ‖z‖ : ℝ) : ℂ) * Complex.exp (α * Complex.I) * z := by
  have hz : ‖z‖ ≠ 0 := by linarith
  rw [radialTurn, turnFactor, turnAngle, Real.smoothTransition.one_of_one_le (by linarith),
    mul_one, ← turnRadius_eq h (by linarith), ← turnScale_mul hz, mul_div_cancel_right₀ _ hz]

/-- Outside the disc of radius `39/20` the map moves points towards the origin along rays, as
long as the radius is at least `1`. -/
theorem radialTurn_outer (α : ℝ) {z : ℂ} (h : 39 / 20 ≤ ‖z‖) :
    radialTurn α z = (turnScale ‖z‖ : ℂ) * z ∧ 0 ≤ turnScale ‖z‖ ∧ turnScale ‖z‖ ≤ 1 := by
  refine ⟨?_, (turnScale_pos (norm_nonneg z)).le, ?_⟩
  · rw [radialTurn, turnFactor, turnAngle, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [turnScale]
    have h1 : ‖z‖⁻¹ - 1 ≤ 0 := sub_nonpos.2 (inv_le_one_of_one_le₀ (by linarith))
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (turnWeight_nonneg ‖z‖) h1]

theorem contDiff_turnWeight : ContDiff ℝ ∞ turnWeight :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))

theorem contDiffAt_turnFactor (α : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (turnFactor α) r := by
  have h1 : ContDiffAt ℝ ∞ turnScale r :=
    contDiffAt_const.add ((contDiffAt_const.mul contDiff_turnWeight.contDiffAt).mul
      ((contDiffAt_inv ℝ hr).sub contDiffAt_const))
  have h2 : ContDiff ℝ ∞ (turnAngle α) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).mul contDiff_const))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r h1).mul
    (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)).contDiffAt

theorem radialTurn_eventuallyEq_zero (α : ℝ) :
    radialTurn α =ᶠ[𝓝 0] fun z => Complex.exp (α * Complex.I) * z := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 5 by norm_num)] with z hz
  rw [mem_ball_zero_iff] at hz
  rw [radialTurn, turnFactor, turnScale, turnWeight_eq_zero_of_le hz.le, turnAngle,
    Real.smoothTransition.one_of_one_le (by linarith)]
  simp

theorem contDiff_radialTurn (α : ℝ) : ContDiff ℝ ∞ (radialTurn α) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact (contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq
      (radialTurn_eventuallyEq_zero α)
  · exact ((contDiffAt_turnFactor α (norm_ne_zero_iff.2 hz)).comp z
      (contDiffAt_norm ℝ hz)).mul contDiffAt_id

/-- The determinant of `v ↦ g v + Re (conj z v) u` on the plane. -/
theorem det_mul_add_smulRight (g u z : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ g +
        (innerSL ℝ z).smulRight u : ℂ →L[ℝ] ℂ).det =
      Complex.normSq g + ((starRingEnd ℂ) z * ((starRingEnd ℂ) g * u)).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.normSq_apply, Complex.inner]
  ring

theorem det_fderiv_radialTurn_pos (α : ℝ) (z : ℂ) : 0 < (fderiv ℝ (radialTurn α) z).det := by
  rcases eq_or_ne z 0 with rfl | hz
  · have e : fderiv ℝ (radialTurn α) 0 =
        ContinuousLinearMap.mul ℝ ℂ (Complex.exp (α * Complex.I)) +
          (innerSL ℝ (0 : ℂ)).smulRight 0 := by
      rw [(radialTurn_eventuallyEq_zero α).fderiv_eq]
      rw [show (fun z => Complex.exp (α * Complex.I) * z) =
          ⇑(ContinuousLinearMap.mul ℝ ℂ (Complex.exp (α * Complex.I))) from rfl,
        ContinuousLinearMap.fderiv]
      simp
    rw [e, det_mul_add_smulRight, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz
  set g' := deriv (turnFactor α) r with hg'
  have hg : HasDerivAt (turnFactor α) g' r :=
    ((contDiffAt_turnFactor α hr0.ne').differentiableAt (by simp)).hasDerivAt
  have hn : HasFDerivAt (fun v : ℂ => ‖v‖) (r⁻¹ • innerSL ℝ z) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
    have e : (fun v : ℂ => √(‖v‖ ^ 2)) = fun v => ‖v‖ :=
      funext fun v => Real.sqrt_sq (norm_nonneg v)
    rw [e, Real.sqrt_sq (norm_nonneg z), ← hr] at h
    refine h.congr_fderiv ?_
    ext v
    simp
    field_simp
  have hd : HasFDerivAt (radialTurn α) (ContinuousLinearMap.mul ℝ ℂ (turnFactor α r) +
      (innerSL ℝ z).smulRight ((r⁻¹ : ℂ) * g' * z)) z := by
    refine ((hg.hasFDerivAt.comp z hn).mul (hasFDerivAt_id z)).congr_fderiv ?_
    ext v
    simp [← hr]
    ring
  rw [hd.fderiv, det_mul_add_smulRight]
  -- the derivative of the radius is positive
  have hsd : DifferentiableAt ℝ turnScale r := by
    have h : ContDiffAt ℝ ∞ turnScale r :=
      contDiffAt_const.add ((contDiffAt_const.mul contDiff_turnWeight.contDiffAt).mul
        ((contDiffAt_inv ℝ hr0.ne').sub contDiffAt_const))
    exact h.differentiableAt (by simp)
  have had : DifferentiableAt ℝ (turnAngle α) r :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).mul contDiff_const))).differentiable
        (n := ∞) (by simp) r)
  have hR : HasDerivAt turnRadius (deriv turnScale r * r + turnScale r) r := by
    have h := hsd.hasDerivAt.mul (hasDerivAt_id r)
    simp only [id, mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hr0.ne'] with s hs
    exact (turnScale_mul hs).symm
  have hpos : 1 / 5 ≤ deriv turnScale r * r + turnScale r := by
    have h := monotone_turnRadius_sub.deriv_nonneg (x := r)
    have h2 : HasDerivAt (fun s => turnRadius s - s / 5)
        (deriv turnScale r * r + turnScale r - 1 / 5) r :=
      hR.sub ((hasDerivAt_id r).div_const 5)
    rw [h2.deriv] at h
    linarith
  have hg'v : g' = (((deriv turnScale r : ℝ) : ℂ) + turnScale r * ((deriv (turnAngle α) r : ℝ) : ℂ) * Complex.I) *
      Complex.exp (turnAngle α r * Complex.I) := by
    rw [hg']
    refine HasDerivAt.deriv ?_
    refine ((hsd.hasDerivAt.ofReal_comp).mul
      ((had.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp)).congr_deriv ?_
    ring
  have hE : (starRingEnd ℂ) (Complex.exp (turnAngle α r * Complex.I)) *
      Complex.exp (turnAngle α r * Complex.I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  have hz2 : (starRingEnd ℂ) z * z = (r : ℂ) ^ 2 := by rw [Complex.conj_mul', hr]
  have key : ((starRingEnd ℂ) z * ((starRingEnd ℂ) (turnFactor α r) * ((r⁻¹ : ℂ) * g' * z))) =
      ((r * turnScale r * deriv turnScale r : ℝ) : ℂ) +
        ((r * turnScale r * (turnScale r * deriv (turnAngle α) r) : ℝ) : ℂ) * Complex.I := by
    rw [hg'v, turnFactor, map_mul, Complex.conj_ofReal]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    calc _ = (turnScale r : ℂ) * (r : ℂ)⁻¹ * ((starRingEnd ℂ) z * z) *
          ((starRingEnd ℂ) (Complex.exp (turnAngle α r * Complex.I)) *
            Complex.exp (turnAngle α r * Complex.I)) *
          (((deriv turnScale r : ℝ) : ℂ) + turnScale r * ((deriv (turnAngle α) r : ℝ) : ℂ) * Complex.I) := by ring
      _ = _ := by rw [hz2, hE]; push_cast; field_simp
  rw [key, turnFactor, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp
  nlinarith [turnScale_pos hr0.le]

end Clasper.LeafSqueeze

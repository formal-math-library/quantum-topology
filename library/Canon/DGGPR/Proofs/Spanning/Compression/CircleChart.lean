/-
A chart about the standing circle into the thin tube.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.ThinTube
import Canon.Lemmas.CGP.Modification.UnknotDiagram
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The standing circle drawn along the new core

The polar coordinates about the axis of the standing circle, followed by the coordinates about the
new core, embed a neighbourhood of the circle into the thin tube, keep orientations and carry the
circle to the core with the first coordinate direction as framing.

## Main definitions

* `DGGPR.Spanning.circleNhd`, `DGGPR.Spanning.BandSurgery.circleChart`.

## Main results

* `DGGPR.Spanning.BandSurgery.preservesAt_circleChart`.
* `DGGPR.Spanning.BandSurgery.circleChart_angleCurve`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function BordismB Filter
open CGP.StandingUnknot (angleCurve circle)

noncomputable section

universe u

namespace DGGPR.Spanning

/-- The position of a point of space in the plane of the standing circle, about its centre. -/
def planeCoord (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨p.2.1 - 1 / 2, p.2.2 - 1 / 2⟩

/-- A neighbourhood of the standing circle. -/
def circleNhd : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1 - 1 / 2| < 1 / 8 ∧ |‖planeCoord p‖ - 1 / 4| < 1 / 8}

theorem continuous_planeCoord : Continuous planeCoord := by
  have : planeCoord = fun p => ((p.2.1 - 1 / 2 : ℝ) : ℂ) + (p.2.2 - 1 / 2 : ℝ) * Complex.I :=
    funext fun p => Complex.ext (by simp [planeCoord]) (by simp [planeCoord])
  rw [this]
  fun_prop

theorem isOpen_circleNhd : IsOpen circleNhd :=
  (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt ((continuous_planeCoord.norm.sub continuous_const).abs) continuous_const)

theorem planeCoord_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) : planeCoord p ≠ 0 := fun h => by
  have := hp.2
  rw [h, norm_zero] at this
  norm_num at this

theorem planeCoord_angleCurve (θ : ℝ) (t : ℝ) :
    planeCoord (angleCurve θ + (t, 0, 0)) = (1 / 4 : ℝ) * Circle.exp θ := by
  refine Complex.ext ?_ ?_ <;>
    simp [planeCoord, angleCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Circle.coe_exp] <;> ring

theorem angleCurve_add_mem_circleNhd (θ : ℝ) {t : ℝ} (ht : |t| < 1 / 8) :
    angleCurve θ + (t, 0, 0) ∈ circleNhd := by
  refine ⟨by simpa [angleCurve] using ht, ?_⟩
  rw [planeCoord_angleCurve, norm_mul, Complex.norm_real, Circle.norm_coe]
  norm_num

theorem circle_subset_circleNhd : circle ⊆ circleNhd := fun p hp => by
  obtain ⟨θ, -, rfl⟩ := CGP.StandingUnknot.exists_angle hp
  have h := angleCurve_add_mem_circleNhd θ (t := 0) (by norm_num)
  rwa [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at h

/-- Space turned about the axis of the circle. -/
def turnMap (θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 1 / 2, Real.cos θ * (p.2.1 - 1 / 2) + Real.sin θ * (p.2.2 - 1 / 2),
    Real.cos θ * (p.2.2 - 1 / 2) - Real.sin θ * (p.2.1 - 1 / 2))

/-- Polar coordinates on a half space, the angle counted from `θ`. -/
def polarMap (θ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (θ + Real.arctan (p.2.2 / p.2.1), p.1, √(p.2.1 ^ 2 + p.2.2 ^ 2) - 1 / 4)

theorem contDiff_turnMap (θ : ℝ) : ContDiff ℝ ∞ (turnMap θ) := by
  unfold turnMap
  fun_prop

theorem contDiffAt_polarMap (θ : ℝ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    ContDiffAt ℝ ∞ (polarMap θ) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) p := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) p := by fun_prop
  exact (contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp p
    (h2.div h1 hp.ne'))).prodMk (contDiffAt_fst.prodMk
      ((((h1.pow 2).add (h2.pow 2)).sqrt (by positivity)).sub contDiffAt_const))

theorem preservesAt_turnMap (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      (turnMap θ) p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hX := (X.hasFDerivAt (x := p)).sub_const (1 / 2)
  have hY := (Y.hasFDerivAt (x := p)).sub_const (1 / 2)
  have hZ := (Z.hasFDerivAt (x := p)).sub_const (1 / 2)
  have h : HasFDerivAt (turnMap θ) _ p := hX.prodMk
    (((hY.const_mul (Real.cos θ)).add (hZ.const_mul (Real.sin θ))).prodMk
      ((hZ.const_mul (Real.cos θ)).sub (hY.const_mul (Real.sin θ))))
  rw [h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z, ← pow_two]

theorem preservesAt_polarMap (θ : ℝ) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation)
      (polarMap θ) p := by
  refine RibbonGraphB.preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hX : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) X p := X.hasFDerivAt
  have hY : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) Y p := Y.hasFDerivAt
  have hZ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) Z p := Z.hasFDerivAt
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p hY
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (θ + Real.arctan (q.2.2 * q.2.1⁻¹), q.1,
      √(q.2.1 * q.2.1 + q.2.2 * q.2.2) - 1 / 4)) _ p :=
    (((hZ.mul hi).arctan).const_add θ).prodMk
      (hX.prodMk ((((hY.mul hY).add (hZ.mul hZ)).sqrt
        (ne_of_gt (by simp only [Pi.add_apply, Pi.mul_apply]; nlinarith))).sub_const (1 / 4)))
  rw [show polarMap θ = fun q : ℝ × ℝ × ℝ => (θ + Real.arctan (q.2.2 * q.2.1⁻¹), q.1,
      √(q.2.1 * q.2.1 + q.2.2 * q.2.2) - 1 / 4) from
    funext fun q => by simp [polarMap, div_eq_mul_inv, pow_two], h.fderiv]
  simp [RibbonGraphB.det3, X, Y, Z]
  have hr : 0 < (√(p.2.1 * p.2.1 + p.2.2 * p.2.2))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by nlinarith))
  have hk : 0 < (1 + (p.2.2 * p.2.1⁻¹) ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ p.2.2 ^ 2 * (p.2.1 ^ 2)⁻¹ := by positivity
  refine lt_of_lt_of_eq (mul_pos (mul_pos hr hk) (add_pos_of_pos_of_nonneg one_pos h2)) ?_
  field_simp
  ring

namespace BandSurgery

variable {C : Type u} {S : DecoratedSurface C} (B : BandSurgery S)

/-- The chart of the circle. -/
def circleChart (p : ℝ × ℝ × ℝ) : B.manifold.carrier :=
  B.coreMap ((planeCoord p).arg, p.1 - 1 / 2, ‖planeCoord p‖ - 1 / 4)

/-- Coordinates along the core that differ by full turns give one point. -/
theorem coreMap_congr_angle {φ φ' : ℝ} (h : (φ : Real.Angle) = φ') (v : ℝ × ℝ) :
    B.coreMap (φ, v) = B.coreMap (φ', v) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  refine B.coreMap_eq_iff.2 ⟨⟨(B.sign : ℤ) * k, ?_⟩, rfl⟩
  rw [Int.cast_mul, sense]
  linear_combination ((B.sign : ℤ) : ℝ) * hk

/-- Near a point the chart is the turn, polar coordinates and the coordinates about the core. -/
theorem circleChart_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    0 < (turnMap (planeCoord p).arg p).2.1 ∧
      B.circleChart =ᶠ[𝓝 p]
        B.coreMap ∘ polarMap (planeCoord p).arg ∘ turnMap (planeCoord p).arg := by
  set θ := (planeCoord p).arg with hθ
  have hne := planeCoord_ne_zero hp
  have hpos : 0 < (turnMap θ p).2.1 := by
    have h1 : Real.cos θ = (planeCoord p).re / ‖planeCoord p‖ := Complex.cos_arg hne
    have h2 : Real.sin θ = (planeCoord p).im / ‖planeCoord p‖ := Complex.sin_arg _
    have hn : 0 < ‖planeCoord p‖ := norm_pos_iff.2 hne
    show 0 < Real.cos θ * (planeCoord p).re + Real.sin θ * (planeCoord p).im
    rw [h1, h2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    refine div_pos ?_ hn
    have := Complex.normSq_pos.2 hne
    rwa [Complex.normSq_apply] at this
  refine ⟨hpos, ?_⟩
  filter_upwards [(isOpen_lt continuous_const
    (contDiff_turnMap θ).continuous.snd.fst).mem_nhds hpos] with q hq
  set v : ℂ := ⟨(turnMap θ q).2.1, (turnMap θ q).2.2⟩ with hv
  have hv0 : v ≠ 0 := fun e => hq.ne' (congrArg Complex.re e)
  have hq' : planeCoord q = (Circle.exp θ : ℂ) * v := by
    refine Complex.ext ?_ ?_ <;>
      simp [hv, planeCoord, turnMap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Circle.coe_exp]
    · linear_combination -(q.2.1 - 1 / 2) * Real.sin_sq_add_cos_sq θ
    · linear_combination -(q.2.2 - 1 / 2) * Real.sin_sq_add_cos_sq θ
  have harg : v.arg = Real.arctan ((turnMap θ q).2.2 / (turnMap θ q).2.1) := by
    have habs := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq) :
      |v.arg| < π / 2)
    rw [show (turnMap θ q).2.2 / (turnMap θ q).2.1 = v.im / v.re from rfl, ← Complex.tan_arg,
      Real.arctan_tan habs.1 habs.2]
  have hangle : ((planeCoord q).arg : Real.Angle) =
      ((θ + Real.arctan ((turnMap θ q).2.2 / (turnMap θ q).2.1) : ℝ) : Real.Angle) := by
    rw [hq', Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hv0, harg, Real.Angle.coe_add,
      Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  have hn : ‖planeCoord q‖ = √((turnMap θ q).2.1 ^ 2 + (turnMap θ q).2.2 ^ 2) := by
    rw [hq', norm_mul, Circle.norm_coe, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  rw [circleChart, B.coreMap_congr_angle hangle, hn]
  rfl

theorem contMDiffAt_circleChart {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.circleChart p := by
  obtain ⟨hpos, he⟩ := B.circleChart_eventuallyEq hp
  exact (B.contMDiff_coreMap.contMDiffAt.comp p ((contDiffAt_polarMap _ hpos).comp p
    (contDiff_turnMap _).contDiffAt).contMDiffAt).congr_of_eventuallyEq he

theorem preservesAt_circleChart {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      B.manifold.orientation B.circleChart p := by
  obtain ⟨hpos, he⟩ := B.circleChart_eventuallyEq hp
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm
  exact (B.preservesAt_coreMap _).comp
    ((preservesAt_polarMap _ hpos).comp (preservesAt_turnMap _ p)
      ((contDiffAt_polarMap _ hpos).differentiableAt (by simp)).mdifferentiableAt
      ((contDiff_turnMap _).differentiable (by simp) p).mdifferentiableAt)
    (B.contMDiff_coreMap.mdifferentiableAt (by simp))
    ((((contDiffAt_polarMap _ hpos).comp p (contDiff_turnMap _).contDiffAt).differentiableAt
      (by simp)).mdifferentiableAt)

theorem injOn_circleChart : InjOn B.circleChart circleNhd := fun p _ q _ h => by
  obtain ⟨⟨m, hm⟩, h2⟩ := B.coreMap_eq_iff.1 h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  change p.1 - 1 / 2 = q.1 - 1 / 2 at h2
  change ‖planeCoord p‖ - 1 / 4 = ‖planeCoord q‖ - 1 / 4 at h3
  change B.sense * (planeCoord p).arg = B.sense * (planeCoord q).arg + m * (2 * π) at hm
  have harg : (planeCoord p).arg = (planeCoord q).arg := by
    rw [← Complex.arg_coe_angle_eq_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨(B.sign : ℤ) * m, ?_⟩
    rw [Int.cast_mul, show ((B.sign : ℤ) : ℝ) = B.sense from rfl]
    linear_combination B.sense * hm -
      ((planeCoord p).arg - (planeCoord q).arg) * B.sense_mul_self
  have e := Complex.ext_norm_arg (by linarith) harg
  exact Prod.ext (by linarith) (Prod.ext (by simpa [planeCoord] using congrArg Complex.re e)
    (by simpa [planeCoord] using congrArg Complex.im e))

theorem circleChart_mem_thinTube {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    B.circleChart p ∈ B.thinTube := by
  refine B.coreMap_mem_thinTube ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  show |p.1 - 1 / 2| + |‖planeCoord p‖ - 1 / 4| ≤ 1 / 4
  linarith [hp.1, hp.2]

/-- The circle, moved along the first coordinate, follows the core. -/
theorem circleChart_angleCurve (θ t : ℝ) :
    B.circleChart (angleCurve θ + (t, 0, 0)) = B.coreMap (θ, t, 0) := by
  have h : ((planeCoord (angleCurve θ + (t, 0, 0))).arg : Real.Angle) = θ := by
    rw [planeCoord_angleCurve, Complex.arg_real_mul _ (by norm_num), Circle.coe_exp,
      Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  rw [circleChart, B.coreMap_congr_angle h, planeCoord_angleCurve, norm_mul, Complex.norm_real,
    Circle.norm_coe]
  norm_num [angleCurve]

end BandSurgery

end DGGPR.Spanning

end

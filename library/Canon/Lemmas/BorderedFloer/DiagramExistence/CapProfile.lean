/-
The profile of the cap over the marked disc.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The profile of the cap

The middle surface comes down to the marked circle along a graph over the radius: the height
rises smoothly and strictly from zero at the radius one half to the middle value at five eighths
and stays there.  The radius is taken from the parameter by a strictly increasing smooth function
which is one half at zero and a fixed multiple of the parameter from seventeen eighteenths on.

## Main definitions

* `BorderedFloer.capHeight`, `BorderedFloer.capRadius`, `BorderedFloer.capPolar`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace BorderedFloer

/-- The height of the cap over a radius. -/
def capHeight (c ρ : ℝ) : ℝ :=
  c * (1 - expNegInvGlue (5 / 8 - ρ) / expNegInvGlue (1 / 8))

/-- The radius of a parameter. -/
def capRadius (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (18 * s - 16)) * (1 / 2 + s / 8) +
    Real.smoothTransition (18 * s - 16) * (11 / 16 * s)

theorem contDiff_capHeight (c : ℝ) : ContDiff ℝ ∞ (capHeight c) :=
  contDiff_const.mul (contDiff_const.sub
    ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _))

@[simp]
theorem capHeight_half (c : ℝ) : capHeight c (1 / 2) = 0 := by
  rw [capHeight, show (5 : ℝ) / 8 - 1 / 2 = 1 / 8 by norm_num,
    div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne', sub_self, mul_zero]

/-- From five eighths on the height is the middle value. -/
theorem capHeight_of_le (c : ℝ) {ρ : ℝ} (h : 5 / 8 ≤ ρ) : capHeight c ρ = c := by
  rw [capHeight, expNegInvGlue.zero_of_nonpos (by linarith), zero_div, sub_zero, mul_one]

theorem expNegInvGlue_strictMonoOn : StrictMonoOn expNegInvGlue (Ici 0) := fun a ha b hb h => by
  have hb0 : 0 < b := ha.out.trans_lt h
  rcases ha.out.eq_or_lt with rfl | ha0
  · rw [expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hb0
  · rw [expNegInvGlue, expNegInvGlue, if_neg (not_le.2 ha0), if_neg (not_le.2 hb0)]
    exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ ha0 h))

/-- Up to five eighths the height rises strictly. -/
theorem capHeight_strictMonoOn {c : ℝ} (hc : 0 < c) : StrictMonoOn (capHeight c) (Iic (5 / 8)) :=
  fun a ha b hb h => by
    have h1 := expNegInvGlue_strictMonoOn (show (0 : ℝ) ≤ 5 / 8 - b by linarith [hb.out])
      (show (0 : ℝ) ≤ 5 / 8 - a by linarith [ha.out]) (by linarith)
    have h2 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 8 by norm_num)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left ((div_lt_div_iff_of_pos_right h2).2 h1) 1) hc

/-- The height over the radii beyond one half. -/
theorem capHeight_mem {c : ℝ} (hc : 0 < c) {ρ : ℝ} (h : 1 / 2 < ρ) :
    capHeight c ρ ∈ Ioc 0 c := by
  rcases le_or_gt (5 / 8 : ℝ) ρ with h' | h'
  · rw [capHeight_of_le c h']; exact ⟨hc, le_rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [← capHeight_half c]
      exact capHeight_strictMonoOn hc (show (1 / 2 : ℝ) ∈ Iic (5 / 8) by norm_num) h'.le h
    · exact ((capHeight_strictMonoOn hc h'.le self_mem_Iic h').trans_eq
        (capHeight_of_le c le_rfl)).le

theorem capRadius_zero : capRadius 0 = 1 / 2 := by
  rw [capRadius, Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring

/-- From seventeen eighteenths on the radius is proportional to the parameter. -/
theorem capRadius_of_le {s : ℝ} (h : 17 / 18 ≤ s) : capRadius s = 11 / 16 * s := by
  rw [capRadius, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius := by
  have hT : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (18 * s - 16) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub hT).mul (contDiff_const.add (contDiff_id.div_const _))).add
    (hT.mul (contDiff_const.mul contDiff_id))

/-- The radius increases with positive derivative. -/
theorem deriv_capRadius_pos (s : ℝ) : 0 < deriv capRadius s := by
  set T : ℝ → ℝ := fun s => Real.smoothTransition (18 * s - 16)
  have hTd : DifferentiableAt ℝ T s := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable
      (n := ∞) (by simp) s
  have hT' := hTd.hasDerivAt
  have h : HasDerivAt capRadius
      ((1 - T s) / 8 + T s * (11 / 16) + deriv T s * (9 / 16 * s - 1 / 2)) s :=
    (((hT'.const_sub 1).mul (((hasDerivAt_id s).div_const 8).const_add (1 / 2))).add
      (hT'.mul ((hasDerivAt_id s).const_mul (11 / 16)))).congr_deriv (by simp [T]; ring)
  rw [h.deriv]
  have hmono : 0 ≤ deriv T s := Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have h0 := Real.smoothTransition.nonneg (18 * s - 16)
  have h1 := Real.smoothTransition.le_one (18 * s - 16)
  have hlast : 0 ≤ deriv T s * (9 / 16 * s - 1 / 2) := by
    rcases le_or_gt (8 / 9 : ℝ) s with hs | hs
    · exact mul_nonneg hmono (by linarith)
    · have : T =ᶠ[nhds s] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds hs] with u hu
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this.deriv_eq, deriv_const, zero_mul]
  nlinarith

theorem capRadius_strictMono : StrictMono capRadius :=
  strictMono_of_deriv_pos deriv_capRadius_pos

/-- The radii of the parameters between zero and one. -/
theorem capRadius_mem {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) :
    capRadius s ∈ Ioo (1 / 2 : ℝ) (11 / 16) := by
  refine ⟨capRadius_zero ▸ capRadius_strictMono h.1, (capRadius_strictMono h.2).trans_eq ?_⟩
  rw [capRadius_of_le (by norm_num)]
  norm_num

/-- The point in the direction of `u` at the radius of its length. -/
def capPolar (u : ℂ) : ℂ :=
  (capRadius ‖u‖ / ‖u‖) • u

theorem norm_capPolar {u : ℂ} (hu : u ≠ 0) : ‖capPolar u‖ = capRadius ‖u‖ := by
  have h : 0 ≤ capRadius ‖u‖ := le_trans (by norm_num)
    (capRadius_zero ▸ capRadius_strictMono.monotone (norm_nonneg u))
  rw [capPolar, norm_smul, Real.norm_of_nonneg (div_nonneg h (norm_nonneg u)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]

/-- From seventeen eighteenths on the point is the multiple of the parameter. -/
theorem capPolar_of_le {u : ℂ} (hu : 17 / 18 ≤ ‖u‖) : capPolar u = (11 / 16 : ℝ) • u := by
  rw [capPolar, capRadius_of_le hu, mul_div_assoc, div_self (by linarith), mul_one]

theorem capPolar_injOn : InjOn capPolar {(0 : ℂ)}ᶜ := fun u hu u' hu' h => by
  have hn := capRadius_strictMono.injective
    (by rw [← norm_capPolar hu, ← norm_capPolar hu', h] : capRadius ‖u‖ = capRadius ‖u'‖)
  have hne : capRadius ‖u'‖ / ‖u'‖ ≠ 0 := by
    refine div_ne_zero ?_ (norm_ne_zero_iff.2 hu')
    have := capRadius_strictMono (norm_pos_iff.2 hu')
    rw [capRadius_zero] at this
    linarith
  rw [capPolar, capPolar, hn] at h
  exact smul_right_injective ℂ hne h

theorem contDiffAt_capPolar {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ∞ capPolar u := by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) u := contDiffAt_norm ℝ hu
  exact ((contDiff_capRadius.contDiffAt.comp u h1).div h1 (norm_ne_zero_iff.2 hu)).smul
    contDiffAt_id

/-- The differential keeps the orientation of the plane. -/
theorem det_fderiv_capPolar_pos {u : ℂ} (hu : u ≠ 0) : 0 < (fderiv ℝ capPolar u).det := by
  set t := ‖u‖ ^ 2
  have hs : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsqrt : Real.sqrt t = ‖u‖ := Real.sqrt_sq hs.le
  have hφ := ((contDiff_capRadius.differentiable (by simp) (Real.sqrt t)).hasDerivAt.comp t
    (Real.hasDerivAt_sqrt (by positivity))).div (Real.hasDerivAt_sqrt (by positivity))
    (by rw [hsqrt]; exact hs.ne')
  rw [hsqrt] at hφ
  set d := (deriv capRadius ‖u‖ * (1 / (2 * ‖u‖)) * ‖u‖ - capRadius ‖u‖ * (1 / (2 * ‖u‖))) /
    ‖u‖ ^ 2
  have hφ' : HasDerivAt (fun t => capRadius (Real.sqrt t) / Real.sqrt t) d t :=
    hφ.congr_deriv (by simp [d, hsqrt])
  have hg := ((hφ'.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt).smul
    (hasFDerivAt_id (𝕜 := ℝ) u))
  have he : (fun v : ℂ => (capRadius (Real.sqrt (‖v‖ ^ 2)) / Real.sqrt (‖v‖ ^ 2)) • v) =
      capPolar := funext fun v => by rw [capPolar, Real.sqrt_sq (norm_nonneg v)]
  replace hg := hg.congr_of_eventuallyEq (f₁ := capPolar)
    (Filter.Eventually.of_forall fun v => (congrFun he v).symm)
  have hd : capRadius ‖u‖ / ‖u‖ + 2 * d * ‖u‖ ^ 2 = deriv capRadius ‖u‖ := by
    simp only [d]
    field_simp
    ring
  have hR : 0 < capRadius ‖u‖ / ‖u‖ := by
    have := capRadius_strictMono hs
    rw [capRadius_zero] at this
    exact div_pos (by linarith) hs
  have hn : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  clear_value d
  rw [hg.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, hsqrt, t, Complex.inner]
  set R := capRadius ‖u‖ / ‖u‖
  have hpos : 0 < R * (R + 2 * d * (u.re * u.re + u.im * u.im)) := by
    rw [hn, hd]
    exact mul_pos hR (deriv_capRadius_pos ‖u‖)
  nlinarith [hpos]

end BorderedFloer

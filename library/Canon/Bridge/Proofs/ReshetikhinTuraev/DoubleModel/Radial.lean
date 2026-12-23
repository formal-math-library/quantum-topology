/-
Radial functions of the model of doubles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Radial functions

Near a hole the profile of a handlebody is the function `edgeFun` of the factor `f = ‖z - a‖² - 1`
of the hole.  The radius `holeRadius f` is a multiple of `√(edgeFun f)` near the hole and
`√(1 + f)` from `f = 3/8` on, so that the annulus about the hole becomes a punctured disc.  Near
the outer circle the profile is `edgeFun (R² - e)`, with `e` the squared radius, and
`sphereShare R e` is the squared length of the plane coordinate of the point of the sphere: linear
inside and `e / (e + edgeFun (R² - e))` near the outer circle.

## Main definitions

* `Canon.DoubleModel.edgeFun`, `Canon.DoubleModel.holeRadius`, `Canon.DoubleModel.sphereShare`.

## Main results

* `Canon.DoubleModel.contDiffAt_invFunOn`: a strictly monotone function with positive derivative
  has a smooth inverse;
* `Canon.DoubleModel.strictMonoOn_holeRadius`, `Canon.DoubleModel.exists_holeRadius_eq`;
* `Canon.DoubleModel.exists_strictMonoOn_sphereShare`.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology Manifold

namespace Canon.DoubleModel

open HandlebodyProfile (bump edge)

/-- An injective smooth function with positive derivative on an open set has a smooth inverse. -/
theorem contDiffAt_invFunOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hinj : InjOn f U) {x : ℝ} (hx : x ∈ U) (hd : 0 < deriv f x) :
    ContDiffAt ℝ ∞ (Function.invFunOn f U) (f x) := by
  have hD : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hb : Function.Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) f x) := by
    rw [mfderiv_eq_fderiv]
    show Function.Bijective (fun t : ℝ => (fderiv ℝ f x t : ℝ))
    have e : ∀ t : ℝ, fderiv ℝ f x t = t * deriv f x := fun t => by
      rw [fderiv_eq_smul_deriv, smul_eq_mul]
    refine ⟨fun a b h => ?_, fun b => ⟨b / deriv f x, ?_⟩⟩
    · have h' : a * deriv f x = b * deriv f x := (e a).symm.trans (h.trans (e b))
      exact mul_right_cancel₀ hd.ne' h'
    · exact (e _).trans (div_mul_cancel₀ b hd.ne')
  exact contMDiffAt_iff_contDiffAt.1
    (map_nhds_and_contMDiffAt_invFunOn hU hf.contMDiffOn hinj hx hb).2

/-- The bump is at most one. -/
theorem bump_le_one (t : ℝ) : bump t ≤ 1 := by
  show expNegInvGlue (expNegInvGlue t) ≤ 1
  set s := expNegInvGlue t
  rcases le_or_gt s 0 with h | h
  · simp [expNegInvGlue.zero_of_nonpos h]
  · simp [expNegInvGlue, not_le.2 h, inv_nonneg.2 h.le]

/-- The profile near a circle as a function of its factor. -/
def edgeFun (f : ℝ) : ℝ := edge - bump (1 - 2 * f)

/-- The profile near a circle is smooth. -/
theorem contDiff_edgeFun : ContDiff ℝ ∞ edgeFun :=
  contDiff_const.sub (HandlebodyProfile.contDiff_bump.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The derivative of the profile near a circle, through that of the bump. -/
theorem hasDerivAt_edgeFun (f : ℝ) :
    HasDerivAt edgeFun (2 * deriv bump (1 - 2 * f)) f := by
  have h : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-(2 * 1)) f :=
    (((hasDerivAt_id f).const_mul 2).const_sub 1)
  have hb : HasDerivAt bump (deriv bump (1 - 2 * f)) (1 - 2 * f) :=
    ((HandlebodyProfile.contDiff_bump.differentiable (by simp)) _).hasDerivAt
  have h' : HasDerivAt edgeFun (-(deriv bump (1 - 2 * f) * -(2 * 1))) f :=
    (HasDerivAt.comp (h₂ := bump) f hb h).const_sub edge
  exact h'.congr_deriv (by ring)

/-- The profile near a circle does not decrease. -/
theorem deriv_edgeFun_nonneg (f : ℝ) : 0 ≤ deriv edgeFun f := by
  rw [(hasDerivAt_edgeFun f).deriv]
  exact mul_nonneg two_pos.le HandlebodyProfile.monotone_bump.deriv_nonneg

/-- Before `1 / 2` the profile has positive derivative. -/
theorem deriv_edgeFun_pos {f : ℝ} (h : f < 1 / 2) : 0 < deriv edgeFun f := by
  rw [(hasDerivAt_edgeFun f).deriv]
  exact mul_pos two_pos (HandlebodyProfile.deriv_bump_pos (by linarith))

/-- The profile is at most its edge value. -/
theorem edgeFun_le_edge (f : ℝ) : edgeFun f ≤ edge :=
  sub_le_self _ (HandlebodyProfile.bump_nonneg _)

/-- From `1 / 2` on the profile is the edge value. -/
theorem edgeFun_of_half_le {f : ℝ} (h : 1 / 2 ≤ f) : edgeFun f = edge := by
  rw [edgeFun, HandlebodyProfile.bump_of_nonpos (by linarith), sub_zero]

/-- The profile vanishes on the circle. -/
theorem edgeFun_zero : edgeFun 0 = 0 := by simp [edgeFun, edge]

/-- The profile near a circle is monotone. -/
theorem monotone_edgeFun : Monotone edgeFun := fun _ _ h =>
  sub_le_sub_left (HandlebodyProfile.monotone_bump (by linarith)) _

/-- The profile is positive at positive factors. -/
theorem edgeFun_pos {f : ℝ} (h : 0 < f) : 0 < edgeFun f := by
  rcases le_or_gt (1 / 2) f with h' | h'
  · rw [edgeFun_of_half_le h']; exact HandlebodyProfile.edge_pos
  · rw [edgeFun, sub_pos, edge]
    exact HandlebodyProfile.strictMonoOn_bump (mem_Ici.2 (by linarith))
      (mem_Ici.2 zero_le_one) (by linarith)

/-- The profile is at least the edge value less one. -/
theorem edge_sub_one_le_edgeFun (f : ℝ) : edge - 1 ≤ edgeFun f :=
  sub_le_sub_left (bump_le_one _) _

/-! ### The radius at a hole -/

/-- The scale of the radius at a hole. -/
def holeScale : ℝ := (1 + √edge)⁻¹

/-- The scale of the radius near a hole is positive. -/
theorem holeScale_pos : 0 < holeScale := by
  have := Real.sqrt_nonneg edge
  exact inv_pos.2 (by linarith)

/-- The scaled radius near a hole stays below `1`. -/
theorem holeScale_mul_lt_one {f : ℝ} : holeScale * √(edgeFun f) < 1 := by
  have h := Real.sqrt_nonneg edge
  rw [holeScale, inv_mul_lt_iff₀ (by linarith), mul_one]
  linarith [Real.sqrt_le_sqrt (edgeFun_le_edge f)]

/-- The switch from the hole to the identity. -/
def holeSwitch (f : ℝ) : ℝ := smoothTransition (4 * f - 1 / 2)

/-- The new radius at a hole of the points with factor `f`. -/
def holeRadius (f : ℝ) : ℝ :=
  holeScale * √(edgeFun f) + holeSwitch f * (√(1 + f) - holeScale * √(edgeFun f))

/-- Up to `1 / 8` the radius is the scaled square root of the profile. -/
theorem holeRadius_of_le {f : ℝ} (h : f ≤ 1 / 8) :
    holeRadius f = holeScale * √(edgeFun f) := by
  rw [holeRadius, holeSwitch, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From `3 / 8` on the radius is the true one, `√(1 + f)`. -/
theorem holeRadius_of_ge {f : ℝ} (h : 3 / 8 ≤ f) : holeRadius f = √(1 + f) := by
  rw [holeRadius, holeSwitch, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The circle of a hole gets radius `0`. -/
theorem holeRadius_zero : holeRadius 0 = 0 := by
  rw [holeRadius_of_le (by norm_num), edgeFun_zero]
  simp

/-- The new radius is smooth at positive factors. -/
theorem contDiffAt_holeRadius {f : ℝ} (h : 0 < f) : ContDiffAt ℝ ∞ holeRadius f := by
  have h1 : ContDiffAt ℝ ∞ (fun t => holeScale * √(edgeFun t)) f :=
    contDiffAt_const.mul (contDiff_edgeFun.contDiffAt.sqrt (edgeFun_pos h).ne')
  have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => √(1 + t)) f :=
    (contDiffAt_const.add contDiffAt_id).sqrt (show (1 + f : ℝ) ≠ 0 by linarith)
  have h3 : ContDiff ℝ ∞ holeSwitch :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact h1.add (h3.contDiffAt.mul (h2.sub h1))

/-- The new radius is continuous. -/
theorem continuous_holeRadius : Continuous holeRadius := by
  have h := contDiff_edgeFun.continuous
  have h3 : Continuous holeSwitch := smoothTransition.continuous.comp (by fun_prop)
  unfold holeRadius
  fun_prop

/-- The new radius has positive derivative at positive factors. -/
theorem deriv_holeRadius_pos {f : ℝ} (h : 0 < f) : 0 < deriv holeRadius f := by
  have he := edgeFun_pos h
  have hh : HasDerivAt edgeFun (deriv edgeFun f) f :=
    (contDiff_edgeFun.differentiable (by simp) f).hasDerivAt
  have h1 := (hh.sqrt he.ne').const_mul holeScale
  have h2 : HasDerivAt (fun t : ℝ => √(1 + t)) (1 / (2 * √(1 + f))) f :=
    (((hasDerivAt_id f).const_add (1 : ℝ)).sqrt (by show (1 + f : ℝ) ≠ 0; linarith)).congr_deriv
      (by simp)
  have h3 : HasDerivAt (fun t => 4 * t - 1 / 2) (4 : ℝ) f :=
    (((hasDerivAt_id f).const_mul 4).sub_const _).congr_deriv (by ring)
  have h4 : HasDerivAt holeSwitch (deriv smoothTransition (4 * f - 1 / 2) * 4) f :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp f h3
  have h5 : HasDerivAt holeRadius _ f := h1.add (h4.mul (h2.sub h1))
  rw [h5.deriv]
  set b := holeSwitch f with hbdef
  have hb0 : 0 ≤ b := smoothTransition.nonneg _
  have hb1 : b ≤ 1 := smoothTransition.le_one _
  have hk := holeScale_pos
  have hd : 0 ≤ deriv smoothTransition (4 * f - 1 / 2) := smoothTransition.monotone.deriv_nonneg
  have hdiff : 0 ≤ √(1 + f) - holeScale * √(edgeFun f) := by
    linarith [holeScale_mul_lt_one (f := f), Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 1 + f by linarith)]
  have hA : 0 ≤ holeScale * (deriv edgeFun f / (2 * √(edgeFun f))) :=
    mul_nonneg hk.le (div_nonneg (deriv_edgeFun_nonneg f) (by positivity))
  have hB : 0 < 1 / (2 * √(1 + f)) := by
    have : 0 < √(1 + f) := Real.sqrt_pos.2 (by linarith)
    positivity
  rcases hb1.lt_or_eq with hlt | heq
  · have hf : f < 1 / 2 := by
      by_contra hf
      rw [hbdef, holeSwitch, smoothTransition.one_of_one_le (by linarith)] at hlt
      exact lt_irrefl _ hlt
    have hA' : 0 < holeScale * (deriv edgeFun f / (2 * √(edgeFun f))) :=
      mul_pos hk (div_pos (deriv_edgeFun_pos hf) (by positivity))
    nlinarith [mul_pos (sub_pos.2 hlt) hA', mul_nonneg hb0 hB.le,
      mul_nonneg (mul_nonneg hd (by norm_num : (0 : ℝ) ≤ 4)) hdiff]
  · nlinarith [mul_nonneg (mul_nonneg hd (by norm_num : (0 : ℝ) ≤ 4)) hdiff]

/-- The new radius increases strictly on non-negative factors. -/
theorem strictMonoOn_holeRadius : StrictMonoOn holeRadius (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_holeRadius.continuousOn fun f hf =>
    deriv_holeRadius_pos (by simpa using hf)

/-- The new radius is positive at positive factors. -/
theorem holeRadius_pos {f : ℝ} (h : 0 < f) : 0 < holeRadius f :=
  holeRadius_zero ▸ strictMonoOn_holeRadius self_mem_Ici h.le h

/-- Every positive radius is the radius of some positive factor. -/
theorem exists_holeRadius_eq {r : ℝ} (hr : 0 < r) : ∃ f, 0 < f ∧ holeRadius f = r := by
  have hb : r ≤ holeRadius (r ^ 2 + 1) := by
    rw [holeRadius_of_ge (by nlinarith)]
    exact Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨f, hf, hfr⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ r ^ 2 + 1 by positivity)
    continuous_holeRadius.continuousOn
    (show r ∈ Icc (holeRadius 0) (holeRadius (r ^ 2 + 1)) by
      rw [holeRadius_zero]; exact ⟨hr.le, hb⟩)
  refine ⟨f, hf.1.lt_of_ne fun e => ?_, hfr⟩
  rw [← e, holeRadius_zero] at hfr
  exact hr.ne hfr

/-- The factor with a given new radius. -/
def holeFactor (r : ℝ) : ℝ := Function.invFunOn holeRadius (Ioi 0) r

/-- `holeFactor r` is a positive factor of radius `r`. -/
theorem holeFactor_spec {r : ℝ} (hr : 0 < r) :
    0 < holeFactor r ∧ holeRadius (holeFactor r) = r :=
  ⟨Function.invFunOn_mem (exists_holeRadius_eq hr),
    Function.invFunOn_eq (exists_holeRadius_eq hr)⟩

/-- `holeFactor` undoes `holeRadius` on positive factors. -/
theorem holeFactor_holeRadius {f : ℝ} (h : 0 < f) : holeFactor (holeRadius f) = f :=
  (strictMonoOn_holeRadius.mono Ioi_subset_Ici_self).injOn.leftInvOn_invFunOn h

/-- The factor with a given radius depends smoothly on the radius. -/
theorem contDiffAt_holeFactor {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ holeFactor r := by
  obtain ⟨hf, e⟩ := holeFactor_spec hr
  have := contDiffAt_invFunOn isOpen_Ioi
    (fun t ht => (contDiffAt_holeRadius ht).contDiffWithinAt)
    (strictMonoOn_holeRadius.mono Ioi_subset_Ici_self).injOn hf (deriv_holeRadius_pos hf)
  rwa [e] at this

/-! ### The share of the plane -/

/-- The switch to the outer circle. -/
def outerSwitch (R e : ℝ) : ℝ := smoothTransition (4 * (e - (R ^ 2 - 1 / 2)))

/-- The factor from the squared radius to the squared length of the plane coordinate. -/
def shareRatio (R e : ℝ) : ℝ :=
  (1 - outerSwitch R e) / (R ^ 2 + 1) + outerSwitch R e / (e + edgeFun (R ^ 2 - e))

/-- The squared length of the plane coordinate. -/
def sphereShare (R e : ℝ) : ℝ := e * shareRatio R e

variable {R : ℝ}

/-- The switch is off up to `R ^ 2 - 1 / 2`. -/
theorem outerSwitch_of_le {e : ℝ} (h : e ≤ R ^ 2 - 1 / 2) : outerSwitch R e = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The switch is on from `R ^ 2 - 1 / 4`. -/
theorem outerSwitch_of_ge {e : ℝ} (h : R ^ 2 - 1 / 4 ≤ e) : outerSwitch R e = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- Inside, the share is linear in the squared radius. -/
theorem shareRatio_of_le {e : ℝ} (h : e ≤ R ^ 2 - 1 / 2) :
    shareRatio R e = 1 / (R ^ 2 + 1) := by
  simp [shareRatio, outerSwitch_of_le h]

/-- Near the outer circle the ratio of the share is the reciprocal of `e + edgeFun (R ^ 2 - e)`. -/
theorem shareRatio_of_ge {e : ℝ} (h : R ^ 2 - 1 / 4 ≤ e) :
    shareRatio R e = 1 / (e + edgeFun (R ^ 2 - e)) := by
  simp [shareRatio, outerSwitch_of_ge h]

/-- The denominator of the share near the outer circle is positive. -/
theorem add_edgeFun_pos {e : ℝ} (he : 1 ≤ e) :
    0 < e + edgeFun (R ^ 2 - e) := by
  linarith [edge_sub_one_le_edgeFun (R ^ 2 - e), HandlebodyProfile.edge_pos]

/-- The switch is smooth. -/
theorem contDiff_outerSwitch : ContDiff ℝ ∞ (outerSwitch R) :=
  smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The ratio of the share is smooth. -/
theorem contDiffAt_shareRatio (hR : 2 ≤ R) (e : ℝ) : ContDiffAt ℝ ∞ (shareRatio R) e := by
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  rcases lt_or_ge e (R ^ 2 - 1 / 2) with h | h
  · refine (contDiffAt_const (c := 1 / (R ^ 2 + 1))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    exact shareRatio_of_le (le_of_lt ht)
  · exact ((contDiffAt_const.sub contDiff_outerSwitch.contDiffAt).div contDiffAt_const
      (by positivity)).add (contDiff_outerSwitch.contDiffAt.div
      (contDiffAt_id.add (contDiff_edgeFun.contDiffAt.comp e
        (contDiffAt_const.sub contDiffAt_id))) (add_edgeFun_pos (by linarith)).ne')

/-- The share is smooth. -/
theorem contDiffAt_sphereShare (hR : 2 ≤ R) (e : ℝ) : ContDiffAt ℝ ∞ (sphereShare R) e :=
  contDiffAt_id.mul (contDiffAt_shareRatio hR e)

/-- The ratio of the share is positive. -/
theorem shareRatio_pos (hR : 2 ≤ R) (e : ℝ) : 0 < shareRatio R e := by
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  rcases lt_or_ge e (R ^ 2 - 1 / 2) with h | h
  · rw [shareRatio_of_le h.le]; positivity
  · have hb1 : outerSwitch R e ≤ 1 := smoothTransition.le_one _
    have hb0 : 0 ≤ outerSwitch R e := smoothTransition.nonneg _
    have hp : 0 < e + edgeFun (R ^ 2 - e) := add_edgeFun_pos (by linarith)
    rcases hb1.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (div_pos (by linarith) (by positivity))
        (div_nonneg hb0 hp.le)
    · rw [shareRatio, heq]; simp [hp]

/-- The share is `1` on the outer circle. -/
theorem sphereShare_outer (hR : 2 ≤ R) : sphereShare R (R ^ 2) = 1 := by
  have hR2 : R ^ 2 ≠ 0 := by positivity
  rw [sphereShare, shareRatio_of_ge (by linarith), sub_self, edgeFun_zero, add_zero]
  field_simp

/-- The share has positive derivative up to the outer circle. -/
theorem deriv_sphereShare_pos (hR : 2 ≤ R) {e : ℝ} (he : e ≤ R ^ 2) :
    0 < deriv (sphereShare R) e := by
  have hR2 : 4 ≤ R ^ 2 := by nlinarith
  rcases lt_or_ge e (R ^ 2 - 1 / 2) with h | h
  · have heq : sphereShare R =ᶠ[𝓝 e] fun t => t * (1 / (R ^ 2 + 1)) := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [sphereShare, shareRatio_of_le (le_of_lt ht)]
    rw [heq.deriv_eq, ((hasDerivAt_id' e).mul_const (1 / (R ^ 2 + 1))).deriv]
    positivity
  · set C := R ^ 2 + 1 with hC
    set p := edgeFun (R ^ 2 - e) with hp_def
    set d := deriv edgeFun (R ^ 2 - e) with hd_def
    set b := outerSwitch R e with hb_def
    have hp : HasDerivAt (fun t => edgeFun (R ^ 2 - t)) (-d) e :=
      (((contDiff_edgeFun.differentiable (by simp)) _).hasDerivAt.comp e
        ((hasDerivAt_id' e).const_sub (R ^ 2))).congr_deriv (by ring)
    have hD : 0 < e + p := add_edgeFun_pos (by linarith)
    have hb : HasDerivAt (outerSwitch R)
        (deriv smoothTransition (4 * (e - (R ^ 2 - 1 / 2))) * 4) e :=
      ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp e
        ((((hasDerivAt_id' e).sub_const _).const_mul 4).congr_deriv (by ring))
    have hq := ((hb.const_sub 1).div_const C).add (hb.div ((hasDerivAt_id' e).add hp) hD.ne')
    have hs : HasDerivAt (sphereShare R) _ e := (hasDerivAt_id' e).mul hq
    rw [hs.deriv]
    simp only [Pi.add_apply]
    set db := deriv smoothTransition (4 * (e - (R ^ 2 - 1 / 2))) * 4
    have hdb : 0 ≤ db := mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)
    have hd0 : 0 ≤ d := deriv_edgeFun_nonneg _
    have hb0 : 0 ≤ b := smoothTransition.nonneg _
    have hb1 : b ≤ 1 := smoothTransition.le_one _
    have hp0 : 0 ≤ p := edgeFun_zero ▸ monotone_edgeFun (show (0 : ℝ) ≤ R ^ 2 - e by linarith)
    have hpC : e + p ≤ C := by
      have := edgeFun_le_edge (R ^ 2 - e)
      have h1 : edge ≤ 1 := bump_le_one 1
      linarith
    have hCpos : 0 < C := by positivity
    have key : 1 * ((1 - b) / C + b / (e + p)) +
        e * (-db / C + (db * (e + p) - b * (1 + -d)) / (e + p) ^ 2) =
        (1 - b) / C + b * (p + e * d) / (e + p) ^ 2 +
          db * e * (C - (e + p)) / (C * (e + p)) := by
      field_simp
      ring
    refine key ▸ ?_
    have t3 : 0 ≤ db * e * (C - (e + p)) / (C * (e + p)) :=
      div_nonneg (mul_nonneg (mul_nonneg hdb (by linarith)) (by linarith)) (by positivity)
    have t2 : 0 ≤ b * (p + e * d) / (e + p) ^ 2 :=
      div_nonneg (mul_nonneg hb0 (by nlinarith)) (by positivity)
    rcases hb1.lt_or_eq with hlt | heq
    · have t1 : 0 < (1 - b) / C := div_pos (by linarith) hCpos
      linarith
    · have hpd : 0 < p + e * d := by
        rcases hp0.lt_or_eq with h' | h'
        · nlinarith [mul_nonneg (show (0 : ℝ) ≤ e by linarith) hd0]
        · have hlt : R ^ 2 - e < 1 / 2 := by
            by_contra hge
            rw [hp_def, edgeFun_of_half_le (not_lt.1 hge)] at h'
            exact HandlebodyProfile.edge_pos.ne h'
          have hdp : 0 < d := deriv_edgeFun_pos hlt
          nlinarith
      have t2' : 0 < b * (p + e * d) / (e + p) ^ 2 := by
        rw [heq, one_mul]; positivity
      have t1 : 0 ≤ (1 - b) / C := div_nonneg (by linarith) hCpos.le
      linarith

/-- A little beyond the outer circle the share still increases. -/
theorem exists_strictMonoOn_sphereShare (hR : 2 ≤ R) :
    ∃ η, 0 < η ∧ StrictMonoOn (sphereShare R) (Iio (R ^ 2 + η)) ∧
      ∀ e < R ^ 2 + η, 0 < deriv (sphereShare R) e := by
  have hc : Continuous (deriv (sphereShare R)) :=
    (contDiff_iff_contDiffAt.2 (contDiffAt_sphereShare hR)).continuous_deriv (by simp)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.eventually (Ioi_mem_nhds (deriv_sphereShare_pos hR le_rfl)))
  have hpos : ∀ e < R ^ 2 + η, 0 < deriv (sphereShare R) e := fun e he => by
    rcases le_or_gt e (R ^ 2) with h | h
    · exact deriv_sphereShare_pos hR h
    · exact hball (show e ∈ Metric.ball (R ^ 2) η by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  refine ⟨η, hη, strictMonoOn_of_deriv_pos (convex_Iio _) (fun e _ =>
    (contDiffAt_sphereShare hR e).continuousAt.continuousWithinAt) fun e he => hpos e ?_, hpos⟩
  rwa [interior_Iio] at he

end Canon.DoubleModel

end

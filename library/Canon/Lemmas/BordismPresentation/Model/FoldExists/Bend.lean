/-
The U-turn coordinates of the square in which a fold turns round.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# U-turn coordinates

In the unit square, with height `v` and position `w`, the level sets of `bendRadius` are U-shaped
curves around the middle `(1, 1/2)` of the upper edge; they are straight and vertical for
`v ≥ 7/8`.  Along each of them `bendHeight` runs monotonically from `1` to `0`, and in the straight
parts it is `v` on the left and `1 - v` on the right.  These are the coordinates by which the
product of a segment with the interior of a surface is glued to the square pieces over its ends.

## Main definitions

* `BordismPresentation.Fold.bendRadius`, `BordismPresentation.Fold.bendHeight`: the coordinates.
* `BordismPresentation.Fold.bendMap`: the pair `(bendHeight, 1/2 - bendRadius)`.

## Main results

* `BordismPresentation.Fold.det_fderiv_bendMap_pos`: the Jacobian is positive.
* `BordismPresentation.Fold.bendMap_injective`: the coordinates determine the point.
* `BordismPresentation.Fold.exists_bendMap_eq`: every height and radius below `1/4` occurs.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Fold

/-- The squared radius which is added away from the straight parts: zero for `v ≥ 7/8`, and
`1/16` at `v = 5/8`. -/
def bendWidth (v : ℝ) : ℝ := expNegInvGlue (7 / 8 - v) / (16 * expNegInvGlue (1 / 4))

/-- The radius of the U-turn. -/
def bendRadius (z : ℝ × ℝ) : ℝ := Real.sqrt ((z.2 - 1 / 2) ^ 2 + bendWidth z.1)

/-- The height along a U-turn. -/
def bendHeight (z : ℝ × ℝ) : ℝ := 1 / 2 - (z.2 - 1 / 2) / bendRadius z * (z.1 - 1 / 2)

/-- The height and the complementary radius. -/
def bendMap (z : ℝ × ℝ) : ℝ × ℝ := (bendHeight z, 1 / 2 - bendRadius z)

/-- The added squared radius is non-negative. -/
theorem bendWidth_nonneg (v : ℝ) : 0 ≤ bendWidth v :=
  div_nonneg (expNegInvGlue.nonneg _) (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _))

/-- No radius is added in the straight parts. -/
theorem bendWidth_eq_zero {v : ℝ} (hv : 7 / 8 ≤ v) : bendWidth v = 0 := by
  rw [bendWidth, expNegInvGlue.zero_of_nonpos (by linarith), zero_div]

/-- The added squared radius decreases with the height. -/
theorem antitone_bendWidth : Antitone bendWidth := fun _ _ h =>
  div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith))
    (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _))

/-- The added squared radius at `5/8` is `1/16`. -/
theorem bendWidth_five_eighths : bendWidth (5 / 8) = 1 / 16 := by
  have h := (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)).ne'
  rw [bendWidth, show (7 : ℝ) / 8 - 5 / 8 = 1 / 4 by norm_num]
  field_simp

/-- Up to height `5/8` at least `1/16` is added. -/
theorem one_sixteenth_le_bendWidth {v : ℝ} (hv : v ≤ 5 / 8) : 1 / 16 ≤ bendWidth v :=
  bendWidth_five_eighths ▸ antitone_bendWidth hv

/-- Below `7/8` the added squared radius decreases strictly. -/
theorem bendWidth_strictAnti {v v' : ℝ} (hv : v < v') (h : v < 7 / 8) :
    bendWidth v' < bendWidth v := by
  refine div_lt_div_of_pos_right ?_
    (mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))
  rcases le_or_gt (7 / 8) v' with h' | h'
  · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
    exact expNegInvGlue.pos_of_pos (by linarith)
  · exact expNegInvGlue_lt_of_pos_of_lt (by linarith) (by linarith)

/-- The added squared radius is smooth. -/
theorem contDiff_bendWidth : ContDiff ℝ ∞ bendWidth :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _

/-- The derivative of the added squared radius is non-positive. -/
theorem deriv_bendWidth_nonpos (v : ℝ) : deriv bendWidth v ≤ 0 :=
  antitone_bendWidth.deriv_nonpos

/-- The derivative of the added squared radius is negative below `7/8`. -/
theorem deriv_bendWidth_neg {v : ℝ} (hv : v < 7 / 8) : deriv bendWidth v < 0 := by
  have h := ((expNegInvGlue_hasDerivAt_of_pos (x := 7 / 8 - v) (by linarith)).comp v
    ((hasDerivAt_id v).const_sub (7 / 8))).div_const (16 * expNegInvGlue (1 / 4))
  rw [show bendWidth = fun v => expNegInvGlue (7 / 8 - v) / (16 * expNegInvGlue (1 / 4)) from rfl]
  rw [show (fun v => expNegInvGlue (7 / 8 - v) / (16 * expNegInvGlue (1 / 4))) =
    fun v => (expNegInvGlue ∘ fun v => 7 / 8 - v) v / (16 * expNegInvGlue (1 / 4)) from rfl,
    h.deriv]
  refine div_neg_of_neg_of_pos ?_
    (mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))
  have h1 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 7 / 8 - v by linarith)
  have h2 : (0 : ℝ) < ((7 / 8 - v) ^ 2)⁻¹ := by positivity
  nlinarith [mul_pos h1 h2]

/-- The radius of the U-turn is continuous. -/
theorem continuous_bendRadius : Continuous bendRadius :=
  (((continuous_snd.sub continuous_const).pow 2).add
    (contDiff_bendWidth.continuous.comp continuous_fst)).sqrt

/-- The radius of the U-turn is non-negative. -/
theorem bendRadius_nonneg (z : ℝ × ℝ) : 0 ≤ bendRadius z := Real.sqrt_nonneg _

/-- The square of the radius of the U-turn. -/
theorem bendRadius_sq (z : ℝ × ℝ) :
    bendRadius z ^ 2 = (z.2 - 1 / 2) ^ 2 + bendWidth z.1 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (bendWidth_nonneg _))

/-- The radius is at least the distance to the middle. -/
theorem abs_le_bendRadius (z : ℝ × ℝ) : |z.2 - 1 / 2| ≤ bendRadius z :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (bendWidth_nonneg _))

/-- In the straight parts the radius is the distance to the middle. -/
theorem bendRadius_of_le {z : ℝ × ℝ} (hz : 7 / 8 ≤ z.1) : bendRadius z = |z.2 - 1 / 2| := by
  rw [bendRadius, bendWidth_eq_zero hz, add_zero, Real.sqrt_sq_eq_abs]

/-- A point of radius below `1/4` is near the upper edge. -/
theorem five_eighths_lt_of_bendRadius_lt {z : ℝ × ℝ} (hz : bendRadius z < 1 / 4) :
    5 / 8 < z.1 := by
  by_contra! h
  nlinarith [bendRadius_sq z, one_sixteenth_le_bendWidth h, bendRadius_nonneg z]

/-- A point of radius below `1/4` is away from the vertical edges. -/
theorem quarter_lt_of_bendRadius_lt {z : ℝ × ℝ} (hz : bendRadius z < 1 / 4) :
    1 / 4 < z.2 ∧ z.2 < 3 / 4 := by
  have h := abs_le.1 ((abs_le_bendRadius z).trans hz.le)
  have h' : |z.2 - 1 / 2| < 1 / 4 := (abs_le_bendRadius z).trans_lt hz
  rw [abs_lt] at h'
  constructor <;> linarith [h'.1, h'.2]

/-- In the lower straight part the height is the first coordinate. -/
theorem bendHeight_of_le_of_lt {z : ℝ × ℝ} (hz : 7 / 8 ≤ z.1) (hw : z.2 < 1 / 2) :
    bendHeight z = z.1 := by
  rw [bendHeight, bendRadius_of_le hz, abs_of_neg (by linarith), div_neg,
    div_self (by linarith : z.2 - 1 / 2 ≠ 0)]
  ring

/-- In the upper straight part the height is the first coordinate reflected. -/
theorem bendHeight_of_le_of_gt {z : ℝ × ℝ} (hz : 7 / 8 ≤ z.1) (hw : 1 / 2 < z.2) :
    bendHeight z = 1 - z.1 := by
  rw [bendHeight, bendRadius_of_le hz, abs_of_pos (by linarith),
    div_self (by linarith : z.2 - 1 / 2 ≠ 0)]
  ring

/-- The heights lie in `[0, 1]`. -/
theorem bendHeight_mem {z : ℝ × ℝ} (h₀ : 0 ≤ z.1) (h₁ : z.1 ≤ 1) :
    bendHeight z ∈ Icc (0 : ℝ) 1 := by
  have h : |(z.2 - 1 / 2) / bendRadius z * (z.1 - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (bendRadius_nonneg z)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_le.2 ⟨?_, ?_⟩)
    · exact div_le_one_of_le₀ (abs_le_bendRadius z) (bendRadius_nonneg z)
    all_goals linarith
  rw [abs_le] at h
  constructor <;> (unfold bendHeight; linarith [h.1, h.2])

/-- The radius is smooth where it is positive. -/
theorem contDiffAt_bendRadius {z : ℝ × ℝ} (hz : 0 < bendRadius z) :
    ContDiffAt ℝ ∞ bendRadius z := by
  refine ((((contDiff_snd.sub contDiff_const).pow 2).add
    (contDiff_bendWidth.comp contDiff_fst)).contDiffAt).sqrt ?_
  exact (Real.sqrt_pos.1 hz).ne'

/-- The U-turn coordinates are smooth where the radius is positive. -/
theorem contDiffAt_bendMap {z : ℝ × ℝ} (hz : 0 < bendRadius z) : ContDiffAt ℝ ∞ bendMap z :=
  (contDiffAt_const.sub ((((contDiff_snd.sub contDiff_const).contDiffAt).div
    (contDiffAt_bendRadius hz) hz.ne').mul (contDiff_fst.sub contDiff_const).contDiffAt)).prodMk
      (contDiffAt_const.sub (contDiffAt_bendRadius hz))

/-- The U-turn coordinates have positive Jacobian at the points of radius below `1/4`. -/
theorem det_fderiv_bendMap_pos {z : ℝ × ℝ} (hR : 0 < bendRadius z)
    (hR' : bendRadius z < 1 / 4) :
    0 < LinearMap.det (fderiv ℝ bendMap z).toLinearMap := by
  obtain ⟨v, w⟩ := z
  set R := bendRadius (v, w) with hRdef
  set x := deriv bendWidth v with hx
  have hsq : R ^ 2 = (w - 1 / 2) ^ 2 + bendWidth v := bendRadius_sq (v, w)
  have hb : HasFDerivAt (fun q : ℝ × ℝ => q.2 - 1 / 2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (v, w) :=
    hasFDerivAt_snd.sub_const _
  have hv : HasFDerivAt (fun q : ℝ × ℝ => q.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) (v, w) :=
    hasFDerivAt_fst.sub_const _
  have hw : HasFDerivAt (fun q : ℝ × ℝ => bendWidth q.1)
      (x • ContinuousLinearMap.fst ℝ ℝ ℝ) (v, w) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := bendWidth) (v, w)
      (contDiff_bendWidth.differentiable (by simp) v).hasDerivAt hasFDerivAt_fst
  have hrad : HasFDerivAt bendRadius ((x / (2 * R)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((w - 1 / 2) / R) • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, w) := by
    refine (((hb.pow 2).add hw).sqrt (Real.sqrt_pos.1 hR).ne').congr_fderiv
      (ContinuousLinearMap.ext fun q => ?_)
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.add_apply]
    rw [show Real.sqrt ((w - 1 / 2) ^ 2 + bendWidth v) = R from rfl]
    field_simp
    ring
  set A := -((w - 1 / 2) / R) + (w - 1 / 2) * (v - 1 / 2) * (x / (2 * R)) / R ^ 2
  set B := -((v - 1 / 2) * (R ^ 2 - (w - 1 / 2) ^ 2)) / R ^ 3
  have hheight : HasFDerivAt bendHeight
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (v, w) := by
    refine (((hb.mul ((hasDerivAt_inv hR.ne').comp_hasFDerivAt (v, w) hrad)).mul
      hv).const_sub (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_) |>.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    · simp [bendHeight, div_eq_mul_inv]
    · simp only [neg_apply, add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', A, B, Pi.mul_apply, Function.comp_apply, ← hRdef]
      field_simp
      ring
  have hmap : HasFDerivAt bendMap
      ((A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(x / (2 * R))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-((w - 1 / 2) / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (v, w) :=
    (hheight.prodMk (hrad.const_sub (1 / 2))).congr_fderiv
      (ContinuousLinearMap.ext fun q => by
        simp only [ContinuousLinearMap.prod_apply, neg_apply,
          add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk.injEq, true_and]
        ring)
  rw [hmap.fderiv, Manifold.det_plane_linear]
  have hval : A * -((w - 1 / 2) / R) - B * -(x / (2 * R)) =
      (2 * (w - 1 / 2) ^ 2 - (v - 1 / 2) * x) / (2 * R ^ 2) := by
    simp only [A, B]
    field_simp
    ring
  rw [hval]
  refine div_pos ?_ (by positivity)
  have hv0 : (5 : ℝ) / 8 < v := five_eighths_lt_of_bendRadius_lt hR'
  have hx0 : x ≤ 0 := deriv_bendWidth_nonpos v
  rcases eq_or_ne (w - 1 / 2) 0 with hb0 | hb0
  · have hv1 : v < 7 / 8 := by
      by_contra! hv1
      rw [bendWidth_eq_zero hv1, hb0] at hsq
      nlinarith
    nlinarith [deriv_bendWidth_neg hv1]
  · nlinarith [mul_self_pos.2 hb0]

/-- The coordinates determine the point. -/
theorem bendMap_injective {z z' : ℝ × ℝ} (hz : 0 < bendRadius z) (hz' : bendRadius z < 1 / 4)
    (h : bendMap z = bendMap z') : z = z' := by
  have hR : bendRadius z' = bendRadius z := by
    have := congrArg Prod.snd h
    simp only [bendMap] at this
    linarith
  have hh : (z.2 - 1 / 2) * (z.1 - 1 / 2) = (z'.2 - 1 / 2) * (z'.1 - 1 / 2) := by
    have := congrArg Prod.fst h
    simp only [bendMap, bendHeight, hR] at this
    field_simp at this
    nlinarith
  have hv := five_eighths_lt_of_bendRadius_lt hz'
  have hv' := five_eighths_lt_of_bendRadius_lt (hR.trans_lt hz')
  have hs := bendRadius_sq z
  have hs' := bendRadius_sq z'
  rw [hR] at hs'
  have key : ∀ a a' b b' : ℝ, 5 / 8 < a → a < a' → b * (a - 1 / 2) = b' * (a' - 1 / 2) →
      b ^ 2 + bendWidth a = bendRadius z ^ 2 → b' ^ 2 + bendWidth a' = bendRadius z ^ 2 →
      False := by
    intro a a' b b' ha hlt hb he he'
    have h1 : bendWidth a' ≤ bendWidth a := antitone_bendWidth hlt.le
    have h2 : b ^ 2 * (a - 1 / 2) ^ 2 = b' ^ 2 * (a' - 1 / 2) ^ 2 := by
      rw [← mul_pow, ← mul_pow, hb]
    have h3 : (a - 1 / 2) ^ 2 < (a' - 1 / 2) ^ 2 := by nlinarith
    rcases eq_or_ne b' 0 with hb' | hb'
    · have hb0 : b = 0 := by
        rw [hb', zero_mul] at hb
        exact (mul_eq_zero.1 hb).resolve_right (by linarith)
      rw [hb0] at he
      rw [hb'] at he'
      rcases le_or_gt (7 / 8) a with ha7 | ha7
      · rw [bendWidth_eq_zero ha7] at he
        nlinarith
      · linarith [bendWidth_strictAnti hlt ha7]
    · nlinarith [mul_self_pos.2 hb', mul_pos (mul_self_pos.2 hb') (sub_pos.2 h3)]
  rcases lt_trichotomy z.1 z'.1 with hlt | heq | hlt
  · exact (key _ _ _ _ hv hlt hh hs.symm hs'.symm).elim
  · refine Prod.ext heq ?_
    rw [← heq] at hh
    have := mul_right_cancel₀ (by linarith : z.1 - 1 / 2 ≠ 0) hh
    linarith
  · exact (key _ _ _ _ hv' hlt hh.symm hs'.symm hs.symm).elim

/-- Every height in `[0, 1]` occurs with every radius below `1/4`. -/
theorem exists_bendMap_eq {s R : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hR : 0 < R) (hR' : R < 1 / 4) :
    ∃ z : ℝ × ℝ, z.1 ∈ Icc (0 : ℝ) 1 ∧ bendRadius z = R ∧ bendHeight z = s := by
  have hR2 : R ^ 2 ≤ bendWidth (5 / 8) := by
    rw [bendWidth_five_eighths]
    nlinarith
  obtain ⟨c, hc, hcw⟩ := intermediate_value_Icc' (show (5 : ℝ) / 8 ≤ 1 by norm_num)
    contDiff_bendWidth.continuous.continuousOn
    (⟨by rw [bendWidth_eq_zero (by norm_num)]; positivity, hR2⟩ : R ^ 2 ∈ Icc _ _)
  have hle : ∀ v ∈ Icc c 1, bendWidth v ≤ R ^ 2 := fun v hv => hcw ▸ antitone_bendWidth hv.1
  let f : ℝ → ℝ := fun v => Real.sqrt (R ^ 2 - bendWidth v) / R * (v - 1 / 2)
  have hf : Continuous f :=
    (((continuous_const.sub contDiff_bendWidth.continuous).sqrt).div_const _).mul
      (continuous_id.sub continuous_const)
  have hfc : f c = 0 := by simp [f, hcw]
  have hf1 : f 1 = 1 / 2 := by
    simp [f, bendWidth_eq_zero (show (7 : ℝ) / 8 ≤ 1 by norm_num), Real.sqrt_sq hR.le, hR.ne']
    norm_num
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc hc.2 hf.continuousOn
    (⟨by rw [hfc]; exact abs_nonneg _, by rw [hf1, abs_le]; constructor <;> linarith [hs.1, hs.2]⟩
      : |s - 1 / 2| ∈ Icc (f c) (f 1))
  have hv0 : 0 ≤ R ^ 2 - bendWidth v := sub_nonneg.2 (hle v hv)
  have hsqrt := Real.sq_sqrt hv0
  have hmem : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1, hv.1], hv.2⟩
  have hrad : ∀ b : ℝ, b ^ 2 = R ^ 2 - bendWidth v → bendRadius (v, 1 / 2 + b) = R := by
    intro b hb
    rw [bendRadius, show (1 / 2 + b - 1 / 2) = b by ring, hb, sub_add_cancel, Real.sqrt_sq hR.le]
  rcases le_total (1 / 2) s with h | h
  · refine ⟨(v, 1 / 2 + -Real.sqrt (R ^ 2 - bendWidth v)), hmem,
      hrad _ (by rw [neg_sq, hsqrt]), ?_⟩
    rw [bendHeight, hrad _ (by rw [neg_sq, hsqrt])]
    rw [abs_of_nonneg (by linarith)] at hfv
    simp only [f] at hfv
    linear_combination hfv
  · refine ⟨(v, 1 / 2 + Real.sqrt (R ^ 2 - bendWidth v)), hmem, hrad _ hsqrt, ?_⟩
    rw [bendHeight, hrad _ hsqrt]
    rw [abs_of_nonpos (by linarith)] at hfv
    simp only [f] at hfv
    linear_combination -hfv

end BordismPresentation.Fold

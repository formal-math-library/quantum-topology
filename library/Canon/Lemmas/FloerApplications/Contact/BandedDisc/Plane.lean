/-
The plane profile of a disc with bands.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The profile of a disc with bands

In the disc of radius `√5` the function `profile d` cuts out a disc with `2 d` ends on the circle
of radius `√5`, centred at the angles `π j / d`.  Near that circle, in the coordinates angle
`δ` and height `t = 5 - r ^ 2` of an end, it is `cos (2 d δ) + t ^ 2 / 2`, which does not change
under `(δ, t) ↦ (-δ, -t)`, so bands glued across two ends by that half turn continue it.  On a ray
from the centre the negative part of the profile falls strictly, which maps the cut body onto the
closed unit disc.

## Main definitions

* `FarFloer.Contact.BandedDisc.profile`, `bandProfile`: the profile in the disc and in a band.
* `FarFloer.Contact.BandedDisc.endMap`: the coordinates of an end.
* `FarFloer.Contact.BandedDisc.cutBody`: the cut body.

## Main results

* `FarFloer.Contact.BandedDisc.exists_discMap`: the cut body is a closed disc.
* `FarFloer.Contact.BandedDisc.exists_deriv_profile_neg`: the profile is regular at its zeros.
-/

open Set Function Filter Complex
open scoped Topology ContDiff Real

noncomputable section

namespace FarFloer.Contact.BandedDisc

/-- The square of the radius, kept from zero near the centre. -/
def denom (ζ : ℂ) : ℝ := normSq ζ + expNegInvGlue (4 - normSq ζ)

/-- The real part of the power that carries the ends, shifted when there are none. -/
def lobes (d : ℕ) (ζ : ℂ) : ℝ := (ζ ^ (2 * d)).re - if d = 0 then 2 else 0

/-- The profile. -/
def profile (d : ℕ) (ζ : ℂ) : ℝ := lobes d ζ / denom ζ ^ d + (5 - normSq ζ) ^ 2 / 2

/-- The profile with the lobes replaced by their negative part, which falls along rays. -/
def rayProfile (d : ℕ) (ζ : ℂ) : ℝ := min (lobes d ζ) 0 / denom ζ ^ d + (5 - normSq ζ) ^ 2 / 2

/-- The profile in a band, in the coordinates angle and height. -/
def bandProfile (d : ℕ) (z : ℂ) : ℝ := Real.cos (2 * d * z.re) + z.im ^ 2 / 2

/-- The coordinates angle and height of the `j`-th end. -/
def endMap (d j : ℕ) (z : ℂ) : ℂ :=
  exp (((Real.log (5 - z.im) / 2 : ℝ) : ℂ) + ((π * j / d + z.re : ℝ) : ℂ) * I)

/-- The disc with ends cut out by the profile. -/
def cutBody (d : ℕ) : Set ℂ := {ζ | normSq ζ ≤ 5 ∧ 0 ≤ profile d ζ}

variable {d : ℕ}

/-- The denominator is positive. -/
theorem denom_pos (ζ : ℂ) : 0 < denom ζ := by
  rcases (normSq_nonneg ζ).lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg h (expNegInvGlue.nonneg _)
  · rw [denom, ← h]
    simpa using expNegInvGlue.pos_of_pos (x := 4) (by norm_num)

/-- From radius two on the denominator is the square of the radius. -/
theorem denom_of_four_le {ζ : ℂ} (h : 4 ≤ normSq ζ) : denom ζ = normSq ζ := by
  rw [denom, expNegInvGlue.zero_of_nonpos (by linarith), add_zero]

theorem contDiff_normSq : ContDiff ℝ ∞ (fun ζ : ℂ => normSq ζ) := by
  simp only [normSq_apply]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

/-- The denominator is smooth. -/
theorem contDiff_denom : ContDiff ℝ ∞ denom :=
  contDiff_normSq.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_normSq))

/-- The lobes are smooth. -/
theorem contDiff_lobes (d : ℕ) : ContDiff ℝ ∞ (lobes d) :=
  (reCLM.contDiff.comp (contDiff_id.pow _)).sub contDiff_const

/-- The profile is smooth. -/
theorem contDiff_profile (d : ℕ) : ContDiff ℝ ∞ (profile d) :=
  ((contDiff_lobes d).div (contDiff_denom.pow d) fun ζ => (pow_pos (denom_pos ζ) d).ne').add
    (((contDiff_const.sub contDiff_normSq).pow 2).div_const 2)

/-- The band profile is smooth. -/
theorem contDiff_bandProfile (d : ℕ) : ContDiff ℝ ∞ (bandProfile d) :=
  (ContDiff.cos (contDiff_const.mul reCLM.contDiff)).add
    ((imCLM.contDiff.pow 2).div_const 2)

/-- The band profile does not change under the half turn. -/
theorem bandProfile_neg (d : ℕ) (z : ℂ) : bandProfile d (-z) = bandProfile d z := by
  simp [bandProfile]

/-- The negative part of the profile is continuous. -/
theorem continuous_rayProfile (d : ℕ) : Continuous (rayProfile d) :=
  (((contDiff_lobes d).continuous.min continuous_const).div (contDiff_denom.continuous.pow d)
    fun ζ => (pow_pos (denom_pos ζ) d).ne').add
      (((continuous_const.sub continuous_normSq).pow 2).div_const 2)

/-- The profile is at least its negative part. -/
theorem rayProfile_le (d : ℕ) (ζ : ℂ) : rayProfile d ζ ≤ profile d ζ :=
  add_le_add (div_le_div_of_nonneg_right (min_le_left _ _) (pow_pos (denom_pos ζ) d).le) le_rfl

/-- Where the lobes are negative the profile is its negative part. -/
theorem rayProfile_of_neg {ζ : ℂ} (h : lobes d ζ ≤ 0) : rayProfile d ζ = profile d ζ := by
  rw [rayProfile, profile, min_eq_left h]

/-- Where the lobes are not negative the negative part is that of the height. -/
theorem rayProfile_of_nonneg {ζ : ℂ} (h : 0 ≤ lobes d ζ) :
    rayProfile d ζ = (5 - normSq ζ) ^ 2 / 2 := by
  rw [rayProfile, min_eq_right h, zero_div, zero_add]

/-- In the closed disc the profile and its negative part are non-negative together. -/
theorem nonneg_rayProfile_iff {ζ : ℂ} : 0 ≤ rayProfile d ζ ↔ 0 ≤ profile d ζ := by
  refine ⟨fun h => h.trans (rayProfile_le d ζ), fun h => ?_⟩
  rcases le_total (lobes d ζ) 0 with hl | hl
  · rwa [rayProfile_of_neg hl]
  · rw [rayProfile_of_nonneg hl]
    positivity

/-! ### Rays -/

theorem normSq_real_smul (s : ℝ) (ζ : ℂ) : normSq (s • ζ) = s ^ 2 * normSq ζ := by
  rw [real_smul, normSq_mul, normSq_ofReal, sq]

/-- The lobes are homogeneous. -/
theorem lobes_real_smul (d : ℕ) (s : ℝ) (ζ : ℂ) :
    lobes d (s • ζ) = (s ^ 2) ^ d * lobes d ζ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lobes]
  · simp only [lobes, hd.ne', if_false, sub_zero]
    rw [real_smul, mul_pow, ← ofReal_pow, re_ofReal_mul, pow_mul]

/-- Along a ray the lobes over the denominator fall where they are negative. -/
theorem lobes_div_antitone {ζ : ℂ} (hl : lobes d ζ ≤ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    lobes d (t • ζ) / denom (t • ζ) ^ d ≤ lobes d (s • ζ) / denom (s • ζ) ^ d := by
  have hkey : s ^ 2 / denom (s • ζ) ≤ t ^ 2 / denom (t • ζ) := by
    rw [div_le_div_iff₀ (denom_pos _) (denom_pos _)]
    have h2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
    have he : expNegInvGlue (4 - t ^ 2 * normSq ζ) ≤ expNegInvGlue (4 - s ^ 2 * normSq ζ) :=
      expNegInvGlue.monotone (by nlinarith [normSq_nonneg ζ])
    simp only [denom, normSq_real_smul]
    nlinarith [mul_le_mul h2 he (expNegInvGlue.nonneg _) (sq_nonneg t)]
  have h := pow_le_pow_left₀ (div_nonneg (sq_nonneg s) (denom_pos _).le) hkey d
  rw [div_pow, div_pow] at h
  rw [lobes_real_smul, lobes_real_smul, mul_comm ((t ^ 2) ^ d), mul_comm ((s ^ 2) ^ d),
    mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonpos_left h hl

/-- The negative part of the profile falls strictly along rays up to the circle. -/
theorem rayProfile_lt {ζ : ℂ} (hζ : ζ ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t ^ 2 * normSq ζ ≤ 5) : rayProfile d (t • ζ) < rayProfile d (s • ζ) := by
  have hq := normSq_pos.2 hζ
  have h2 : s ^ 2 * normSq ζ < t ^ 2 * normSq ζ :=
    mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hst hs two_ne_zero) hq
  have hsq : (5 - normSq (t • ζ)) ^ 2 / 2 < (5 - normSq (s • ζ)) ^ 2 / 2 := by
    rw [normSq_real_smul, normSq_real_smul]
    nlinarith [mul_nonneg (sq_nonneg s) hq.le]
  rcases le_total (lobes d ζ) 0 with hl | hl
  · have hl' : ∀ r : ℝ, lobes d (r • ζ) ≤ 0 := fun r => by
      rw [lobes_real_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hl
    rw [rayProfile_of_neg (hl' t), rayProfile_of_neg (hl' s)]
    exact add_lt_add_of_le_of_lt (lobes_div_antitone hl hs hst.le) hsq
  · have hl' : ∀ r : ℝ, 0 ≤ lobes d (r • ζ) := fun r => by
      rw [lobes_real_smul]
      positivity
    rwa [rayProfile_of_nonneg (hl' t), rayProfile_of_nonneg (hl' s)]

/-- The centre is in the body. -/
theorem rayProfile_zero_pos (d : ℕ) : 0 < rayProfile d 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [rayProfile, lobes, denom]
    norm_num
  · simp [rayProfile, lobes, hd.ne']

/-- The profile is largest at the centre. -/
theorem rayProfile_le_zero {ζ : ℂ} (h : normSq ζ ≤ 5) : rayProfile d ζ ≤ rayProfile d 0 := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · exact le_rfl
  · simpa using (rayProfile_lt (d := d) hζ le_rfl one_pos (by simpa using h)).le

/-- A zero of the negative part on the closed disc is on the edge. -/
theorem rayProfile_eq_zero_iff {ζ : ℂ} (h : normSq ζ ≤ 5) :
    rayProfile d ζ = 0 ↔ (normSq ζ = 5 ∧ 0 ≤ lobes d ζ) ∨ (lobes d ζ < 0 ∧ profile d ζ = 0) := by
  rcases le_or_gt 0 (lobes d ζ) with hl | hl
  · rw [rayProfile_of_nonneg hl]
    constructor
    · intro h0
      refine Or.inl ⟨?_, hl⟩
      nlinarith [pow_eq_zero_iff (two_ne_zero (α := ℕ)) |>.1
        (show (5 - normSq ζ) ^ 2 = 0 by linarith)]
    · rintro (⟨h5, -⟩ | ⟨h1, -⟩)
      · simp [h5]
      · exact absurd h1 hl.not_gt
  · rw [rayProfile_of_neg hl.le]
    exact ⟨fun h0 => Or.inr ⟨hl, h0⟩, fun h0 => h0.elim (fun h' => absurd h'.2 hl.not_ge) And.right⟩

/-- On the circle the negative part is not positive. -/
theorem rayProfile_nonpos_of_eq {ζ : ℂ} (h : normSq ζ = 5) : rayProfile d ζ ≤ 0 := by
  rw [rayProfile, h, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (pow_pos (denom_pos ζ) d).le

/-! ### The cut body as a disc -/

/-- The cut body is compact. -/
theorem isCompact_cutBody (d : ℕ) : IsCompact (cutBody d) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_normSq continuous_const).inter
      (isClosed_le continuous_const (contDiff_profile d).continuous)) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√5, fun ζ hζ => ?_⟩
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg ζ), ← normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt hζ.1

/-- The radial map of the cut body onto the unit disc. -/
def radialMap (d : ℕ) (ζ : ℂ) : ℂ := ((1 - rayProfile d ζ / rayProfile d 0) / ‖ζ‖) • ζ

/-- The radial map is continuous. -/
theorem continuous_radialMap (d : ℕ) : Continuous (radialMap d) := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | hζ
  · have h0 : Tendsto (fun x => 1 - rayProfile d x / rayProfile d 0) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun x => 1 - rayProfile d x / rayProfile d 0 :=
        continuous_const.sub ((continuous_rayProfile d).div_const _)
      simpa [(rayProfile_zero_pos d).ne'] using hc.tendsto 0
    rw [ContinuousAt, show radialMap d 0 = 0 by simp [radialMap]]
    refine squeeze_zero_norm (fun x => ?_) (by simpa using h0.norm)
    rcases eq_or_ne x 0 with rfl | hx
    · simp [radialMap]
    · rw [radialMap, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx),
        Real.norm_eq_abs]
  · exact (((continuousAt_const (y := (1 : ℝ))).sub
      ((continuous_rayProfile d).continuousAt.div_const _)).div continuous_norm.continuousAt
        (norm_ne_zero_iff.2 hζ)).smul continuousAt_id

/-- On the cut body the radial map has the norm of the fall of the profile. -/
theorem norm_radialMap {ζ : ℂ} (h : normSq ζ ≤ 5) :
    ‖radialMap d ζ‖ = 1 - rayProfile d ζ / rayProfile d 0 := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp [radialMap, (rayProfile_zero_pos d).ne']
  · rw [radialMap, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ),
      Real.norm_eq_abs, abs_of_nonneg]
    rw [sub_nonneg, div_le_one (rayProfile_zero_pos d)]
    exact rayProfile_le_zero h

/-- The radial map is injective on the cut body. -/
theorem injOn_radialMap (d : ℕ) : InjOn (radialMap d) (cutBody d) := by
  intro x hx y hy he
  have hn := congrArg (‖·‖) he
  simp only [norm_radialMap hx.1, norm_radialMap hy.1, sub_right_inj,
    div_left_inj' (rayProfile_zero_pos d).ne'] at hn
  rcases eq_or_ne x 0 with rfl | hx0
  · by_contra hy0
    have := rayProfile_lt (d := d) (Ne.symm hy0) le_rfl one_pos (by simpa using hy.1)
    simp [hn] at this
  rcases eq_or_ne y 0 with rfl | hy0
  · have := rayProfile_lt (d := d) hx0 le_rfl one_pos (by simpa using hx.1)
    simp [hn] at this
  have hpos : 0 < 1 - rayProfile d x / rayProfile d 0 := by
    rw [sub_pos, div_lt_one (rayProfile_zero_pos d)]
    simpa using rayProfile_lt (d := d) hx0 le_rfl one_pos (by simpa using hx.1)
  have hray : x = (‖x‖ / ‖y‖) • y := by
    simp only [radialMap, ← hn] at he
    have h := congrArg (fun v => (‖x‖ / (1 - rayProfile d x / rayProfile d 0)) • v) he
    simp only [smul_smul] at h
    rw [show ‖x‖ / (1 - rayProfile d x / rayProfile d 0) *
      ((1 - rayProfile d x / rayProfile d 0) / ‖x‖) = 1 by field_simp, one_smul] at h
    refine h.trans (congrArg (· • y) ?_)
    field_simp
  set s := ‖x‖ / ‖y‖
  rcases lt_trichotomy s 1 with hs | hs | hs
  · have := rayProfile_lt (d := d) hy0 (show 0 ≤ s by positivity) hs (by simpa using hy.1)
    rw [one_smul, ← hray, hn] at this
    exact absurd this (lt_irrefl _)
  · rw [hray, hs, one_smul]
  · have := rayProfile_lt (d := d) hy0 zero_le_one hs (by
      rw [← normSq_real_smul, ← hray]; exact hx.1)
    rw [one_smul, ← hray, hn] at this
    exact absurd this (lt_irrefl _)

/-- The radial map takes every value in the closed disc. -/
theorem exists_radialMap_eq {w : ℂ} (hw : ‖w‖ ≤ 1) : ∃ ζ ∈ cutBody d, radialMap d ζ = w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine ⟨0, ⟨by simp, (rayProfile_zero_pos d).le.trans (rayProfile_le d 0)⟩, by simp [radialMap]⟩
  have hn := norm_pos_iff.2 hw0
  set c := √5 / ‖w‖
  have hcont : ContinuousOn (fun s : ℝ => rayProfile d (s • w)) (Icc 0 c) :=
    ((continuous_rayProfile d).comp (continuous_id.smul continuous_const)).continuousOn
  have hc5 : normSq (c • w) = 5 := by
    rw [normSq_real_smul, normSq_eq_norm_sq, div_pow, Real.sq_sqrt (by norm_num),
      div_mul_cancel₀ _ (pow_ne_zero 2 hn.ne')]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (show 0 ≤ c by positivity) hcont
    (show rayProfile d 0 * (1 - ‖w‖) ∈ Icc (rayProfile d (c • w)) (rayProfile d ((0 : ℝ) • w)) by
      rw [zero_smul]
      exact ⟨(rayProfile_nonpos_of_eq hc5).trans
        (mul_nonneg (rayProfile_zero_pos d).le (by linarith)),
        mul_le_of_le_one_right (rayProfile_zero_pos d).le (by linarith)⟩)
  have h5 : normSq (s • w) ≤ 5 := by
    rw [← hc5, normSq_real_smul, normSq_real_smul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (normSq_nonneg w)
  refine ⟨s • w, ⟨h5, nonneg_rayProfile_iff.1 ?_⟩, ?_⟩
  · rw [show rayProfile d (s • w) = _ from he]
    exact mul_nonneg (rayProfile_zero_pos d).le (by linarith)
  · have hs0 : 0 < s := by
      refine hs.1.lt_of_ne fun h0 => ?_
      simp only [← h0, zero_smul] at he
      nlinarith [mul_pos (rayProfile_zero_pos d) hn]
    rw [radialMap, show rayProfile d (s • w) = _ from he, norm_smul, Real.norm_of_nonneg hs0.le,
      smul_smul, mul_div_cancel_left₀ _ (rayProfile_zero_pos d).ne', sub_sub_cancel]
    rw [show ‖w‖ / (s * ‖w‖) * s = 1 by field_simp, one_smul]

/-- **The cut body is a closed disc**, by a map that sends the unit circle to the zeros of the
negative part of the profile and scales the points of the lobes on it by `√5`. -/
theorem exists_discMap (d : ℕ) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (Metric.closedBall 0 1) ∧ InjOn Q (Metric.closedBall 0 1) ∧
      Q '' Metric.closedBall 0 1 = cutBody d ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖w‖ = 1 ↔ rayProfile d (Q w) = 0) ∧
      ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ lobes d w → Q w = √5 • w := by
  have := isCompact_iff_compactSpace.1 (isCompact_cutBody d)
  let P : cutBody d → Metric.closedBall (0 : ℂ) 1 := fun ζ => ⟨radialMap d ζ, by
    rw [mem_closedBall_zero_iff, norm_radialMap ζ.2.1, sub_le_self_iff]
    exact div_nonneg (nonneg_rayProfile_iff.2 ζ.2.2) (rayProfile_zero_pos d).le⟩
  have hP : Bijective P := ⟨fun a b h => Subtype.ext
      (injOn_radialMap d a.2 b.2 (congrArg Subtype.val h)), fun w => by
    obtain ⟨ζ, hζ, h⟩ := exists_radialMap_eq (d := d) (mem_closedBall_zero_iff.1 w.2)
    exact ⟨⟨ζ, hζ⟩, Subtype.ext h⟩⟩
  have hPc : Continuous P := ((continuous_radialMap d).comp continuous_subtype_val).subtype_mk _
  let e : cutBody d ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P hP)
  classical
  let Q : ℂ → ℂ := fun w => if h : w ∈ Metric.closedBall (0 : ℂ) 1 then (e.symm ⟨w, h⟩ : ℂ) else 0
  have hQ : ∀ w (h : w ∈ Metric.closedBall (0 : ℂ) 1), Q w = (e.symm ⟨w, h⟩ : ℂ) :=
    fun w h => dif_pos h
  have hrad : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Q w ∈ cutBody d ∧ radialMap d (Q w) = w := by
    intro w h
    rw [hQ w h]
    exact ⟨(e.symm ⟨w, h⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨w, h⟩)⟩
  refine ⟨Q, ?_, fun a ha b hb he => ?_, ?_, fun w hw => ?_, fun w hw hl => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun w => ?_
    exact (hQ w w.2).symm
  · rw [← (hrad a ha).2, ← (hrad b hb).2, he]
  · ext ζ
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hrad w hw).1
    · intro hζ
      refine ⟨radialMap d ζ, (P ⟨ζ, hζ⟩).2, ?_⟩
      exact injOn_radialMap d (hrad _ (P ⟨ζ, hζ⟩).2).1 hζ (hrad _ (P ⟨ζ, hζ⟩).2).2
  · conv_lhs => rw [← (hrad w hw).2, norm_radialMap (hrad w hw).1.1]
    simp [(rayProfile_zero_pos d).ne']
  · have hmem : w ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    have h5 : normSq (√5 • w) = 5 := by
      rw [normSq_real_smul, normSq_eq_norm_sq, hw, Real.sq_sqrt (by norm_num)]
      norm_num
    have h0 : rayProfile d (√5 • w) = 0 :=
      (rayProfile_eq_zero_iff h5.le).2 (Or.inl ⟨h5, by rw [lobes_real_smul]; positivity⟩)
    refine injOn_radialMap d (hrad w hmem).1 ⟨h5.le, h0.ge.trans (rayProfile_le d _)⟩
      ((hrad w hmem).2.trans ?_)
    rw [radialMap, h0, zero_div, sub_zero, norm_smul, hw, mul_one, Real.norm_of_nonneg
      (Real.sqrt_nonneg 5), smul_smul, one_div_mul_cancel (by positivity), one_smul]

/-! ### Regularity -/

/-- **The profile is regular at its zeros inside the circle**: it falls along the ray. -/
theorem exists_deriv_profile_neg {ζ : ℂ} (h5 : normSq ζ < 5) (h0 : profile d ζ = 0) :
    lobes d ζ < 0 ∧ fderiv ℝ (profile d) ζ ζ < 0 := by
  have hl : lobes d ζ < 0 := by
    by_contra! hl
    have : 0 < profile d ζ := add_pos_of_nonneg_of_pos
      (div_nonneg hl (pow_pos (denom_pos ζ) d).le) (by nlinarith)
    linarith
  have hq : 0 < normSq ζ := normSq_pos.2 fun h => by
    subst h
    have := rayProfile_zero_pos d
    rw [rayProfile_of_neg hl.le, h0] at this
    exact lt_irrefl _ this
  refine ⟨hl, ?_⟩
  set u : ℝ → ℝ := fun s => lobes d (s • ζ) / denom (s • ζ) ^ d with hu
  have hline : HasDerivAt (fun s : ℝ => s • ζ) ζ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const ζ
  have hud : DifferentiableAt ℝ u 1 := by
    have h : ContDiff ℝ ∞ fun z => lobes d z / denom z ^ d :=
      (contDiff_lobes d).div (contDiff_denom.pow d) fun z => (pow_pos (denom_pos z) d).ne'
    exact DifferentiableAt.comp (g := fun z => lobes d z / denom z ^ d) (1 : ℝ)
      (h.differentiable (by simp) _) hline.differentiableAt
  have hu0 : deriv u 1 ≤ 0 := by
    have hmono : AntitoneOn u (Ioo (0 : ℝ) 2) := fun a ha b _ hab =>
      lobes_div_antitone hl.le ha.1.le hab
    rw [← derivWithin_of_isOpen isOpen_Ioo (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 by norm_num)]
    exact hmono.derivWithin_nonpos
  have hsq : HasDerivAt (fun s : ℝ => (5 - s ^ 2 * normSq ζ) ^ 2 / 2)
      (-(2 * normSq ζ * (5 - normSq ζ))) 1 := by
    refine ((((hasDerivAt_pow 2 (1 : ℝ)).mul_const (normSq ζ)).const_sub 5).pow 2).div_const 2
      |>.congr_deriv ?_
    simp
    ring
  have h1 : HasDerivAt (fun s : ℝ => profile d (s • ζ)) (fderiv ℝ (profile d) ζ ζ) 1 := by
    refine HasFDerivAt.comp_hasDerivAt (l := profile d) (f := fun s : ℝ => s • ζ) (1 : ℝ) ?_ hline
    rw [one_smul]
    exact ((contDiff_profile d).differentiable (by simp) ζ).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => profile d (s • ζ))
      (deriv u 1 + -(2 * normSq ζ * (5 - normSq ζ))) 1 := by
    refine (hud.hasDerivAt.add hsq).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, hu, profile, normSq_real_smul]
  rw [h1.unique h2]
  nlinarith [mul_pos hq (sub_pos.2 h5)]

/-! ### The ends -/

variable {j k : ℕ}

/-- The square of the radius in the coordinates of an end. -/
theorem normSq_endMap {z : ℂ} (hz : z.im < 5) : normSq (endMap d j z) = 5 - z.im := by
  rw [endMap, normSq_eq_norm_sq, norm_exp]
  have : (((Real.log (5 - z.im) / 2 : ℝ) : ℂ) + ((π * j / d + z.re : ℝ) : ℂ) * I).re =
      Real.log (5 - z.im) / 2 := by simp
  rw [this, sq, ← Real.exp_add, add_halves, Real.exp_log (by linarith)]

/-- The power in the coordinates of an end. -/
theorem endMap_pow (hd : 0 < d) {z : ℂ} (hz : z.im < 5) :
    endMap d j z ^ (2 * d) = (((5 - z.im) ^ d : ℝ) : ℂ) * exp ((2 * d * z.re : ℝ) * I) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [endMap, ← exp_nat_mul, ← Real.exp_log (show 0 < 5 - z.im by linarith), ← Real.exp_nat_mul,
    ofReal_exp, ← exp_add, Real.log_exp, exp_eq_exp_iff_exists_int]
  refine ⟨(j : ℤ), ?_⟩
  push_cast
  field_simp
  ring

/-- The lobes in the coordinates of an end. -/
theorem lobes_endMap (hd : 0 < d) {z : ℂ} (hz : z.im < 5) :
    lobes d (endMap d j z) = (5 - z.im) ^ d * Real.cos (2 * d * z.re) := by
  rw [lobes, if_neg hd.ne', sub_zero, endMap_pow hd hz, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- **In an end the profile is the band profile.** -/
theorem profile_endMap (hd : 0 < d) {z : ℂ} (hz : z.im ≤ 1) :
    profile d (endMap d j z) = bandProfile d z := by
  rw [profile, bandProfile, lobes_endMap hd (by linarith), denom_of_four_le,
    normSq_endMap (by linarith)]
  · rw [mul_div_cancel_left₀ _ (pow_ne_zero d (by linarith : (5 : ℝ) - z.im ≠ 0)), sub_sub_cancel]
  · rw [normSq_endMap (by linarith)]
    linarith

/-- Each end coordinate is smooth. -/
theorem contDiffAt_endMap {z : ℂ} (hz : z.im < 5) : ContDiffAt ℝ ∞ (endMap d j) z := by
  have hA : ContDiffAt ℝ ∞ (fun w : ℂ => ((Real.log (5 - w.im) / 2 : ℝ) : ℂ) +
      ((π * j / d + w.re : ℝ) : ℂ) * I) z :=
    (ofRealCLM.contDiff.contDiffAt.comp z
      ((ContDiffAt.log (contDiffAt_const.sub imCLM.contDiff.contDiffAt)
        (sub_ne_zero.2 hz.ne')).div_const 2)).add ((ofRealCLM.contDiff.contDiffAt.comp z
          (contDiffAt_const.add reCLM.contDiff.contDiffAt)).mul contDiffAt_const)
  exact Complex.contDiff_exp.contDiffAt.comp z hA

/-- The derivative of an end coordinate: it preserves orientation. -/
theorem hasFDerivAt_endMap {z : ℂ} (hz : z.im < 5) :
    HasFDerivAt (endMap d j) (endMap d j z • ((-(2 * (5 - z.im))⁻¹) • ofRealCLM.comp imCLM +
      I • ofRealCLM.comp reCLM) : ℂ →L[ℝ] ℂ) z := by
  have h1 : HasFDerivAt (fun w : ℂ => Real.log (5 - w.im) / 2)
      ((-(2 * (5 - z.im))⁻¹) • imCLM) z := by
    have := HasFDerivAt.log ((imCLM.hasFDerivAt (x := z)).const_sub (5 : ℝ)) (sub_ne_zero.2 hz.ne')
    refine (this.mul_const (2⁻¹ : ℝ)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext; simp [mul_comm, mul_left_comm]
    · exact Eventually.of_forall fun w => by simp [div_eq_mul_inv]
  have h2 : HasFDerivAt (fun w : ℂ => π * j / d + w.re) reCLM z :=
    (reCLM.hasFDerivAt (x := z)).const_add _
  have h3 := ((ofRealCLM.hasFDerivAt.comp z h1).add
    ((ofRealCLM.hasFDerivAt.comp z h2).mul_const I)).cexp
  refine h3.congr_fderiv ?_
  ext; simp [endMap]

/-- Two points of ends with one image are equal. -/
theorem endMap_eq_endMap (hd : 0 < d) (hj : j < 2 * d) (hk : k < 2 * d) {z w : ℂ}
    (hz : z.im < 5) (hw : w.im < 5) (hz' : |z.re| < π / (2 * d)) (hw' : |w.re| < π / (2 * d))
    (h : endMap d j z = endMap d k w) : j = k ∧ z = w := by
  have him : z.im = w.im := by
    have := congrArg normSq h
    rw [normSq_endMap hz, normSq_endMap hw] at this
    linarith
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have hre : π * j / d + z.re = π * k / d + w.re + m * (2 * π) := by
    simpa [him] using congrArg Complex.im hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_lt, lt_div_iff₀ (by positivity), neg_lt] at hz' hw'
  set e : ℤ := (j : ℤ) - k - 2 * d * m with he
  have hπ := Real.pi_pos
  have heq : π * (e : ℝ) / d = w.re - z.re := by
    rw [he]
    push_cast
    field_simp at hre ⊢
    linarith
  have hlt : |(e : ℝ)| < 1 := by
    have h1 : |w.re - z.re| < π / d := by
      rw [abs_lt, lt_div_iff₀ hd', neg_lt, lt_div_iff₀ hd']
      have h1 := hz'.1
      have h2 := hw'.1
      rw [lt_div_iff₀ (by positivity)] at h1 h2
      constructor <;> nlinarith [hz'.2, hw'.2]
    rw [← heq, abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hd'] at h1
    have := (div_lt_div_iff_of_pos_right hd').1 h1
    nlinarith
  have he0 : e = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  have hjk : j = k := by
    have hm0 : m = 0 := by
      rcases lt_trichotomy m 0 with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    rw [hm0] at he
    omega
  refine ⟨hjk, Complex.ext ?_ him⟩
  rw [he0] at heq
  simp at heq
  linarith

/-- A point of the annulus off the rays where the power is negative is in an end. -/
theorem exists_endMap_eq (hd : 0 < d) {ζ : ℂ} (hζ : ζ ^ (2 * d) ∈ slitPlane) :
    ∃ j < 2 * d, ∃ z : ℂ, |z.re| < π / (2 * d) ∧ z.im = 5 - normSq ζ ∧ endMap d j z = ζ := by
  have h0 : ζ ≠ 0 := fun h => slitPlane_ne_zero hζ (by rw [h, zero_pow (by omega)])
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set φ := (ζ ^ (2 * d)).arg
  have hφ : |φ| < π := abs_lt.2 ⟨neg_pi_lt_arg _,
    lt_of_le_of_ne (arg_le_pi _) ((mem_slitPlane_iff_arg.1 hζ).1)⟩
  have hroot : exp (((ζ.arg - φ / (2 * d) : ℝ) : ℂ) * I) ^ (2 * d) = 1 := by
    have hn : (ζ ^ (2 * d)) = (‖ζ‖ ^ (2 * d) : ℝ) * exp ((φ : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (ζ ^ (2 * d))]
      rw [norm_pow]
    have hn' : (ζ ^ (2 * d)) = (‖ζ‖ ^ (2 * d) : ℝ) * exp (((2 * d * ζ.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I ζ]
      rw [mul_pow, ← exp_nat_mul, ofReal_pow]
      push_cast
      ring_nf
    have he := mul_left_cancel₀ (by exact_mod_cast (pow_pos (norm_pos_iff.2 h0) _).ne')
      (hn'.symm.trans hn)
    rw [← exp_nat_mul, show ((2 * d : ℕ) : ℂ) * (((ζ.arg - φ / (2 * d) : ℝ) : ℂ) * I) =
      ((2 * d * ζ.arg : ℝ) : ℂ) * I - (φ : ℂ) * I by
        have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
        push_cast; field_simp, exp_sub, he,
      div_self (exp_ne_zero _)]
  have : NeZero (2 * d) := ⟨by omega⟩
  obtain ⟨j, hj, hje⟩ := (Complex.isPrimitiveRoot_exp (2 * d) (by omega)).eq_pow_of_pow_eq_one hroot
  refine ⟨j, hj, ⟨φ / (2 * d), 5 - normSq ζ⟩, ?_, rfl, ?_⟩
  · rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * d by positivity)]
    gcongr
  · rw [endMap, exp_add, sub_sub_cancel, ← ofReal_exp, normSq_eq_norm_sq,
      Real.log_pow, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (norm_pos_iff.2 h0)]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I ζ]
    refine congrArg _ ?_
    rw [← exp_nat_mul] at hje
    rw [ofReal_add, add_mul, exp_add, show ((π * j / d : ℝ) : ℂ) * I =
      (j : ℂ) * (2 * π * I / ((2 * d : ℕ) : ℂ)) by push_cast; field_simp, hje, ← exp_add]
    push_cast
    ring_nf

end FarFloer.Contact.BandedDisc

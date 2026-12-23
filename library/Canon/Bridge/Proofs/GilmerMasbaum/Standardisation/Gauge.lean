/-
The regions cut out in the standard square by the two gauges of a loop.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopCurve
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.PathConnected

/-!
# The regions of a loop in the square

The two gauges of a loop are continuous.  Below the level `1` the outer gauge keeps to
`[-4 / 5, 4 / 5] × [-4 / 5, 1]` and the inner one to `[-7 / 20, 7 / 20] × [9 / 20, 1]`, where
the outer one is less than `1`.  The three regions that they cut out are connected, and under the
middle of the bottom the outer level is flat.

## Main results

* `Standardisation.continuous_uGauge`.
* `Standardisation.outerGauge_le_one_bounds`, `Standardisation.innerGauge_le_one_bounds`.
* `Standardisation.isPreconnected_outerRegion`, `isPreconnected_innerRegion`,
  `isPreconnected_innerComplement`.
-/

noncomputable section

open Set Filter Complex
open scoped Topology

namespace Standardisation

variable {w r : ℝ}

/-- The gauge vanishes at the origin. -/
theorem uGauge_zero : uGauge w r 0 = 0 := by simp [uGauge]

/-- The gauge is homogeneous for all non-negative factors. -/
theorem uGauge_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    uGauge w r (a • z) = a * uGauge w r z := by
  rcases ha.lt_or_eq with h | h
  · exact uGauge_smul h w r z
  · subst h
    simp [uGauge_zero]

/-- The gauge is bounded by a multiple of the norm. -/
theorem abs_uGauge_le (hw : 0 < w) (hr : 0 < r) (z : ℂ) :
    |uGauge w r z| ≤ (1 / w + 2 / r) * ‖z‖ := by
  obtain ⟨hs0, hs1⟩ := sideWeight_mem z
  obtain ⟨hf0, hf1⟩ := flatWeight_mem z
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  have h1 : sideWeight z * (|z.re| / w) ≤ ‖z‖ / w :=
    (mul_le_of_le_one_left (by positivity) hs1).trans (div_le_div_of_nonneg_right hre hw.le)
  have h2 : |flatWeight z * -z.im + (1 - flatWeight z) * ‖z‖| ≤ 2 * ‖z‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_norm, abs_of_nonneg hf0, abs_of_nonneg (sub_nonneg.2 hf1)]
    nlinarith [norm_nonneg z, abs_nonneg z.im]
  simp only [uGauge]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (show 0 ≤ sideWeight z * (|z.re| / w) by positivity), abs_mul,
    abs_of_nonneg (sub_nonneg.2 hs1), abs_div, abs_of_pos hr, add_mul]
  refine add_le_add (h1.trans_eq (by ring)) ?_
  refine (mul_le_of_le_one_left (by positivity) (by linarith)).trans ?_
  rw [div_le_iff₀ hr]
  refine h2.trans_eq ?_
  field_simp

/-- **The gauge is continuous.** -/
theorem continuous_uGauge (hw : 0 < w) (hr : 0 < r) : Continuous (uGauge w r) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, uGauge_zero]
    refine squeeze_zero_norm (fun y => abs_uGauge_le hw hr y) ?_
    simpa using ((continuous_norm (E := ℂ)).tendsto 0).const_mul (1 / w + 2 / r)
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hs : ContinuousAt sideWeight z :=
      Real.smoothTransition.continuous.continuousAt.comp
        (continuousAt_const.add ((continuousAt_const.mul continuous_im.continuousAt).div
          continuous_norm.continuousAt hn))
    have hf : ContinuousAt flatWeight z :=
      Real.smoothTransition.continuous.continuousAt.comp
        (((continuousAt_const.mul continuous_im.continuousAt).div
          continuous_norm.continuousAt hn).sub continuousAt_const)
    exact (hs.mul (continuous_re.abs.continuousAt.div_const _)).add
      ((continuousAt_const.sub hs).mul
        (((hf.mul continuous_im.neg.continuousAt).add
          ((continuousAt_const.sub hf).mul continuous_norm.continuousAt)).div_const _))

/-- Below the level the gauge keeps within `max w r` to the sides and downwards. -/
theorem uGauge_le_one_bounds (hw : 0 < w) (hr : 0 < r) {z : ℂ} (h : uGauge w r z ≤ 1) :
    |z.re| ≤ max w r ∧ -z.im ≤ max w r := by
  have hM : 0 < max w r := lt_max_of_lt_left hw
  rcases le_or_gt 0 z.im with hz | hz
  · rw [uGauge_of_im_nonneg hz, div_le_one hw] at h
    exact ⟨h.trans (le_max_left _ _), by linarith⟩
  · have hu := uGauge_pos hw hr (w := w) (r := r) (z := z) (Or.inr hz)
    have h1 : uGauge w r ((uGauge w r z)⁻¹ • z) = 1 := by
      rw [uGauge_smul (inv_pos.2 hu), inv_mul_cancel₀ hu.ne']
    have hi : ((uGauge w r z)⁻¹ • z).im < 0 := by
      simpa using mul_neg_of_pos_of_neg (inv_pos.2 hu) hz
    obtain ⟨ha, hb⟩ := level_bound hw hr h1 hi
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hu)] at ha hb
    rw [inv_mul_le_iff₀ hu] at ha
    rw [← mul_neg, inv_mul_le_iff₀ hu] at hb
    constructor <;> nlinarith

/-- Where the outer gauge is at most `1`, below the top edge, is well inside the square. -/
theorem outerGauge_le_one_bounds {z : ℂ} (h : outerGauge z ≤ 1) :
    |z.re| ≤ 4 / 5 ∧ -(4 / 5) ≤ z.im := by
  obtain ⟨h1, h2⟩ := uGauge_le_one_bounds (by norm_num) (by norm_num) h
  rw [show max (13 / 20 : ℝ) (4 / 5) = 4 / 5 by norm_num] at h1 h2
  exact ⟨h1, by linarith⟩

/-- Where the inner gauge is at most `1` is in the upper middle of the square. -/
theorem innerGauge_le_one_bounds {z : ℂ} (h : innerGauge z ≤ 1) :
    |z.re| ≤ 7 / 20 ∧ 9 / 20 ≤ z.im := by
  obtain ⟨h1, h2⟩ := uGauge_le_one_bounds (by norm_num) (by norm_num) h
  rw [show max (7 / 20 : ℝ) (1 / 4) = 7 / 20 by norm_num] at h1 h2
  simp at h1 h2
  exact ⟨h1, by linarith⟩

/-- The outer gauge at and above the axis. -/
theorem outerGauge_of_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : outerGauge z = |z.re| / (13 / 20) :=
  uGauge_of_im_nonneg h

/-- The inner gauge at and above the height `4 / 5`. -/
theorem innerGauge_of_le_im {z : ℂ} (h : 4 / 5 ≤ z.im) : innerGauge z = |z.re| / (7 / 20) := by
  rw [innerGauge, uGauge_of_im_nonneg (by simp; linarith)]
  simp

/-- Inside the inner curve is inside the outer one. -/
theorem outerGauge_lt_one_of_innerGauge_le_one {z : ℂ} (h : innerGauge z ≤ 1) :
    outerGauge z < 1 := by
  obtain ⟨h1, h2⟩ := innerGauge_le_one_bounds h
  rw [outerGauge_of_im_nonneg (by linarith), div_lt_one (by norm_num)]
  linarith

/-- Under the middle of the bottom the outer gauge only sees the height. -/
theorem outerGauge_stick {z : ℂ} (hy : z.im < 0) (hx : |z.re| ≤ 3 / 16 * -z.im) :
    outerGauge z = -z.im / (4 / 5) := by
  have hz : z ≠ 0 := fun h => by simp [h] at hy
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hb : ‖z‖ ≤ 51 / 50 * -z.im := by
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply] at hsq
    have hx2 : z.re * z.re ≤ 9 / 256 * (z.im * z.im) := by
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith
  have hflat : flatWeight z = 1 := Real.smoothTransition.one_of_one_le <| by
    have : 196 / 5 ≤ -40 * z.im / ‖z‖ := by
      rw [le_div_iff₀ hn]
      linarith
    linarith
  have hside : sideWeight z = 0 := sideWeight_eq_zero hz (by linarith)
  simp [outerGauge, uGauge, hflat, hside]

/-- The region of the square inside the outer curve. -/
theorem isPreconnected_outerRegion : IsPreconnected {z : ℂ | z.im ≤ 1 ∧ outerGauge z < 1} := by
  have h : StarConvex ℝ 0 {z : ℂ | z.im ≤ 1 ∧ outerGauge z < 1} := by
    refine starConvex_zero_iff.2 fun z hz a ha ha' => ⟨?_, ?_⟩
    · simp only [Complex.smul_im, smul_eq_mul]
      nlinarith [hz.1]
    · rw [outerGauge, uGauge_smul_nonneg ha]
      change a * outerGauge z < 1
      rcases ha'.lt_or_eq with h | h
      · nlinarith [hz.2]
      · subst h; simpa using hz.2
  exact (h.isPathConnected ⟨by simp, by simp [outerGauge, uGauge_zero]⟩).isConnected.isPreconnected

/-- The centre of the inner gauge. -/
def innerCentre : ℂ := ((4 / 5 : ℝ) : ℂ) * I

/-- Scaling about the centre of the inner gauge. -/
theorem innerGauge_homothety {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    innerGauge (innerCentre + a • (z - innerCentre)) = a * innerGauge z := by
  simp only [innerGauge, innerCentre, add_sub_cancel_left, uGauge_smul_nonneg ha]

/-- The region of the square inside the inner curve. -/
theorem isPreconnected_innerRegion : IsPreconnected {z : ℂ | z.im ≤ 1 ∧ innerGauge z < 1} := by
  have h0 : innerCentre ∈ {z : ℂ | z.im ≤ 1 ∧ innerGauge z < 1} := by
    refine ⟨by simp [innerCentre]; norm_num, ?_⟩
    simp [innerGauge, innerCentre, uGauge_zero]
  have h : StarConvex ℝ innerCentre {z : ℂ | z.im ≤ 1 ∧ innerGauge z < 1} := by
    intro z hz a b ha hb hab
    have he : a • innerCentre + b • z = innerCentre + b • (z - innerCentre) := by
      rw [smul_sub, show a = 1 - b by linarith, sub_smul, one_smul]
      abel
    rw [he]
    refine ⟨?_, ?_⟩
    · simp [innerCentre]
      nlinarith [hz.1]
    · rw [innerGauge_homothety hb]
      rcases (show b ≤ 1 by linarith).lt_or_eq with h | h
      · nlinarith [hz.2]
      · subst h; simpa using hz.2
  exact (h.isPathConnected h0).isConnected.isPreconnected

/-- The region of the square outside the inner curve. -/
theorem isPreconnected_innerComplement :
    IsPreconnected {z : ℂ | z ∈ stdSquare ∧ 1 < innerGauge z} := by
  set J := {z : ℂ | z ∈ stdSquare ∧ 1 < innerGauge z}
  set B : Set ℂ := ((Icc (-1 : ℝ) (-(2 / 5)) ×ℂ Icc (-1 : ℝ) 1) ∪
    (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) (11 / 25))) ∪ (Icc (2 / 5 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) with hB
  have hconv : ∀ (a b c d : ℝ), Convex ℝ (Icc a b ×ℂ Icc c d) := fun a b c d =>
    ((convex_Icc a b).linear_preimage Complex.reLm).inter
      ((convex_Icc c d).linear_preimage Complex.imLm)
  have hBc : IsPreconnected B := by
    refine (((hconv _ _ _ _).isPreconnected).union (-1 - I) ?_ ?_
      ((hconv _ _ _ _).isPreconnected)).union (1 - I) (Or.inr ?_) ?_
      ((hconv _ _ _ _).isPreconnected) <;> rw [mem_reProdIm] <;> norm_num
  have hBJ : B ⊆ J := by
    intro z hz
    have hsq : z ∈ stdSquare := by
      simp only [hB, mem_union, mem_reProdIm, stdSquare, mem_Icc] at hz ⊢
      rcases hz with (h | h) | h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    refine ⟨hsq, lt_of_not_ge fun hle => ?_⟩
    obtain ⟨h1, h2⟩ := innerGauge_le_one_bounds hle
    rw [abs_le] at h1
    simp only [hB, mem_union, mem_reProdIm, mem_Icc] at hz
    rcases hz with (h | h) | h <;> linarith
  refine isPreconnected_of_forall (-I) fun z hz => ?_
  have hI : -I ∈ B := Or.inl (Or.inr (by rw [mem_reProdIm]; norm_num))
  -- a segment in the region that ends in the frame
  obtain ⟨e, heB, hseg⟩ : ∃ e ∈ B, segment ℝ z e ⊆ J := by
    obtain ⟨hsq, hg⟩ := hz
    have hsq' := hsq
    simp only [stdSquare, mem_reProdIm, mem_Icc] at hsq'
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := hsq'
    by_cases hzB : z ∈ B
    · exact ⟨z, hzB, by simpa using ⟨hsq, hg⟩⟩
    simp only [hB, mem_union, mem_reProdIm, mem_Icc, not_or, not_and, not_le] at hzB
    obtain ⟨⟨hl, hbot⟩, hrt⟩ := hzB
    have hy : 11 / 25 < z.im := by
      by_contra h
      exact absurd (hbot ⟨x0, x1⟩ y0) (by linarith)
    rcases le_or_gt (4 / 5) z.im with h45 | h45
    · rw [innerGauge_of_le_im h45, one_lt_div (by norm_num)] at hg
      rcases le_or_gt 0 z.re with hre | hre
      · rw [abs_of_nonneg hre] at hg
        refine ⟨⟨1, z.im⟩, Or.inr (by rw [mem_reProdIm]; norm_num [y0, y1]), ?_⟩
        rintro p ⟨a, b, ha, hb, hab, rfl⟩
        have hr : (a • z + b • (⟨1, z.im⟩ : ℂ)).re = a * z.re + b := by simp
        have hi : (a • z + b • (⟨1, z.im⟩ : ℂ)).im = z.im := by
          simp [← add_mul, hab]
        refine ⟨?_, ?_⟩
        · rw [stdSquare, mem_reProdIm, hr, hi]
          exact ⟨⟨by nlinarith, by nlinarith⟩, y0, y1⟩
        · rw [innerGauge_of_le_im (by rw [hi]; exact h45), hr, one_lt_div (by norm_num)]
          exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
      · rw [abs_of_neg hre] at hg
        refine ⟨⟨-1, z.im⟩, Or.inl (Or.inl (by rw [mem_reProdIm]; norm_num [y0, y1])), ?_⟩
        rintro p ⟨a, b, ha, hb, hab, rfl⟩
        have hr : (a • z + b • (⟨-1, z.im⟩ : ℂ)).re = a * z.re - b := by
          simp [sub_eq_add_neg]
        have hi : (a • z + b • (⟨-1, z.im⟩ : ℂ)).im = z.im := by
          simp [← add_mul, hab]
        refine ⟨?_, ?_⟩
        · rw [stdSquare, mem_reProdIm, hr, hi]
          exact ⟨⟨by nlinarith, by nlinarith⟩, y0, y1⟩
        · rw [innerGauge_of_le_im (by rw [hi]; exact h45), hr, one_lt_div (by norm_num)]
          exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)
    · -- away from the centre of the inner gauge
      have hpt : ∀ T : ℝ, (innerCentre + T • (z - innerCentre)).re = T * z.re ∧
          (innerCentre + T • (z - innerCentre)).im = 4 / 5 + T * (z.im - 4 / 5) := fun T => by
        have h1 : innerCentre.re = 0 ∧ innerCentre.im = 4 / 5 := by simp [innerCentre]
        simp [Complex.add_re, Complex.add_im, h1.1, h1.2]
      obtain ⟨T, hT1, heB⟩ : ∃ T : ℝ, 1 ≤ T ∧ innerCentre + T • (z - innerCentre) ∈ B := by
        have hd : 0 < 4 / 5 - z.im := by linarith
        obtain ⟨T₁, hT₁def⟩ : ∃ T₁, T₁ = 9 / 25 / (4 / 5 - z.im) := ⟨_, rfl⟩
        have hT₁ : 1 ≤ T₁ := by rw [hT₁def, le_div_iff₀ hd]; linarith
        have hT₁d : T₁ * (4 / 5 - z.im) = 9 / 25 := hT₁def ▸ div_mul_cancel₀ _ hd.ne'
        by_cases hfit : T₁ * |z.re| ≤ 1
        · refine ⟨T₁, hT₁, Or.inl (Or.inr ?_)⟩
          rw [← abs_of_nonneg (show 0 ≤ T₁ by linarith), ← abs_mul] at hfit
          rw [mem_reProdIm, (hpt T₁).1, (hpt T₁).2]
          exact ⟨abs_le.1 hfit, by constructor <;> nlinarith⟩
        · rw [not_le] at hfit
          have hx0 : 0 < |z.re| := by
            by_contra h
            rw [le_antisymm (not_lt.1 h) (abs_nonneg _), mul_zero] at hfit
            linarith
          have hinv : |z.re|⁻¹ * |z.re| = 1 := inv_mul_cancel₀ hx0.ne'
          have hT : |z.re|⁻¹ ≤ T₁ := by
            rw [inv_le_iff_one_le_mul₀ hx0]
            exact hfit.le
          have hT2 : 1 ≤ |z.re|⁻¹ := one_le_inv_iff₀.2 ⟨hx0, abs_le.2 ⟨x0, x1⟩⟩
          have hi : 4 / 5 + |z.re|⁻¹ * (z.im - 4 / 5) ∈ Icc (-1 : ℝ) 1 :=
            ⟨by nlinarith, by nlinarith⟩
          refine ⟨_, hT2, ?_⟩
          rcases le_or_gt 0 z.re with hre | hre
          · refine Or.inr ?_
            rw [mem_reProdIm, (hpt _).1, (hpt _).2]
            refine ⟨?_, hi⟩
            rw [abs_of_nonneg hre] at hinv ⊢
            rw [hinv]
            norm_num
          · refine Or.inl (Or.inl ?_)
            rw [mem_reProdIm, (hpt _).1, (hpt _).2]
            refine ⟨?_, hi⟩
            rw [abs_of_neg hre] at hinv ⊢
            rw [show (-z.re)⁻¹ * z.re = -1 by linarith]
            norm_num
      refine ⟨_, heB, fun p hp => ?_⟩
      have hsqc : p ∈ stdSquare := (hconv _ _ _ _).segment_subset hsq (hBJ heB).1 hp
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      refine ⟨hsqc, ?_⟩
      have he : a • z + b • (innerCentre + T • (z - innerCentre)) =
          innerCentre + (a + b * T) • (z - innerCentre) := by
        rw [show a = 1 - b by linarith]
        module
      rw [he, innerGauge_homothety (by nlinarith)]
      have h1 : 1 ≤ a + b * T := by nlinarith
      have h2 : 1 * innerGauge z ≤ (a + b * T) * innerGauge z :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
  exact ⟨segment ℝ z e ∪ B, union_subset hseg hBJ, Or.inr hI,
    Or.inl (left_mem_segment ℝ z e),
    IsPreconnected.union e (right_mem_segment ℝ z e) heB (convex_segment z e).isPreconnected hBc⟩

end Standardisation

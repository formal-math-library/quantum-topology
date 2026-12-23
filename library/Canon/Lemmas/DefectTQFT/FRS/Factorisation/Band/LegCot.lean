/-
The direction of the leg of a bent band as one of the directions of the picture of the handle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleLeg
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Cap

/-!
# The leg of a band in the picture

The cotangent of the angle of the leg of a bent band is one of the directions which a leg of the
picture of the handle may have, and the leg of the picture is then that of the band.

## Main results

* `DefectTQFT.FRS.CapBand.exists_legCot`: the directions.
-/

open Set
open scoped ContDiff Real
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch)

noncomputable section

namespace DefectTQFT.FRS

/-- **The direction of the leg.** -/
theorem CapBand.exists_legCot {b : Bool} {r : ℝ → ℝ} {δ κ : ℝ} (B : CapBand b r δ κ) :
    ∃ q : ℝ → ℝ, IsLegCot b q ∧ legTime b = legEnd b ∧
      ∀ t ∈ Icc (0 : ℝ) (legEnd b), cotAngle (q t) = B.angle t (π / 2) ∧
        B.legPoint t = ((FRS.legPoint r (q t) t).1, side b * (FRS.legPoint r (q t) t).2) := by
  have hπ := Real.pi_pos
  set g : ℝ → ℝ := fun t => π / 2 - B.angle t (π / 2)
  set s : ℝ → ℝ := fun t => 1 - switch (17 / 20) (9 / 10) t
  set q : ℝ → ℝ := fun t => Real.tan (s t * g t)
  have hs : ∀ t ≤ (17 / 20 : ℝ), s t = 1 := fun t ht => by
    simp [s, switch_of_le (show (17 / 20 : ℝ) < 9 / 10 by norm_num) ht]
  have hend : legEnd b ≤ 4 / 5 := by cases b <;> norm_num [legEnd]
  have hmem : ∀ t : ℝ, s t * g t ∈ Ico 0 (π / 2) := fun t => by
    have h0 : 0 ≤ s t := sub_nonneg.2 (switch_le_one _ _ _)
    have h1 : s t ≤ 1 := sub_le_self _ (switch_nonneg _ _ _)
    rcases le_or_gt t 0 with ht | ht
    · have e : g t = 0 := by simp [g, B.angle_shallow t (by linarith)]
      rw [e, mul_zero]
      exact ⟨le_rfl, by linarith⟩
    rcases le_or_gt t 1 with ht1 | ht1
    · obtain ⟨h2, h3⟩ := B.leg_mem t ⟨ht.le, ht1⟩
      exact ⟨mul_nonneg h0 (by simp only [g]; linarith),
        (mul_le_of_le_one_left (by simp only [g]; linarith) h1).trans_lt
          (by simp only [g]; linarith)⟩
    · have e : s t = 0 := by
        simp [s, switch_of_ge (show (17 / 20 : ℝ) < 9 / 10 by norm_num)
          (show 9 / 10 ≤ t by linarith)]
      rw [e, zero_mul]
      exact ⟨le_rfl, by linarith⟩
  have hq : ∀ t ≤ (17 / 20 : ℝ), q t = Real.tan (g t) := fun t ht => by simp [q, hs t ht]
  have hinv : ∀ t ≤ (17 / 20 : ℝ), q t = (Real.tan (B.angle t (π / 2)))⁻¹ := fun t ht => by
    rw [hq t ht]
    exact Real.tan_pi_div_two_sub _
  refine ⟨q, ⟨?_, fun t ht => ?_, fun t _ => ?_, fun hb => ?_, fun hb => ?_, fun hb t ht => ?_⟩,
    by cases b <;> rfl, fun t ht => ?_⟩
  · have hg : ContDiff ℝ ∞ fun t => s t * g t :=
      (contDiff_const.sub (contDiff_switch _ _)).mul
        (contDiff_const.sub (B.angle_smooth.comp (contDiff_id.prodMk contDiff_const)))
    refine contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp t (g := Real.tan) ?_ hg.contDiffAt
    exact Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(hmem t).1], (hmem t).2⟩).ne'
  · simp [q, g, B.angle_shallow t ht]
  · exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (hmem t).1 (hmem t).2.le
  · subst hb
    refine ⟨?_, fun t ht => ?_⟩
    · rw [hinv _ (by norm_num), (B.leg_upper rfl).1 _ (by norm_num), Real.tan_arctan]
      norm_num
    · have h := (B.leg_upper rfl).2 t ⟨ht.1, by linarith [ht.2]⟩
      have hm := hmem t
      rw [hs t (by linarith [ht.2]), one_mul] at hm
      have h' := Real.strictMonoOn_tan.monotoneOn
        (show g t ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [hm.1], hm.2⟩)
        (show π / 2 - Real.arctan (3 / 4) ∈ Ioo (-(π / 2)) (π / 2) from
          ⟨by linarith [Real.arctan_lt_pi_div_two (3 / 4)],
            by linarith [Real.arctan_pos.2 (show (0 : ℝ) < 3 / 4 by norm_num)]⟩)
        (by simp only [g]; linarith)
      rw [hq t (by linarith [ht.2])]
      refine h'.trans ?_
      rw [Real.tan_pi_div_two_sub, Real.tan_arctan]
      norm_num
  · subst hb
    have hpos : ∀ t ∈ Icc (1 / 2 : ℝ) 1, 0 < Real.tan (B.angle t (π / 2)) := fun t ht =>
      Real.tan_pos_of_pos_of_lt_pi_div_two
        (B.leg_mem t ⟨by linarith [ht.1], ht.2⟩).1 ((B.leg_early rfl).2 t ht)
    refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hinv _ (by norm_num), (B.leg_lower rfl).1 _ (by norm_num)]
      norm_num
    · rw [hinv t (by linarith [ht.2])]
      have h := (B.leg_lower rfl).2 t ht
      rw [le_inv_comm₀ (by norm_num) (hpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      linarith
    · rw [hinv t (by linarith [ht.2]), ← (B.leg_lower rfl).1 t ⟨ht.1, by linarith [ht.2]⟩,
        inv_mul_cancel₀ (hpos t ⟨by linarith [ht.1], by linarith [ht.2]⟩).ne']
  · subst hb
    have h := (B.leg_early rfl).1 t ht
    have hm := hmem t
    rw [hs t (by linarith [ht.2]), one_mul] at hm
    rw [hq t (by linarith [ht.2])]
    have h' := Real.strictMonoOn_tan.monotoneOn
      (show g t ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [hm.1], hm.2⟩)
      (show π / 4 ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith, by linarith⟩)
      (by simp only [g]; linarith)
    rw [Real.tan_pi_div_four] at h'
    linarith
  · have ht' : t ≤ 17 / 20 := by linarith [ht.2]
    have hm := hmem t
    rw [hs t ht', one_mul] at hm
    have e : cotAngle (q t) = B.angle t (π / 2) := by
      rw [cotAngle, hq t ht', Real.arctan_tan (by linarith [hm.1]) hm.2]
      simp [g]
    refine ⟨e, ?_⟩
    rw [FRS.legPoint, e, CapBand.legPoint, capPolar,
      B.radius_band t ⟨ht.1, by linarith⟩]

end DefectTQFT.FRS

end

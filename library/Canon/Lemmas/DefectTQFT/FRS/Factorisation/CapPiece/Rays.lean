/-
The rays at the sites of the loop of a cap, by their angles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Slots

/-!
# The rays at the sites, by angles

A ray at a site of the loop of a cap runs over the angles on one side of the site, up to the width
of the disc and strictly increasingly; it passes its slot at the width of the slot.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_windowRay_eq`: the point of a ray at an angle.
* `DefectTQFT.FRS.CapPiece.exists_hasDerivAt_windowRay`: the velocity of a ray.
* `DefectTQFT.FRS.CapPiece.injOn_loop`: a turn of the loop is without repetition.
-/

open Set Real

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane)

variable (ring : Bool)

/-- Twice the arcsine of a quarter is monotone on the rays. -/
theorem strictMonoOn_two_arcsin : StrictMonoOn (fun ρ : ℝ => 2 * arcsin (ρ / 4)) (Icc 0 4) :=
  fun a ha b hb hab => mul_lt_mul_of_pos_left (strictMonoOn_arcsin
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩
    (by linarith)) two_pos

theorem two_arcsin_slotRadius {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) :
    2 * arcsin (slotRadius ring i j / 4) = slotWidth ring i j := by
  obtain ⟨h0, h1⟩ := slotWidth_mem ring i j
  have hb := discWidth_lt_pi_div_two ring i
  rw [slotRadius, if_neg h, mul_div_cancel_left₀ _ four_ne_zero,
    arcsin_sin (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero]

/-- The angle from the site before the slot. -/
theorem two_arcsin_lt_slotWidth {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 (slotRadius ring i j)) : 2 * arcsin (ρ / 4) ∈ Ico 0 (slotWidth ring i j) := by
  refine ⟨mul_nonneg two_pos.le (arcsin_nonneg.2 (by linarith [hρ.1])), ?_⟩
  rw [← two_arcsin_slotRadius ring h]
  have h4 : slotRadius ring i j ≤ 4 := by linarith
      [(slotRadius_mem ring i j).2, (discRadius_mem ring i).2]
  exact strictMonoOn_two_arcsin ⟨hρ.1, by linarith [hρ.2]⟩
    ⟨(slotRadius_mem ring i j).1.le, h4⟩ hρ.2

/-- The angle from the site in the disc. -/
theorem two_arcsin_mem_discWidth {i : Fin 4} {ρ : ℝ} (hρ : ρ ∈ Icc 0 (discRadius ring i)) :
    2 * arcsin (ρ / 4) ∈ Icc 0 (discWidth ring i) :=
  ⟨mul_nonneg two_pos.le (arcsin_nonneg.2 (by linarith [hρ.1])),
    mul_le_mul_of_nonneg_left (monotone_arcsin (by linarith [hρ.2])) two_pos.le⟩

/-- The angle from the site beyond the slot. -/
theorem slotWidth_lt_two_arcsin {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {ρ : ℝ}
    (hρ : ρ ∈ Ioc (slotRadius ring i j) (discRadius ring i)) :
    2 * arcsin (ρ / 4) ∈ Ioc (slotWidth ring i j) (discWidth ring i) := by
  have h0 := (slotRadius_mem ring i j).1
  refine ⟨?_, (two_arcsin_mem_discWidth ring ⟨(h0.trans hρ.1).le, hρ.2⟩).2⟩
  rw [← two_arcsin_slotRadius ring h]
  have h4 : ρ ≤ 4 := by linarith [hρ.2, (discRadius_mem ring i).2]
  exact strictMonoOn_two_arcsin ⟨h0.le, by linarith [hρ.1]⟩ ⟨by linarith [hρ.1], h4⟩ hρ.1

theorem abs_le_four {i : Fin 4} {ρ : ℝ} (hρ : ρ ∈ Icc 0 (discRadius ring i)) : |ρ| ≤ 4 := by
  rw [abs_of_nonneg hρ.1]
  linarith [hρ.2, (discRadius_mem ring i).2]

/-- **The point of a ray at an angle.** -/
theorem exists_windowRay_eq {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {d : ℝ}
    (hd : d ∈ Icc 0 (discWidth ring i)) :
    ∃ ρ ∈ Icc 0 (discRadius ring i), windowRay ring i j ρ = loop (vertexAngle i + raySign j * d) ∧
      (0 < d → 0 < ρ) ∧ (d < slotWidth ring i j → ρ < slotRadius ring i j) ∧
      (d ≤ slotWidth ring i j → ρ ≤ slotRadius ring i j) ∧
          (slotWidth ring i j ≤ d → slotRadius ring i j ≤ ρ) := by
  obtain ⟨hw0, hw1⟩ := slotWidth_mem ring i j
  have hb := discWidth_lt_pi_div_two ring i
  have hpi := pi_pos
  have hmono : StrictMonoOn (fun u : ℝ => 4 * sin (u / 2)) (Icc 0 π) := fun a ha b hb hab =>
    mul_lt_mul_of_pos_left (strictMonoOn_sin ⟨by linarith [ha.1], by linarith [ha.2]⟩
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)) four_pos
  have hdI : d ∈ Icc 0 π := ⟨hd.1, by linarith [hd.2]⟩
  have hwI : slotWidth ring i j ∈ Icc 0 π := ⟨hw0.le, by linarith⟩
  have hr : 4 * sin (d / 2) ≤ discRadius ring i := by
    have := hmono.monotoneOn hdI (show discWidth ring i ∈ Icc 0 π from ⟨by linarith [hd.1, hd.2],
      by linarith⟩) hd.2
    simp only [sin_half_discWidth ring] at this
    linarith
  have hρ0 : 0 ≤ 4 * sin (d / 2) :=
    mul_nonneg four_pos.le (sin_nonneg_of_nonneg_of_le_pi (by linarith [hd.1]) (by linarith [hd.2]))
  have hs : slotRadius ring i j = 4 * sin (slotWidth ring i j / 2) := by rw [slotRadius, if_neg h]
  refine ⟨4 * sin (d / 2), ⟨hρ0, hr⟩, ?_, fun hd0 => ?_, fun hlt => ?_, fun hle => ?_,
    fun hle => ?_⟩
  · rw [windowRay_eq_loop ring h (abs_le_four ring ⟨hρ0, hr⟩), rayTime,
      mul_div_cancel_left₀ _ four_ne_zero, arcsin_sin (by linarith [hd.1]) (by linarith [hd.2]),
      mul_div_cancel₀ _ two_ne_zero]
  · simpa using hmono ⟨le_rfl, hpi.le⟩ hdI hd0
  · exact hs ▸ hmono hdI hwI hlt
  · exact hs ▸ hmono.monotoneOn hdI hwI hle
  · exact hs ▸ hmono.monotoneOn hwI hdI hle

/-- **The velocity of a ray** is along the loop. -/
theorem exists_hasDerivAt_windowRay {i : Fin 4} {j : ℕ} (h : ¬ IsExit ring i j) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-4 : ℝ) 4) :
    ∃ c > (0 : ℝ),
      HasDerivAt (windowRay ring i j) ((c * raySign j) • loopVel (rayTime i j ρ)) ρ := by
  have h1 : -1 < ρ / 4 := by linarith [hρ.1]
  have h2 : ρ / 4 < 1 := by linarith [hρ.2]
  have hc : 0 < 2 * (1 / √(1 - (ρ / 4) ^ 2) * (1 / 4)) := by
    have := sqrt_pos.2 (show 0 < 1 - (ρ / 4) ^ 2 by nlinarith)
    positivity
  refine ⟨_, hc, ?_⟩
  have hA : HasDerivAt (fun u : ℝ => arcsin (u / 4))
      (1 / √(1 - (ρ / 4) ^ 2) * (1 / 4)) ρ :=
    HasDerivAt.comp (h₂ := arcsin) ρ (hasDerivAt_arcsin h1.ne' h2.ne)
      ((hasDerivAt_id' ρ).div_const 4)
  have hd : HasDerivAt (rayTime i j)
      (raySign j * (2 * (1 / √(1 - (ρ / 4) ^ 2) * (1 / 4)))) ρ :=
    ((hA.const_mul 2).const_mul (raySign j)).const_add (vertexAngle i)
  refine (((hasDerivAt_loop (rayTime i j ρ)).scomp ρ hd).congr_of_eventuallyEq ?_).congr_deriv
    (by rw [mul_comm])
  filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with u hu
  exact windowRay_eq_loop ring h (abs_le.2 ⟨hu.1.le, hu.2.le⟩)

/-- The loop sees an angle through its sine and the side of the axis only. -/
theorem loop_eq_loop_arcsin (t : ℝ) :
    (0 ≤ cos t → loop t = loop (arcsin (sin t))) ∧
      (cos t ≤ 0 → loop t = loop (-π - arcsin (sin t))) := by
  have hs := sin_arcsin (neg_one_le_sin t) (sin_le_one t)
  have hc := cos_arcsin (sin t)
  rw [show 1 - sin t ^ 2 = cos t ^ 2 by rw [cos_sq' t], sqrt_sq_eq_abs] at hc
  constructor <;> intro h <;> ext k <;> fin_cases k <;>
    simp [loop, cos_sub, sin_sub, hs, hc, abs_of_nonneg, abs_of_nonpos, h]

/-- On a turn the loop takes no point twice. -/
theorem injOn_loop (a : ℝ) : InjOn loop (Ico a (a + 2 * π)) := by
  intro s hs t ht e
  obtain ⟨k, hk⟩ := loop_eq_loop_iff.1 e
  have hpi := pi_pos
  have h1 : (k : ℝ) < 1 := by nlinarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < k := by nlinarith [hs.2, ht.1]
  obtain rfl : k = 0 := by
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
    omega
  simpa using hk.symm

/-- The sine on the lower left quarter of the loop. -/
theorem sin_neg_pi_sub (t : ℝ) : sin (-π - t) = sin t := by
  simp [sin_sub]

end DefectTQFT.FRS.CapPiece

end

/-
Points in the bores of the sheet of the pair, in numbers.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetHomology
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetPoints

/-!
# The bores of the pair in numbers

The bore of the arch stands at `y = 3550`, where the sheet rises from `x = -50` to `550` through
`250`, that of the band at `y = 3250`, where it rises from `333` to `470` through `401.5`.  A point
beside the middle value of `x` is off the sheet as long as `y` is not beyond the centre on the side
towards which the sheet moves, and a point of a bore beyond the ends of the rise is off the sheet.

## Main results

* `FarFloer.HaydenSundberg.mem_pairBore`;
* `FarFloer.HaydenSundberg.across_neg_of_pairBore`,
  `FarFloer.HaydenSundberg.across_pos_of_pairBore`;
* `FarFloer.HaydenSundberg.across_ne_zero_of_mem_pairBore`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Points near an axis are in the bore. -/
theorem mem_pairBore {p : E3} {k : Fin 2} (hy : |p 1 - ![3550, 3250] k| ≤ 1/10)
    (hz : |p 2| ≤ 1/10) : p ∈ pairSheet.bore (![2, 3] k) := by
  show 1/2 < hump 3 4 _
  rw [hump_eq_one (by norm_num)]
  · norm_num
  · fin_cases k <;>
      simp [SheetData.holeQ, pairSheet, sheetPlane_apply, abs_le] at hy hz ⊢ <;> nlinarith

/-- Close to the centre of its window a rise is close to a half. -/
theorem rise_centre {a b t : ℝ} (hab : a < b) :
    (2000 * (t - a) ≤ 1001 * (b - a) → rise a b t ≤ 1003/2000) ∧
      (999 * (b - a) ≤ 2000 * (t - a) → 997/2000 ≤ rise a b t) := by
  have key : ∀ {s : ℝ}, 0 < s → s < 1 → ∀ {k : ℝ}, 0 ≤ k → k ≤ 1 + (1/s - 1/(1 - s)) →
      Real.smoothTransition s ≤ 1 / (1 + k) := by
    intro s hs hs1 k hk hle
    have he : k * Real.exp (-(1/s)) ≤ Real.exp (-(1/(1 - s))) := by
      calc k * Real.exp (-(1/s)) ≤ Real.exp (1/s - 1/(1 - s)) * Real.exp (-(1/s)) :=
            mul_le_mul_of_nonneg_right
              (hle.trans (by linarith [Real.add_one_le_exp (1/s - 1/(1 - s))])) (Real.exp_pos _).le
        _ = Real.exp (-(1/(1 - s))) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.smoothTransition, expNegInvGlue, expNegInvGlue, if_neg (not_le.2 hs),
      if_neg (by linarith), inv_eq_one_div, inv_eq_one_div,
      div_le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _)) (by linarith)]
    linarith
  have hs := (key (s := 1001/2000) (by norm_num) (by norm_num) (k := 99599/100000) (by norm_num)
    (by norm_num)).trans (show (1 : ℝ) / (1 + 99599/100000) ≤ 1003/2000 by norm_num)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (rise_mono hab (show t ≤ a + 1001/2000 * (b - a) by linarith)).trans
      ((rise_share hab _).le.trans hs)
  · refine le_trans ?_ (rise_mono hab (show a + (1 - 1001/2000) * (b - a) ≤ t by linarith))
    have h₁ := Real.smoothTransition.pos_denom (1001/2000 : ℝ)
    rw [rise_share hab, Real.smoothTransition, sub_sub_cancel, add_comm, le_div_iff₀ h₁]
    rw [Real.smoothTransition, div_le_iff₀ h₁] at hs
    linarith

/-- **Beside the middle of the sweep on its low side and not before the centre the point is below
the sheet.** -/
theorem across_neg_of_pairBore {p : E3} {k : Fin 2} (hx : p 0 ≤ ![249, 401] k)
    (hy : ![3550, 3250] k - 1/200 ≤ p 1) (hy' : p 1 ≤ ![3550, 3250] k + 100) :
    pairSheet.across p < 0 := by
  simp only [SheetData.across, pairSheet, div_one]
  fin_cases k <;> simp at hx hy hy'
  · rw [pairX_arch (by linarith)]
    linarith [(rise_centre (a := 3545) (b := 3555) (t := p 1) (by norm_num)).2 (by linarith)]
  · rw [pairX_band (by linarith) (by linarith)]
    linarith [(rise_centre (a := 3245) (b := 3255) (t := p 1) (by norm_num)).2 (by linarith)]

/-- **Beside the middle of the sweep on its high side and not beyond the centre the point is above
the sheet.** -/
theorem across_pos_of_pairBore {p : E3} {k : Fin 2} (hx : ![251, 402] k ≤ p 0)
    (hy : p 1 ≤ ![3550, 3250] k + 1/200) (hy' : ![3550, 3250] k - 100 ≤ p 1) :
    0 < pairSheet.across p := by
  simp only [SheetData.across, pairSheet, div_one]
  fin_cases k <;> simp at hx hy hy'
  · rw [pairX_arch (by linarith)]
    linarith [(rise_centre (a := 3545) (b := 3555) (t := p 1) (by norm_num)).1 (by linarith)]
  · rw [pairX_band (by linarith) (by linarith)]
    linarith [(rise_centre (a := 3245) (b := 3255) (t := p 1) (by norm_num)).1 (by linarith)]

/-- **A point of a bore with `x` beyond the sweep of the sheet is off the sheet**, and the points
of the two bores are near their centres. -/
theorem across_ne_zero_of_mem_pairBore {p : E3} {k : Fin 2}
    (hp : p ∈ pairSheet.bore (![2, 3] k)) :
    |p 1 - ![3550, 3250] k| < 4 ∧ |p 2| < 1 ∧
      (p 0 < ![-50, 333] k ∨ ![550, 470] k < p 0 → pairSheet.across p ≠ 0) := by
  have hq := pairSheet.holeQ_lt_of_mem_bore hp
  have hb : |p 1 - ![3550, 3250] k| < 4 ∧ |p 2| < 1 := by
    have := near_of_holeQ_lt hq
    fin_cases k <;> simp [pairSheet, sheetPlane_apply] at this ⊢ <;> norm_num at this ⊢ <;>
      exact this
  refine ⟨hb.1, hb.2, fun hx h0 => ?_⟩
  simp only [SheetData.across, pairSheet, div_one] at h0
  fin_cases k <;> simp at hb hx
  · rw [pairX_arch (by linarith [(abs_lt.1 hb.1).1])] at h0
    have := rise_mem 3545 3555 (p 1)
    rcases hx with h | h <;> linarith
  · rw [pairX_band (by linarith [(abs_lt.1 hb.1).1]) (by linarith [(abs_lt.1 hb.1).2])] at h0
    have := rise_mem 3245 3255 (p 1)
    rcases hx with h | h <;> linarith

end FarFloer.HaydenSundberg

end

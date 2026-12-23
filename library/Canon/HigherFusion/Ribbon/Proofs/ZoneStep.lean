import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition

/-!
# Steps of a height in zones

The step of `c` gaps rises by one in each zone of half width `w` round a middle `j + 1 / 2` and
rests at the integers between the zones.  It keeps the middles, so the straight homotopy from a
height to its step keeps them as well, and a point of that homotopy that is close to a middle comes
from a point of the zone at which the homotopy still rises.

## Main definitions

* `HigherFusion.zoneStep`: the step.

## Main results

* `HigherFusion.deriv_zoneStep_pos`, `deriv_zoneStep_eq_zero`: where the step rises and rests.
* `HigherFusion.zoneStep_eq_natCast`: its values.
* `HigherFusion.abs_sub_le_of_homotopy_zoneStep`, `deriv_homotopy_zoneStep_pos`: points near a
  middle in the straight homotopy.
-/

open Real Set Filter Canon
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

/-- The step of `c` gaps with zones of half width `w` round the middles. -/
def zoneStep (c : ℕ) (w y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range c, smoothTransition ((y - (j + 1 / 2)) / (2 * w) + 1 / 2)

variable {c : ℕ} {w : ℝ}

/-- The step is smooth in the width and the height. -/
theorem contDiffAt_zoneStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun e => zoneStep c (f e) (g e)) x := by
  refine ContDiffAt.sum fun j _ => smoothTransition.contDiffAt.comp x ?_
  exact ((hg.sub contDiffAt_const).div (contDiffAt_const.mul hf)
    (mul_ne_zero two_ne_zero h)).add contDiffAt_const

/-- The step has as derivative the sum of the slopes in the zones. -/
theorem hasDerivAt_zoneStep (c : ℕ) (w y : ℝ) :
    HasDerivAt (zoneStep c w)
      (∑ j ∈ Finset.range c,
        deriv smoothTransition ((y - (j + 1 / 2)) / (2 * w) + 1 / 2) / (2 * w)) y := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h : HasDerivAt (fun z : ℝ => (z - (j + 1 / 2)) / (2 * w) + 1 / 2) (1 / (2 * w)) y :=
    (((hasDerivAt_id y).sub_const _).div_const _).add_const _
  exact ((hasDerivAt_smoothTransition _).comp y h).congr_deriv (mul_one_div _ _)

/-- The step rises. -/
theorem monotone_zoneStep (hw : 0 < w) : Monotone (zoneStep c w) := fun y z h =>
  Finset.sum_le_sum fun j _ => smoothTransition.monotone <| by gcongr

/-- The step has nonnegative slope. -/
theorem deriv_zoneStep_nonneg (hw : 0 < w) (y : ℝ) : 0 ≤ deriv (zoneStep c w) y :=
  (monotone_zoneStep hw).deriv_nonneg

/-- The step has positive slope inside the zones. -/
theorem deriv_zoneStep_pos (hw : 0 < w) {j : ℕ} (hj : j < c) {y : ℝ}
    (hy : |y - (j + 1 / 2)| < w) : 0 < deriv (zoneStep c w) y := by
  rw [(hasDerivAt_zoneStep c w y).deriv]
  refine Finset.sum_pos' (fun i _ => div_nonneg ?_ (by linarith))
    ⟨j, Finset.mem_range.2 hj, div_pos ?_ (by linarith)⟩
  · exact smoothTransition.monotone.deriv_nonneg
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hy
    have h : -(1 / 2) < (y - (j + 1 / 2)) / (2 * w) ∧ (y - (j + 1 / 2)) / (2 * w) < 1 / 2 :=
      ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by rw [div_lt_iff₀ (by linarith)]; linarith⟩
    exact deriv_smoothTransition_pos (by linarith [h.1]) (by linarith [h.2])

/-- The argument of a term is at most zero below the zone. -/
private theorem zoneArg_nonpos (hw : 0 < w) {y m : ℝ} (h : y ≤ m - w) :
    (y - m) / (2 * w) + 1 / 2 ≤ 0 := by
  rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ (by linarith)]
  linarith

/-- The argument of a term is at least one above the zone. -/
private theorem one_le_zoneArg (hw : 0 < w) {y m : ℝ} (h : m + w ≤ y) :
    1 ≤ (y - m) / (2 * w) + 1 / 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith)]
  linarith

/-- The step has slope zero outside the open zones. -/
theorem deriv_zoneStep_eq_zero (hw : 0 < w) {y : ℝ}
    (hy : ∀ j < c, w ≤ |y - ((j : ℝ) + 1 / 2)|) : deriv (zoneStep c w) y = 0 := by
  rw [(hasDerivAt_zoneStep c w y).deriv]
  refine Finset.sum_eq_zero fun j hj => div_eq_zero_iff.2 <|
    Or.inl (deriv_smoothTransition_eq_zero ?_)
  rcases le_abs.1 (hy j (Finset.mem_range.1 hj)) with h | h
  · exact Or.inr (one_le_zoneArg hw (by linarith))
  · exact Or.inl (zoneArg_nonpos hw (by linarith))

/-- The step is `j` above the zones below `j` and below the others. -/
theorem zoneStep_eq_natCast (hw : 0 < w) {j : ℕ} (hj : j ≤ c) {y : ℝ}
    (h₁ : ∀ i < j, (i : ℝ) + 1 / 2 + w ≤ y)
    (h₂ : ∀ i, j ≤ i → i < c → y ≤ (i : ℝ) + 1 / 2 - w) : zoneStep c w y = j := by
  rw [zoneStep, ← Finset.sum_range_add_sum_Ico _ hj, Finset.sum_eq_card_nsmul (b := (1 : ℝ)),
    Finset.sum_eq_zero, add_zero, Finset.card_range, nsmul_one]
  · exact fun i hi => smoothTransition.zero_of_nonpos <|
      zoneArg_nonpos hw (h₂ i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)
  · exact fun i hi => smoothTransition.one_of_one_le <|
      one_le_zoneArg hw (h₁ i (Finset.mem_range.1 hi))

/-- In the zone round a middle the step is that of the zone. -/
theorem zoneStep_eq_add (hw : 0 < w) {j : ℕ} (hj : j < c) {y : ℝ}
    (hy : |y - ((j : ℝ) + 1 / 2)| ≤ 1 - w) :
    zoneStep c w y = j + smoothTransition ((y - (j + 1 / 2)) / (2 * w) + 1 / 2) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  rw [zoneStep, ← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_eq_card_nsmul (b := (1 : ℝ)),
    Finset.sum_eq_sum_Ico_succ_bot hj, Finset.sum_eq_zero, add_zero, Finset.card_range, nsmul_one]
  · intro i hi
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    exact smoothTransition.zero_of_nonpos (zoneArg_nonpos hw (by linarith))
  · intro i hi
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
    exact smoothTransition.one_of_one_le (one_le_zoneArg hw (by linarith))

/-- The transition has risen above `9 / 16` at three quarters. -/
private theorem lt_smoothTransition_three_quarters : 9 / 16 < smoothTransition (3 / 4) := by
  have hq : expNegInvGlue (1 - 3 / 4) = exp (-4) := by norm_num [expNegInvGlue]
  have hp : expNegInvGlue (3 / 4) = exp (-4) * exp (8 / 3) := by
    rw [← exp_add]; norm_num [expNegInvGlue]
  have he : (8 / 3 : ℝ) + 1 ≤ exp (8 / 3) := add_one_le_exp _
  have h4 := exp_pos (-4 : ℝ)
  rw [smoothTransition, hq, hp, lt_div_iff₀ (by positivity)]
  nlinarith

variable {u y : ℝ} {j : ℕ}

/-- In the homotopy to the step a point is close to a middle only if it comes from the narrowed
zone. -/
theorem abs_sub_le_of_homotopy_zoneStep (hw : 0 < w) (hw₁ : w ≤ 1 / 2) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hj : j < c) (h : |(1 - u) * y + u * zoneStep c w y - ((j : ℝ) + 1 / 2)| ≤
      (1 - u) * (1 - u / 2) * w + u / 16) :
    |y - ((j : ℝ) + 1 / 2)| ≤ (1 - u / 2) * w := by
  rcases hu₀.eq_or_lt with rfl | hu
  · simpa using h
  obtain ⟨hlo, hhi⟩ := abs_le.1 h
  have h34 := lt_smoothTransition_three_quarters
  have hδ : w / 2 ≤ (1 - u / 2) * w := by nlinarith
  have hup : (j : ℝ) + 1 / 2 + 1 / 16 < zoneStep c w (j + 1 / 2 + w / 2) := by
    rw [zoneStep_eq_add hw hj (by rw [abs_le]; constructor <;> linarith), add_sub_cancel_left,
      show w / 2 / (2 * w) + 1 / 2 = 3 / 4 by field_simp; ring]
    linarith
  have hdown : zoneStep c w (j + 1 / 2 - w / 2) < j + 1 / 2 - 1 / 16 := by
    rw [zoneStep_eq_add hw hj (by rw [abs_le]; constructor <;> linarith), sub_sub_cancel_left,
      show -(w / 2) / (2 * w) + 1 / 2 = 1 - 3 / 4 by field_simp; ring,
      smoothTransition_one_sub]
    linarith
  refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc
  · have := monotone_zoneStep (c := c) hw (show y ≤ (j : ℝ) + 1 / 2 - w / 2 by linarith)
    nlinarith [mul_lt_mul_of_pos_left (this.trans_lt hdown) hu]
  · have := monotone_zoneStep (c := c) hw (show (j : ℝ) + 1 / 2 + w / 2 ≤ y by linarith)
    nlinarith [mul_lt_mul_of_pos_left (hup.trans_le this) hu]

/-- The derivative of the homotopy to the step. -/
theorem hasDerivAt_homotopy_zoneStep (c : ℕ) (w u y : ℝ) :
    HasDerivAt (fun z => (1 - u) * z + u * zoneStep c w z)
      (1 - u + u * deriv (zoneStep c w) y) y := by
  simpa using ((hasDerivAt_id y).const_mul (1 - u)).fun_add
    ((hasDerivAt_zoneStep c w y).differentiableAt.hasDerivAt.const_mul u)

/-- The homotopy to the step rises where it is close to a middle. -/
theorem deriv_homotopy_zoneStep_pos (hw : 0 < w) (hw₁ : w ≤ 1 / 2) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hj : j < c) (h : |(1 - u) * y + u * zoneStep c w y - ((j : ℝ) + 1 / 2)| ≤
      (1 - u) * (1 - u / 2) * w + u / 16) :
    0 < deriv (fun z => (1 - u) * z + u * zoneStep c w z) y := by
  rw [(hasDerivAt_homotopy_zoneStep c w u y).deriv]
  rcases hu₁.eq_or_lt with rfl | hu
  · simpa using deriv_zoneStep_pos hw hj
      ((abs_sub_le_of_homotopy_zoneStep hw hw₁ hu₀ le_rfl hj h).trans_lt (by linarith))
  · linarith [mul_nonneg hu₀ (deriv_zoneStep_nonneg (c := c) hw y)]

end HigherFusion

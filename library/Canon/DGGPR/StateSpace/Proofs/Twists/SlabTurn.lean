/-
A full turn about a line along the ordinates, and its angle in the column of a coupon.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapFigures
import Canon.DGGPR.StateSpace.Proofs.Twists.ColumnPlaces
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedColumn

/-!
# A turn about a line along the ordinates

The full turn about the line through an abscissa along the ordinates, between the ordinates
`-17/10` and `-13/10`, and the angle by which it turns the layers of a column of a coupon.

## Main definitions

* `FieldTheoryResults.DGGPR.slabTurn`: the turn.
* `FieldTheoryResults.DGGPR.layerAngle`: the angle in a layer of a column.

## Main results

* `FieldTheoryResults.DGGPR.layerAngle_resting`: the angle rests at the ends of the layer.
-/

open scoped ContDiff Topology
open RibbonGraphB Set Filter
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (turnRatio turnAngle)

noncomputable section

namespace FieldTheoryResults.DGGPR

/-- The full turn about the line through the abscissa `m` along the ordinates. -/
def slabTurn (m : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if |q.1 - m| < 1 / 10 then
    let A := turnAngle (-(17 / 10)) (-(13 / 10)) q.2.1
    (m + (q.1 - m) * Real.cos A + turnRatio * q.2.2 * Real.sin A, q.2.1,
      q.2.2 * Real.cos A - (q.1 - m) * Real.sin A / turnRatio)
  else q

theorem slabTurn_eventuallyEq {m : ℝ} {q : ℝ × ℝ × ℝ}
    (h : 1 / 10 < |q.1 - m| ∨ q.2.1 < -(17 / 10) ∨ -(13 / 10) < q.2.1) :
    slabTurn m =ᶠ[𝓝 q] id := by
  have hy : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  rcases h with h | h | h
  · filter_upwards [(isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - m|)).mem_nhds h] with p hp
    exact if_neg (not_lt.2 (show 1 / 10 < |p.1 - m| from hp).le)
  · filter_upwards [(isOpen_lt hy continuous_const).mem_nhds h] with p hp
    rw [slabTurn, turnAngle, smoothStep_of_le (by norm_num) (le_of_lt hp)]
    simp
  · filter_upwards [(isOpen_lt continuous_const hy).mem_nhds h] with p hp
    rw [slabTurn, turnAngle, smoothStep_of_ge (by norm_num) (le_of_lt hp), mul_one]
    simp [Real.cos_two_pi, Real.sin_two_pi]

theorem contDiffAt_slabTurn {m : ℝ} {q : ℝ × ℝ × ℝ} (h : |q.1 - m| < 1 / 10) :
    ContDiffAt ℝ ∞ (slabTurn m) q := by
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnAngle (-(17 / 10)) (-(13 / 10)) q.2.1 :=
    (contDiff_const.mul (contDiff_smoothStep _ _)).comp (by fun_prop)
  have hc := Real.contDiff_cos.comp hA
  have hs := Real.contDiff_sin.comp hA
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 - m := by fun_prop
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  refine ((((contDiff_const (c := m)).add (hd.mul hc)).add
    (((contDiff_const (c := turnRatio)).mul hz).mul hs)).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((hz.mul hc).sub ((hd.mul hs).div_const turnRatio)))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => |q.1 - m|)
    continuous_const).mem_nhds h] with p hp
  exact if_pos hp

theorem differentiableAt_slabTurn {m : ℝ} {q : ℝ × ℝ × ℝ}
    (h : |q.1 - m| < 1 / 10 ∨ 1 / 10 < |q.1 - m| ∨ q.2.1 < -(17 / 10) ∨ -(13 / 10) < q.2.1) :
    DifferentiableAt ℝ (slabTurn m) q :=
  h.elim (fun h => (contDiffAt_slabTurn h).differentiableAt (by simp))
    fun h => differentiableAt_id.congr_of_eventuallyEq (slabTurn_eventuallyEq h)

/-- The angle of a turning layer in a column with the levels `h`. -/
def layerAngle (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  turnAngle (-(17 / 10)) (-(13 / 10)) (h ((1 + t) / 2))

variable {g : ℕ} {A h : ℝ → ℝ}

/-- The angle of a turning layer rests at its ends. -/
theorem layerAngle_resting (hc : IsColumn g A h) :
    IsRestingAngle (layerAngle h) ∧ layerAngle h 0 = 0 ∧ layerAngle h 1 = 2 * Real.pi := by
  obtain ⟨-, -, -, y2, y3, -⟩ := hc.level_values
  have hcont : Continuous fun t : ℝ => h ((1 + t) / 2) :=
    hc.contDiff_level.continuous.comp (by fun_prop)
  have hlo : h ((1 + 0) / 2) < -(17 / 10) := by rw [add_zero, y2]; norm_num
  have hhi : -(13 / 10) < h ((1 + 1) / 2) := by
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, y3]
    norm_num
  have hmono : Monotone fun t : ℝ => h ((1 + t) / 2) := fun s t hst =>
    (strictMono_of_deriv_pos hc.deriv_level_pos).monotone (by linarith)
  obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (eventually_lt_nhds hlo))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (eventually_gt_nhds hhi))
  set δ := min δ₀ δ₁ / 2 with hδd
  have hδ : 0 < δ := half_pos (lt_min hδ₀ hδ₁)
  have l0 : ∀ t ≤ δ, layerAngle h t = 0 := fun t ht => by
    have : h ((1 + δ) / 2) < -(17 / 10) := h₀ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_left δ₀ δ₁, lt_min hδ₀ hδ₁, hδd])
    rw [layerAngle, turnAngle, smoothStep_of_le (by norm_num) ((hmono ht).trans this.le)]
    ring
  have l1 : ∀ t, 1 - δ ≤ t → layerAngle h t = 2 * Real.pi := fun t ht => by
    have : -(13 / 10) < h ((1 + (1 - δ)) / 2) := h₁ (by
      rw [Real.dist_eq, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ]
      linarith [min_le_right δ₀ δ₁, lt_min hδ₀ hδ₁, hδd])
    rw [layerAngle, turnAngle, smoothStep_of_ge (by norm_num) (this.le.trans (hmono ht))]
    ring
  refine ⟨⟨(contDiff_const.mul (contDiff_smoothStep _ _)).comp
    (hc.contDiff_level.comp (by fun_prop)), δ, hδ, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩,
    l0 0 hδ.le, l1 1 (by linarith)⟩
  · simp [l0 t ht, l0 0 hδ.le]
  · simp [l1 t ht, l1 1 (by linarith)]

end FieldTheoryResults.DGGPR

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Shapes
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straighten

/-!
# Straightenings and lens heights exist for every slope

For a direction `(a, b, 1)` with `|a|` and `|b|` below `1 / 2` the scaled shift of the model
stands the rays along it, and the saturated lens height of any width increases along its lines.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.exists_isStraightening`: straightenings near the identity.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.exists_isLens`: lens heights of every width.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open MoveBall (solid lowerDepth upperDepth along cuff)

/-- **Straightenings near the identity exist for every slope**, equal to it away from the faces
with strictly monotone height on the legs and, on their straight ends, a derivative that passes
from the direction of the leg to that of the slope, missing by at most `η`. -/
theorem exists_isStraightening {e : ℝ × ℝ} (he : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2) {η : ℝ}
    (hη : 0 < η) : ∃ δ S, IsStraightening e δ S ∧ (∀ w ∈ solid, ‖S w - w‖ ≤ η) ∧
      (∀ w, (∀ i, η ≤ DualModel.bary w i) → S w = w) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun x => (S (DualModel.leg j x)).2.2) t ≠ 0) ∧
      ∀ j, ∀ σ ∈ Icc (4 / 5 : ℝ) 1, ∃ a ∈ Icc (-η) 1,
        (∀ v, MoveBall.baryRate j v = 0 → fderiv ℝ S (σ • DualModel.leg j 1) v = v) ∧
        fderiv ℝ S (σ • DualModel.leg j 1) (DualModel.leg j 1) =
          (1 - a) • DualModel.leg j 1 - (a * MoveBall.rise e j) • (e.1, e.2, 1) := by
  obtain ⟨S, δ, hδ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := exists_straighten he hη
  exact ⟨δ, S, ⟨hδ, h₁, h₂, fun w _ => h₃ w, h₄, h₅, h₁₀⟩, h₆, h₇, h₈, h₉⟩

/-- **Lens heights of every width exist for every slope.** -/
theorem exists_isLens {e : ℝ × ℝ} (he : |e.1| < 1 / 2 ∧ |e.2| < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ H, IsLens e ε H := by
  have h₂ : 0 < ε / 2 := half_pos hε
  have hlt : ∀ {d : ℝ}, ε ≤ d → ε / 2 < d := fun h => (half_lt_self hε).trans_le h
  refine ⟨MoveBall.lensHeight (ε / 2), fun w hw => MoveBall.lensHeight_mem h₂ hw,
    fun w _ h => MoveBall.lensHeight_lower h₂ h,
    fun w hw hA h => MoveBall.lensHeight_upper h₂ hw hA h,
    fun w hw h => MoveBall.continuousAt_lensHeight h₂ hw h,
    fun w hw t ht hw' => MoveBall.lensHeight_lt h₂ he ht hw hw', fun w hw hA hB => ?_,
    fun w hw h hA hB => MoveBall.contDiffAt_lensHeight h₂ hw h
      (hA.imp_right ((half_lt_self hε).trans)) (hB.imp_right ((half_lt_self hε).trans)),
    fun w hA hB => MoveBall.lensHeight_middle h₂ (hlt hA).le (hlt hB).le,
    fun w hw h => ?_, fun w hw h => ?_⟩
  · obtain ⟨z₀, z₁⟩ := abs_le.1 (MoveBall.abs_vertical_le hw)
    refine ⟨_, div_pos (mul_pos (MoveBall.saturate_pos h₂ hA)
      (mul_pos (MoveBall.saturate_pos h₂ hB) (by linarith : 0 < 1 - w.2.2 / 4)))
        (show 0 < 16 * (ε / 2) ^ 2 by positivity), ?_⟩
    have hc : Tendsto (fun t : ℝ => along e w t) (𝓝 0) (𝓝 w) :=
      (show Continuous fun t : ℝ => along e w t by unfold MoveBall.along; fun_prop).tendsto' 0 w
        (by simp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hc.eventually (((isOpen_lt continuous_const MoveBall.continuous_lowerDepth).inter
        (isOpen_lt continuous_const MoveBall.continuous_upperDepth)).mem_nhds ⟨hA, hB⟩))]
      with t (ht : 0 < t) ht'
    exact MoveBall.lensHeight_add_le h₂ ⟨he.1.le, he.2.le⟩ ht.le hw
      (MoveBall.mem_solid_iff.2 ⟨ht'.1.le, ht'.2.le⟩) ⟨hA, hB⟩
  · have := (MoveBall.lensHeight_bounds h₂ hw).1 (hlt h)
    simp only [cuff] at this
    linarith
  · have := (MoveBall.lensHeight_bounds h₂ hw).2 (hlt h)
    simp only [cuff] at this
    linarith

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end

import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Position
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Winding

/-!
# Closures of tangles run around the annulus

Over the lower half plane a closure of an oriented `n`-tangle consists of `n` arcs of circles at the
height `0`, which run counterclockwise.

## Main results

* `ComparisonTheorems.AnnulusClosure.IsClosure.runsRound`: the statement above.
-/

open Set Real Homfly

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Braid.ClosedBraid (cyl_apply_zero cyl_apply_one cyl_apply_two)

variable {n : ℕ}

/-- **Closures of tangles run around the annulus.** -/
theorem IsClosure.runsRound {T : NTangle n} {L : ClosedLink Annulus.region} (h : IsClosure T L) :
    RunsRound L := by
  obtain ⟨T', -, -, hL⟩ := h
  have hn : (0 : ℝ) < n + 1 := by positivity
  intro q hq hlow
  rw [hL] at hq
  obtain ⟨q, hq | ⟨hq, -⟩, rfl⟩ := hq
  · obtain ⟨⟨-, h0⟩, h1, h2⟩ := mem_box_of_mem_points T' hq
    refine absurd hlow (not_lt.2 ?_)
    show 0 ≤ wrap n q.1 1
    rw [wrap, cyl_apply_one]
    have := (div_lt_one hn).2 h0
    exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos]))
  · obtain ⟨j, s, -, a, e, b, ha, -, rfl⟩ := mem_iUnion.1 hq
    have hr : 0 < 2 - ((j : ℝ) + 1) / (n + 1) := by
      have : ((j : ℝ) + 1) / (n + 1) < 1 := (div_lt_one hn).2 (by simp)
      linarith
    simp only [pushPoints, deriv_downwards, fderiv_wrap, wrap, cyl_apply_zero, cyl_apply_one,
      cyl_apply_two]
    refine ⟨by simp, by simp, ?_⟩
    have := mul_pos (mul_pos Real.pi_pos ha) (pow_pos hr 2)
    simp
    linear_combination this - π * a * (2 - ((j : ℝ) + 1) / (n + 1)) ^ 2 *
      Real.sin_sq_add_cos_sq (π * (1 + s))

end ComparisonTheorems.AnnulusClosure

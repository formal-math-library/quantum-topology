/-
The profile of a finger and the circles that a finger move produces.
-/
import Canon.Export.Surgery.FingerMove

/-!
# Lemmas on finger moves

## Main results

* `Export.fingerHeight_eq_zero`, `Export.fingerHeight_nonneg`, `Export.fingerHeight_le_two`: the
  bounds on the profile.
* `Export.IsFingerMove.mem_range_iff_of_mem`: the new circles inside the chart.
* `Export.IsFingerMove.mem_range_iff_of_notMem`: the new circles outside the chart.
* `Export.IsFingerMove.eventually_mem_range_iff`: near a point outside the chart nothing changes.
-/

open Set Filter Topology Manifold3
open scoped Manifold ContDiff

namespace Export

/-- The profile vanishes where the square of the abscissa is at least `49/25`. -/
theorem fingerHeight_eq_zero {x : ℝ} (hx : 49 / 25 ≤ x ^ 2) : fingerHeight x = 0 := by
  rw [fingerHeight, Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

/-- The profile is nowhere negative. -/
theorem fingerHeight_nonneg (x : ℝ) : 0 ≤ fingerHeight x := by
  rcases le_or_gt (49 / 25) (x ^ 2) with h | h
  · rw [fingerHeight_eq_zero h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

/-- The profile is nowhere above `2`. -/
theorem fingerHeight_le_two (x : ℝ) : fingerHeight x ≤ 2 := by
  rcases le_or_gt (49 / 25) (x ^ 2) with h | h
  · rw [fingerHeight_eq_zero h]; norm_num
  · exact (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)).trans
      (by linarith [sq_nonneg x])

/-- The profile is continuous. -/
theorem continuous_fingerHeight : Continuous fingerHeight := by
  unfold fingerHeight
  exact (continuous_const.sub (continuous_pow 2)).mul
    (Real.smoothTransition.continuous.comp (by fun_prop))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {ι κ : Type*} {o : Manifold.Orientation (𝓡 2) S}
  {α α' : ι → Circle → S} {β β' : κ → Circle → S} {X : Set S} {j : κ}
  {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}

namespace IsFingerMove

/-- In the chart the new circles are the graph of the finger, which belongs to the moved circle. -/
theorem mem_range_iff_of_mem (h : IsFingerMove o α β X j c α' β') {x : S} (hx : x ∈ c.source)
    (i : κ) : x ∈ range (β' i) ↔ i = j ∧ c x 1 = fingerHeight (c x 0) := by
  rcases eq_or_ne i j with rfl | hi
  · rw [h.range_moved]
    constructor
    · rintro (hx' | ⟨q, hq, rfl⟩)
      · exact absurd hx hx'.2
      · rw [c.right_inv (h.target_eq ▸ mem_univ q)]
        exact ⟨rfl, hq⟩
    · rintro ⟨-, hq⟩
      exact Or.inr ⟨c x, hq, c.left_inv hx⟩
  · rw [h.range_beta i hi, h.mem_beta_iff x hx i]
    simp [hi]

/-- Outside the chart every circle is unchanged. -/
theorem mem_range_iff_of_notMem (h : IsFingerMove o α β X j c α' β') {x : S}
    (hx : x ∉ c.source) (i : κ) : x ∈ range (β' i) ↔ x ∈ range (β i) := by
  rcases eq_or_ne i j with rfl | hi
  · rw [h.range_moved]
    refine ⟨?_, fun h' => Or.inl ⟨h', hx⟩⟩
    rintro (hx' | ⟨q, -, rfl⟩)
    · exact hx'.1
    · exact absurd (c.map_target (h.target_eq ▸ mem_univ q)) hx
  · rw [h.range_beta i hi]

/-- The change is confined to a compact part of the chart, so near each point outside the chart
every circle is unchanged. -/
theorem eventually_mem_range_iff [T2Space S] (h : IsFingerMove o α β X j c α' β') {x : S}
    (hx : x ∉ c.source) : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ range (β' i) ↔ y ∈ range (β i) := by
  set K : Set S := c.symm '' Metric.closedBall 0 4
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono fun q _ => h.target_eq ▸ mem_univ q)
  have hxK : x ∉ K := by
    rintro ⟨q, -, rfl⟩
    exact hx (c.map_target (h.target_eq ▸ mem_univ q))
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy i
  by_cases hys : y ∈ c.source
  · rw [h.mem_range_iff_of_mem hys, h.mem_beta_iff y hys]
    refine and_congr_right fun _ => ?_
    have hfar : c y 0 ^ 2 < 49 / 25 → ¬ (0 ≤ c y 1 ∧ c y 1 ≤ 2) := by
      rintro hlt ⟨h0, h2⟩
      refine hy ⟨c y, ?_, c.left_inv hys⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith
    rcases le_or_gt (49 / 25) (c y 0 ^ 2) with hb | hb
    · rw [fingerHeight_eq_zero hb]
    · exact iff_of_false (fun he => hfar hb (he ▸ ⟨fingerHeight_nonneg _, fingerHeight_le_two _⟩))
        fun he => hfar hb (by rw [he]; norm_num)
  · exact h.mem_range_iff_of_notMem hys i

end IsFingerMove

end Export

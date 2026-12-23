/-
Small discs and quarters of a crossing chart.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Points of a crossing chart

The inverse of a crossing chart of the whole space as a map into the space, with its discs and
quarters near the crossing.

## Main results

* `FloerAnalysis.Isotopy.exists_ball_subset`: small discs lie in a given neighbourhood.
* `FloerAnalysis.Isotopy.exists_sector_point`: every quarter has points close to the centre.
-/

open Set Filter Topology Metric Manifold3

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {p : X}
  {c : OpenPartialHomeomorph (univ : Set X) ℂ}

/-- The inverse of a crossing chart of the whole space, as a map into the space. -/
noncomputable def chartPoint (c : OpenPartialHomeomorph (univ : Set X) ℂ) (z : ℂ) : X :=
  ((c.symm z : (univ : Set X)) : X)

/-- The inverse of a crossing chart is continuous on the unit disc. -/
theorem continuousOn_chartPoint (hc : IsCrossingChart univ A B p c) :
    ContinuousOn (chartPoint c) (ball 0 1) :=
  continuous_subtype_val.comp_continuousOn (hc.1 ▸ c.symm.continuousOn)

/-- A neighbourhood of the crossing contains the image of a small disc. -/
theorem exists_ball_subset (hc : IsCrossingChart univ A B p c) {N : Set X} (hN : N ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ MapsTo (chartPoint c) (ball 0 r) N := by
  have h0 : ContinuousAt (chartPoint c) 0 :=
    (continuousOn_chartPoint hc).continuousAt (ball_mem_nhds 0 one_pos)
  have hN' : N ∈ 𝓝 (chartPoint c 0) := by
    rw [show chartPoint c 0 = p from hc.2.1]
    exact hN
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (h0.preimage_mem_nhds hN')
  exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _,
    fun z hz => h (ball_subset_ball (min_le_left _ _) hz)⟩

/-- Every quarter has points in every disc round the centre. -/
theorem exists_sector_point (j : ZMod 4) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ HeegaardFloer.sector j, z ∈ ball (0 : ℂ) r := by
  obtain ⟨z, hz⟩ := sector_nonempty j
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (sector_subset_ball j hz)
  refine ⟨((min r 1 : ℝ) : ℂ) * z, smul_mem_sector hz (lt_min hr one_pos) (min_le_right _ _), ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc min r 1 * ‖z‖ < min r 1 * 1 := by gcongr
    _ ≤ r := by rw [mul_one]; exact min_le_left _ _

/-- The image of a quarter misses the two sets of curves. -/
theorem chartPoint_sector_notMem (hc : IsCrossingChart univ A B p c) {j : ZMod 4} {z : ℂ}
    (hz : z ∈ HeegaardFloer.sector j) : chartPoint c z ∈ (A ∪ B)ᶜ := by
  rintro (h | h)
  · exact im_ne_zero_of_mem_sector hz ((hc.2.2 z (sector_subset_ball j hz)).1.1 h)
  · exact re_ne_zero_of_mem_sector hz ((hc.2.2 z (sector_subset_ball j hz)).2.1 h)

end FloerAnalysis.Isotopy

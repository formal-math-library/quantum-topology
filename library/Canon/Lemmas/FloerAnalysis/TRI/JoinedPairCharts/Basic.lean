/-
First lemmas: joined chart families along two triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts

/-!
# Joined chart families along two triangles: first lemmas

## Main results

* `FloerAnalysis.IsTriangleData.replace_bottom`: the chart at the lower vertex can be chosen.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- In the data of static coordinates the chart at the lower vertex can be replaced by any chart
there that flattens the two sets of its edges. -/
theorem IsTriangleData.replace_bottom {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {T : Fin 3 → Set X} {vert : Fin 3 → X} {g : ℝ × ℝ → X}
    {e : Fin 3 → OpenPartialHomeomorph X (Fin d → ℂ)}
    {S : Fin 3 → Fin 3 → Submodule ℝ (Fin d → ℂ)} (h : IsTriangleData T vert g e S)
    {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hc : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c.symm c.target)
    (hsrc : vert 0 ∈ c.source) (h0 : c (vert 0) = 0) {S₀ : Fin 3 → Submodule ℝ (Fin d → ℂ)}
    (hedge : ∀ a, a ≠ oppositeEdge 0 → ∀ z ∈ c.source, z ∈ T a ↔ c z ∈ S₀ a)
    (hfin : ∀ a, a ≠ oppositeEdge 0 → d ≤ Module.finrank ℝ (S₀ a)) :
    IsTriangleData T vert g (Function.update e 0 c) (Function.update S 0 S₀) where
  continuousOn := h.continuousOn
  contMDiffOn := h.contMDiffOn
  map_zero := h.map_zero
  mem_edge := h.mem_edge
  tendsto_bottom := h.tendsto_bottom
  tendsto_top := h.tendsto_top
  smooth_charts k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hk]; exact h.smooth_charts k
  mem_source k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hsrc
    · rw [Function.update_of_ne hk]; exact h.mem_source k
  chart_zero k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact h0
    · rw [Function.update_of_ne hk]; exact h.chart_zero k
  flattened := h.flattened
  chart_edge k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self, Function.update_self]; exact hedge
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact h.chart_edge k
  le_finrank k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Function.update_self]; exact hfin
    · rw [Function.update_of_ne hk]; exact h.le_finrank k
  disjoint_corner := by
    rw [Function.update_of_ne (by decide)]; exact h.disjoint_corner

end FloerAnalysis

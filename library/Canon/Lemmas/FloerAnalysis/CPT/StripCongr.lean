/-
Changing a solution over the strip off the closed strip.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Limit
import Canon.Lemmas.FloerAnalysis.CPT.TamedStrip

/-!
# Solutions that agree on the closed strip

Being a solution of the strip equation depends only on the values on the closed strip.

## Main results

* `FloerAnalysis.IsStripSolution.congr_strip`: a map that agrees with a solution on the closed
  strip is a solution.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A map that agrees with a solution on the closed strip is a solution. -/
theorem IsStripSolution.congr_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X}
    {F : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v w : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ F D v)
    (heq : EqOn w v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ)) : IsStripSolution T₀ T₁ F D w := by
  refine ⟨h.isOpen, h.contMDiffOn.congr heq, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hev : w =ᶠ[𝓝 z] v := eventually_of_mem
      (inter_mem (h.isOpen.mem_nhds hz.1) (Icc_prod_univ_mem_nhds hz.2)) fun y hy => heq hy
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact h.equation z hz
  · rw [heq ⟨ht, left_mem_Icc.2 zero_le_one, mem_univ _⟩]
    exact h.edge_zero t ht
  · rw [heq ⟨ht, right_mem_Icc.2 zero_le_one, mem_univ _⟩]
    exact h.edge_one t ht

end FloerAnalysis

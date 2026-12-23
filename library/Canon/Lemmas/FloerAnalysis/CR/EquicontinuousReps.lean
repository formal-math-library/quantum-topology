import Canon.Lemmas.FloerAnalysis.CR.CompactOperator
import Canon.Lemmas.FloerAnalysis.LP.Embedding

/-!
# Sections of the strip are equicontinuous by their norm

For a finite `p > 2` Morrey's embedding gives the hypothesis of the compactness of decaying terms
of order zero, for any boundary conditions.
-/

open scoped ENNReal Topology
open MeasureTheory Set

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `2 < p < ∞` the representatives of sections are bounded and equicontinuous by the norm. -/
theorem hasEquicontinuousReps (hp : 2 < p) (hp' : p ≠ ∞)
    (F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)) : HasEquicontinuousReps F₀ F₁ p := by
  obtain ⟨C, hC0, hC⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  have hb := fun ξ : stripBoundarySpace F₀ F₁ p =>
    hC (jet ξ) ξ.2.1 (rep ξ) (continuousOn_rep ξ) (rep_ae_eq ξ)
  refine ⟨⟨C, fun ξ => (hb ξ).1⟩, fun ε hε => ?_⟩
  have hq : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp').2 hp
  have hα : 0 < 1 - 2 / p.toReal := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hq
  have h0 : Filter.Tendsto (fun r : ℝ => C * r ^ (1 - 2 / p.toReal)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      ((Real.continuous_rpow_const hα.le).const_mul C).tendsto (0 : ℝ)
  obtain ⟨δ, hδ, hlt⟩ := Metric.eventually_nhds_iff.1 (h0.eventually_le_const hε)
  refine ⟨δ, hδ, fun ξ x hx y hy hxy => ((hb ξ).2 y hy x hx).trans ?_⟩
  rw [dist_eq_norm] at hxy
  exact mul_le_mul_of_nonneg_right (hlt (y := ‖x - y‖) (by simpa using hxy)) (norm_nonneg _)

end FloerAnalysis.CR

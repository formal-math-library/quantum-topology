/-
The limits of sections of class `W^{1,p}` at the ends of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep

/-!
# Sections vanish at the ends

For `2 < p < ∞` the continuous representative of a section of class `W^{1,p}` on the strip tends
to zero at both ends, uniformly in `s`.

## Main statements

* `FloerAnalysis.GLUB.tendsto_rep_zero`: the limits.
-/

open scoped ENNReal Topology
open MeasureTheory Filter Set

noncomputable section

namespace FloerAnalysis.GLUB

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The representative of a section tends to zero at both ends of the strip. -/
theorem tendsto_rep_zero (hp : 2 < p) (hp' : p ≠ ∞) (ξ : stripBoundarySpace F₀ F₁ p) :
    Tendsto (CR.rep ξ) stripBot (𝓝 0) ∧ Tendsto (CR.rep ξ) stripTop (𝓝 0) := by
  constructor <;>
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨R, hR⟩ := TR.exists_norm_rep_le_of_large hp hp' ξ (half_pos hε)
    first
      | (filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (-R))),
          mem_inf_of_right (mem_principal_self _)] with x hx hxs
         rw [dist_zero_right]
         linarith [hR x hxs ((le_neg.1 (mem_Iic.1 hx)).trans (neg_le_abs _))])
      | (filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop R)),
          mem_inf_of_right (mem_principal_self _)] with x hx hxs
         rw [dist_zero_right]
         linarith [hR x hxs ((mem_Ici.1 hx).trans (le_abs_self _))])

end FloerAnalysis.GLUB

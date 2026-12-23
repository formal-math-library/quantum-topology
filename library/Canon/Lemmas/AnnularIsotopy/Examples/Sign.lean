/-
The sign of a function as a shading, without any regularity.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The sign of a function as a shading

The sign of a continuous function shades what its zeros leave of a set when both signs occur near
every zero.  Nothing is asked of the derivative of the function.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set
open scoped Topology

/-- The sign of a continuous function is a checkerboard shading of what its zeros leave of a set
`A`, if from each zero one can go in some direction inside `A` to positive values and in another one
to negative values. -/
theorem shading_sign_of_directions {A : Set ℂ} {G : ℂ → ℝ} (hG : Continuous G)
    (h : ∀ p ∈ A, G p = 0 →
      (∃ v : ℂ, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, p + t • v ∈ A ∧ 0 < G (p + t • v)) ∧
        ∃ v : ℂ, ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, p + t • v ∈ A ∧ G (p + t • v) < 0) :
    ContinuousOn (fun z => decide (0 < G z)) (A \ {z ∈ A | G z = 0}) ∧
      ∀ p ∈ {z ∈ A | G z = 0}, ∀ c,
        p ∈ closure {q ∈ A \ {z ∈ A | G z = 0} | decide (0 < G q) = c} := by
  have hcl : ∀ (p v : ℂ) (ε : ℝ), 0 < ε → ∀ S : Set ℂ, (∀ t ∈ Ioo (0 : ℝ) ε, p + t • v ∈ S) →
      p ∈ closure S := by
    intro p v ε hε S hS
    have hc : Filter.Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
      have h : Continuous fun t : ℝ => p + t • v := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hS t ht
  refine ⟨fun z hz => ContinuousAt.continuousWithinAt ?_, fun p hp c => ?_⟩
  · have hz0 : G z ≠ 0 := fun h => hz.2 ⟨hz.1, h⟩
    rcases hz0.lt_or_gt with h | h
    · refine (continuousAt_const (y := false)).congr ?_
      filter_upwards [hG.continuousAt.eventually (gt_mem_nhds h)] with w hw
        using (decide_eq_false hw.not_gt).symm
    · refine (continuousAt_const (y := true)).congr ?_
      filter_upwards [hG.continuousAt.eventually (lt_mem_nhds h)] with w hw
        using (decide_eq_true hw).symm
  · obtain ⟨⟨v, ε, hε, hv⟩, v', ε', hε', hv'⟩ := h p hp.1 hp.2
    cases c
    · exact hcl p v' ε' hε' _ fun t ht => ⟨⟨(hv' t ht).1, fun h => (hv' t ht).2.ne h.2⟩,
        decide_eq_false (hv' t ht).2.not_gt⟩
    · exact hcl p v ε hε _ fun t ht => ⟨⟨(hv t ht).1, fun h => (hv t ht).2.ne' h.2⟩,
        decide_eq_true (hv t ht).2⟩

end ComparisonTheorems.AnnularIsotopy.Examples

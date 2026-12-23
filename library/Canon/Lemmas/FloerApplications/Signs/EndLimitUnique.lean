/-
Lemmas only: uniqueness of the limit at an end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill

/-!
# The limit at an end is unique

Two limits of one function at one end agree on the interval.

## Main results

* `FarFloer.Signs.eqOn_of_endLimit`: the two limits agree.
-/

open scoped ContDiff Topology
open Set FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- A function has one limit at an end. -/
theorem eqOn_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {l m : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) (h' : EndLimit f m σ) : EqOn l m (Icc 0 1) := by
  intro s hs
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le (half_pos hε)
  obtain ⟨T', hT'⟩ := h'.exists_norm_sub_le (half_pos hε)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, max T T' ≤ ((σ : ℤ) : ℝ) * t :=
    ⟨((σ : ℤ) : ℝ) * max T T', by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp⟩
  have h₁ := hT (s, t) ⟨hs, mem_univ _⟩ ((le_max_left _ _).trans ht)
  have h₂ := hT' (s, t) ⟨hs, mem_univ _⟩ ((le_max_right _ _).trans ht)
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (s, t)) _).trans ?_
  rw [norm_sub_rev (l s)]
  linarith

end FarFloer.Signs

end

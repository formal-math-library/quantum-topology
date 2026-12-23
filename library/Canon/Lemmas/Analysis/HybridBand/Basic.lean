/-
First lemmas: hybrids of two embedded bands with a common edge.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hybrids of two embedded bands with a common edge: first lemmas
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HybridBand

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A continuous positive function on a compact set is bounded below by a positive constant. -/
theorem exists_pos_forall_le {α : Type*} [TopologicalSpace α] {T : Set α} (hT : IsCompact T)
    {f : α → ℝ} (hf : ContinuousOn f T) (hpos : ∀ x ∈ T, 0 < f x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ T, d ≤ f x := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hT.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

end HybridBand

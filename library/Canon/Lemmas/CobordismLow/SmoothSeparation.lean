import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth separation of closed sets of a normed space

## Main results

* `CobordismLow.exists_smooth_separating`: two disjoint closed sets of a normed space of finite
  dimension are separated by a smooth function with values in the unit interval.
-/

open Set
open scoped ContDiff Manifold

namespace CobordismLow

/-- Two disjoint closed sets of a normed space of finite dimension have a smooth separating
function. -/
theorem exists_smooth_separating {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    (hd : Disjoint s t) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ EqOn f 0 s ∧ EqOn f 1 t ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, h₀, h₁, h⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hs ht hd
  exact ⟨f, f.contMDiff.contDiff, h₀, h₁, h⟩

end CobordismLow

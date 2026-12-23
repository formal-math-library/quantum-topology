/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp

/-!
# The substantial series as a closure

The series of diagrams that are substantial for a set of colours are the closure, for the degree
topology, of the combinations of such diagrams.

## Main results

* `JacobiSeries.mem_substantial_iff_exists`: a series is substantial exactly if it agrees with
  combinations of substantial diagrams up to every degree.
-/

namespace FiniteTypeFoundations.JacobiSeries

variable {k : Type*} [CommRing k] {C : Type}

/-- **The substantial series are the closure of the combinations of substantial diagrams.**  A
series is substantial for `T` if and only if, for every `N`, its terms of degree less than `N` are
those of a combination of diagrams that are substantial for `T`. -/
theorem mem_substantial_iff_exists {T : Set C} {x : JacobiSeries k C} :
    x ∈ substantial k T ↔ ∀ N, ∃ y ∈ DiagramSpace.substantialPart k T,
      truncation x N = DiagramSpace.degreeTrunc k C N y := by
  refine ⟨fun hx N => ⟨_, truncation_mem_substantialPart hx N,
    (degreeTrunc_truncation x le_rfl).symm⟩, fun h => mem_substantial.2 fun d => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h (d + 1)
  obtain ⟨z, hz, hxz⟩ := h d
  have : GradedCompletion.component _ d x = truncation x (d + 1) - truncation x d := by
    rw [truncation, Finset.sum_range_succ, truncation, add_sub_cancel_left]
  rw [this, hxy, hxz]
  exact sub_mem (by
    rw [DiagramSpace.degreeTrunc, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => DiagramSpace.degreeProj_mem_substantialPart hy i) (by
    rw [DiagramSpace.degreeTrunc, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => DiagramSpace.degreeProj_mem_substantialPart hz i)

end FiniteTypeFoundations.JacobiSeries

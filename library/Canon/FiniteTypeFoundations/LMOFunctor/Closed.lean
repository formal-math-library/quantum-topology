/-
Series of trivalent graphs among the series of coloured Jacobi diagrams.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Jacobi.Truncation

/-!
# Series of trivalent graphs as series of coloured diagrams

The invariant of a closed manifold is a series of graphs without legs; it is a series of diagrams
with coloured legs for every set of colours.

## Main definitions

* `FiniteTypeFoundations.JacobiSeries.ofClosed C`: this map of series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

/-- A trivalent graph of degree `d` has degree `d` among the coloured diagrams. -/
theorem ofSpace_mem_degreePart {C : Type} {d : ℕ} {x : Space ℚ Empty}
    (hx : x ∈ Space.degreePart ℚ d) :
    DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C) x ∈ DiagramSpace.degreePart ℚ C d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, rfl⟩ := hx
    rw [DiagramSpace.ofSpace_of]
    exact DiagramSpace.of_mem_degreePart G _ (by simp)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The map `A(∅) → A(C)` of series that reads a series of trivalent graphs as one of diagrams
without legs.

See more: chm-functorial-lmo-invariant p.19
Convention: degree by degree, the degree being half the number of trivalent vertices on both sides; the action a ⊔ x of A(∅) is read as the product of this map's value at a with x in the algebra of series under disjoint union, the components of γ standing as colours C. -/
def JacobiSeries.ofClosed (C : Type) : Space.Completed ℚ →ₗ[ℚ] JacobiSeries ℚ C :=
  GradedCompletion.mapL (DiagramSpace.ofSpace ℚ (Empty.elim : Empty → C))
    fun _ _ hx => ofSpace_mem_degreePart hx

end FiniteTypeFoundations

end

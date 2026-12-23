/-
The cone over the link of a vertex.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# The cone over the link of a vertex

* `DefectTQFT.linkCone`: the non-negative coefficient vectors supported in the link of a vertex,
  on which the fans at the vertex are given.
-/

namespace DefectTQFT

variable {α : Type*} [DecidableEq α]

/-- The vectors with non-negative coordinates supported in the link of a vertex. -/
def linkCone (L : AbstractSimplicialComplex α) (v : α) : Set (α → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∃ t ∈ L.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0}

end DefectTQFT

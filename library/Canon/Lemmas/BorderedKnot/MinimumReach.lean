/-
Every vertex of the operation graph of a minimum lies on a path between boundary vertices.
-/
import Canon.BorderedKnot.Minimum
import Mathlib.Logic.Relation

/-!
# The operation graph of a minimum has no vertex to spare

Each inner vertex is entered by a labelled edge and leads back to a boundary vertex, so the
operations see all of them.

## Main results

* `BorderedKnot.MinimumVertex.exists_between_boundary`: the paths through a vertex.
-/

namespace BorderedKnot.MinimumVertex

/-- An edge with some label joins the two vertices. -/
def Joined (v w : MinimumVertex) : Prop :=
  ∃ (p q : ℕ) (hasC : Bool), edge p q hasC v = some w

/-- From an inner vertex named by a power some path leads back to the left boundary vertex. -/
theorem power_reaches_boundaryLC (t : ℕ) :
    Relation.ReflTransGen Joined (power t) boundaryLC := by
  induction t with
  | zero => exact .single ⟨1, 0, true, by simp [edge]⟩
  | succ t ih => exact .head ⟨0, 0, true, by simp [edge]⟩ ih

/-- Every vertex is on a path of the graph from a boundary vertex to a boundary vertex. -/
theorem exists_between_boundary (v : MinimumVertex) :
    ∃ a b : MinimumVertex, a.IsBoundary ∧ b.IsBoundary ∧
      Relation.ReflTransGen Joined a v ∧
      Relation.ReflTransGen Joined v b := by
  cases v with
  | boundaryR => exact ⟨boundaryR, boundaryR, trivial, trivial, .refl, .refl⟩
  | boundaryLC => exact ⟨boundaryLC, boundaryLC, trivial, trivial, .refl, .refl⟩
  | innerC =>
    exact ⟨boundaryR, boundaryLC, trivial, trivial, .single ⟨0, 1, false, by simp [edge]⟩,
      .single ⟨1, 0, false, by simp [edge]⟩⟩
  | power t =>
    exact ⟨boundaryLC, boundaryLC, trivial, trivial,
      .single ⟨2 * t + 1, 0, false, by simp [edge]; omega⟩, power_reaches_boundaryLC t⟩
  | leftPower t =>
    refine ⟨boundaryLC, boundaryLC, trivial, trivial,
      .single ⟨2 * (t + 1), 0, false, by simp [edge]⟩, ?_⟩
    exact .head ⟨1, 0, true, by simp [edge]⟩ (power_reaches_boundaryLC t)

end BorderedKnot.MinimumVertex

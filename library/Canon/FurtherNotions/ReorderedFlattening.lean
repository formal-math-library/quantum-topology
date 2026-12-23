/-
Flattened tetrahedra whose vertices are put in another order.
-/
import Canon.RingTheory.KTheory.StrongFlattening

/-!
# Flattenings with reordered vertices

The log-parameters of a flattening belong to the edges of an ideal tetrahedron with ordered
vertices. Another order of the vertices gives another flattening of the same tetrahedron.

## Main definitions

* `FurtherNotions.IsReordering`: a flattening and the same one with its vertices reordered.
-/

noncomputable section

open FlattenedBloch

namespace FurtherNotions

/-- The flattening `G` is **the flattening `F` with its vertices reordered** by the permutation `σ`:
it belongs to the same ideal tetrahedron, whose vertex `a` is now the vertex `σ a`. Every edge keeps
its log-parameter if `σ` is even; if `σ` is odd, the new order gives the tetrahedron the other
orientation, and the log-parameter of every edge changes its sign. For a shape in the upper
half-plane these are the formulas of the source, by `FurtherNotions.exists_isReordering_even_iff` and
`FurtherNotions.exists_isReordering_odd_iff`.

See more: neumann-extended-bloch-group p.39
Convention: given by the edges, for every shape; the formulas of the page are for shapes in the upper half-plane, where they follow. -/
def IsReordering (σ : Equiv.Perm (Fin 4)) (F G : Flattening) : Prop :=
  ∀ a b, a ≠ b → G.edgeParam (σ a) (σ b) = (Equiv.Perm.sign σ : ℤ) • F.edgeParam a b

end FurtherNotions

end

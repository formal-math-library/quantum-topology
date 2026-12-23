import Canon.Jacobi.DiagramEquivalence
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The filtrations of the spaces spanned by diagrams by the number of external vertices

A diagram with legs on one oriented circle has finitely many external vertices, the univalent
vertices on the circle, and so has a Chinese character, whose univalent vertices are free. In
the vector space freely spanned by the diagrams of either sort, with no relation between
diagrams, the diagrams with at most `n` external vertices span a subspace; these subspaces
increase with `n` and exhaust the space.

A diagram is presented by naming its vertices, by listing the three half-edges at each trivalent
vertex and by listing its legs; the diagrams themselves are the classes of the presentations
under `Jacobi.TangleDiagram.EquivalentAt`, for the kind of place at which the legs sit.

## Main definitions

* `Jacobi.DiagramClass c`: the diagrams with one site of kind `c`; `Jacobi.DiagramClass.mk c D`
  is the diagram that `D` presents.
* `Jacobi.externalVertexFiltration k c n`: the span of the diagrams with at most `n` external
  vertices, in the space freely spanned by the diagrams with one site of kind `c`.
-/

namespace Jacobi

/-- The diagrams with one site, whose legs are placed as the kind `c` says: the classes of the
presentations under `Jacobi.TangleDiagram.EquivalentAt`. Two presentations give the same diagram
when they differ by the names of the vertices, by the slot from which the three half-edges at a
trivalent vertex are listed, and by the list of the legs as far as the kind allows: the legs keep
their order on an interval, their cyclic order on a circle, and are unordered when they are
free. -/
def DiagramClass (c : SiteKind) : Type 1 :=
  Quot (TangleDiagram.EquivalentAt fun _ : Unit => c)

/-- The diagram that `D` presents, its legs being placed as the kind `c` says. -/
def DiagramClass.mk (c : SiteKind) (D : TangleDiagram Unit) : DiagramClass c :=
  Quot.mk _ D

/-- The subspaces `D_n` and `C_n` of the filtrations by the number of external vertices: the
span, in the vector space over `k` freely spanned by the diagrams, of the diagrams with at most
`n` external vertices.

Here a diagram is a uni-trivalent graph with a cyclic order at each trivalent vertex and an
external, that is univalent, vertex in each connected component, the empty graph included,
together with the way in which the external vertices are placed, which the kind `c` gives. For
`c = SiteKind.circle` they lie on an oriented circle, and presentations that differ by the point
at which the circle is cut give one diagram: the diagrams are those with legs on a circle, and
the subspace is `D_n`. For `c = SiteKind.asterisk` the external vertices are free and unordered:
the diagrams are the Chinese characters in which every connected component has an external
vertex, and the subspace is `C_n`. For `c = SiteKind.interval` the external vertices lie in
order on a directed line, and for `c = SiteKind.circledAsterisk` they are free and unordered,
as for the asterisk. No relation between different diagrams is imposed.

See more: bar-natan-vassiliev-invariants p.30
See more: bar-natan-vassiliev-invariants p.30

Convention: one declaration gives both filtrations, D_n at SiteKind.circle, C_n at SiteKind.asterisk, and at SiteKind.interval the D_n of p.16's linear diagrams D^l (circle made a directed line); a diagram is a class under Jacobi.TangleDiagram.EquivalentAt, and these classes freely span the space. -/
noncomputable def externalVertexFiltration (k : Type*) [Field k] (c : SiteKind) (n : ℕ) :
    Submodule k (DiagramClass c →₀ k) :=
  Submodule.span k
    {x | ∃ D : TangleDiagram Unit,
      D.numLegs () ≤ n ∧ x = Finsupp.single (DiagramClass.mk c D) 1}

end Jacobi

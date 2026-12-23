import Canon.Jacobi.TangleSpace

/-!
# The framing independence relation on Jacobi diagrams on the circle

A Jacobi diagram on the oriented circle contains an *isolated chord* when an edge of its graph
joins two univalent vertices that are neighbours on the circle: one of the two arcs into which
they cut the circle carries no further univalent vertex. The framing independence relation, FI,
sets every such diagram equal to zero. Every component of the graph of a Jacobi diagram on the
circle has a univalent vertex, so that the space of these diagrams is `Jacobi.ClosedSpace`.

## Main definitions

* `Jacobi.TangleDiagram.HasIsolatedChord D`: the diagram `D` on the circle contains an isolated
  chord.
* `Jacobi.ClosedSpace.isolatedChordSpan k d`: the submodule of the part of degree `d` of the
  space of Jacobi diagrams on the circle spanned by the diagrams that contain an isolated chord.
* `Jacobi.ClosedSpace.FIQuotient k d`: the quotient `A(S¹; R)(d)/FI` by that submodule, with its
  quotient map `Jacobi.ClosedSpace.FIQuotient.mk k d`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- A Jacobi diagram on the circle *contains an isolated chord* when some edge of its graph joins
two univalent vertices `p` and `q`, so that it meets no trivalent vertex, and one of the two arcs
into which `p` and `q` cut the circle contains no further univalent vertex: going round the
circle along its orientation, `q` is the univalent vertex met next after `p`. The edge has no
direction, so the arc from `q` to `p` is covered by exchanging the names `p` and `q`. -/
def HasIsolatedChord (D : TangleDiagram Unit) : Prop :=
  ∃ (p q : D.L) (l : List D.L), D.graph.pair (Sum.inr p) = Sum.inr q ∧
    (D.legs ()).IsRotated (p :: q :: l)

end TangleDiagram

namespace ClosedSpace

variable (k : Type*) [CommRing k]

/-- The submodule of the part `A(S¹; R)(d)` of degree `d` of the space of Jacobi diagrams on the
circle that is spanned by the classes of the diagrams of degree `d` containing an isolated
chord. -/
def isolatedChordSpan (d : ℕ) :
    Submodule k (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d) :=
  Submodule.span k {a | ∃ D : TangleDiagram Unit, D.degree = d ∧ D.HasIsolatedChord ∧
    (a : ClosedSpace k) = TangleSpace.of k (fun _ : Unit => SiteKind.circle) D}

/-- The quotient `A(S¹; R)(d)/FI` of the part of degree `d` of the space of Jacobi diagrams on
the oriented circle by the framing independence relation FI, which sets equal to zero every
Jacobi diagram on the circle that contains an isolated chord: an edge joining two univalent
vertices such that one of the two arcs into which they cut the circle contains no further
univalent vertex. It is the quotient of `A(S¹; R)(d)`, in which the relations AS, IHX and STU
already hold, by the submodule spanned by the diagrams of degree `d` that contain an isolated
chord.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
Convention: `A(S¹; R)(d)` is `Jacobi.TangleSpace.degreePart` of `Jacobi.ClosedSpace`: every component of the graph of a diagram has a univalent vertex on the circle, so the theta graph beside the circle is no diagram; `d` is a natural number, no diagram having a negative degree. -/
def FIQuotient (d : ℕ) : Type _ :=
  TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d ⧸ isolatedChordSpan k d
deriving AddCommGroup, Module k

/-- The quotient map from the part of degree `d` of the space of Jacobi diagrams on the circle
to its quotient by the framing independence relation. -/
def FIQuotient.mk (d : ℕ) :
    TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) d →ₗ[k] FIQuotient k d :=
  Submodule.mkQ _

end ClosedSpace

end Jacobi

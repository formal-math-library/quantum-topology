import Canon.Jacobi.ConnectedSum
import Canon.Lemmas.Jacobi.EdgeAction
import Mathlib.Algebra.Algebra.Unitization

/-!
# The edge action of the algebra of 3-graphs on the primitive space of closed diagrams

The primitive space `P` of the algebra `C` of closed Jacobi diagrams is spanned by the closed
diagrams whose graph, without the Wilson loop, is connected. A 3-graph `G` acts on such a diagram
`D`: an edge of `G` and an edge of the graph of `D` are cut and the four ends are joined
crosswise, so that `G` sits in the edge of `D`. The class of the result does not depend on the
two edges, and the action is bilinear. The 3-graph without vertices, the circle, is the unit of
the algebra `Γ` of 3-graphs and acts as the identity.

## Main definitions

* `Jacobi.primitiveSpace k`: the primitive space `P`, inside the space of closed diagrams.
* `Jacobi.edgeInsertion k`: the action on `P` of the 3-graphs that have a vertex.
* `Jacobi.edgeAction k`: the edge action of `Γ` on `P`.
-/

noncomputable section

namespace Jacobi

/-- The primitive space `P` of the space of closed diagrams over `k`: the span of the classes of
the closed diagrams whose graph, without the Wilson loop, is connected. -/
def primitiveSpace (k : Type*) [CommRing k] : Submodule k (ClosedSpace k) :=
  Submodule.span k {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ x = TangleSpace.of k _ D}

variable (k : Type*) [Field k] [CharZero k]

/-- The action on the primitive space `P` of the 3-graphs that have a vertex, as a bilinear map:
the class of a connected trivalent graph `G` without legs sends the class of a closed diagram `D`
with connected graph to the class of the closed diagram whose graph is `D` with `G` put into one
of its edges. It is the restriction to `P` of the operator `Jacobi.TangleSpace.edgeOp` on all
closed diagrams, which sends a diagram to the average, over its trivalent vertices and its legs,
of the diagrams with `G` put into an edge there; this average respects STU, and on a diagram
with connected graph all its terms are equal. -/
def edgeInsertion : ↥(connSubmodule k Empty) →ₗ[k] ↥(primitiveSpace k) →ₗ[k]
    ↥(primitiveSpace k) :=
  LinearMap.mk₂ k
    (fun g x => ⟨TangleSpace.edgeOp (fun _ : Unit => SiteKind.circle) (fun _ => nofun) g.1 x.1,
      TangleSpace.edgeOp_mem _ _ g.2 x.2⟩)
    (fun g g' x => Subtype.ext (by simp))
    (fun c g x => Subtype.ext (by simp))
    (fun g x x' => Subtype.ext (by simp))
    (fun c g x => Subtype.ext (by simp))

/-- The **edge action of `Γ` on the primitive space `P`**, as a bilinear map `Γ × P → P`. Here
`Γ` is the algebra of 3-graphs, a 3-graph being a connected graph all of whose vertices are
trivalent, with a cyclic order of the half-edges at each vertex, taken modulo AS and IHX, and `P`
is the span, in the space of closed diagrams, of the classes of the diagrams whose graph, without
the Wilson loop, is connected. For a 3-graph `G` with a vertex and such a diagram `D`, the class
`G · D` is that of the closed diagram obtained by cutting an edge of `G` and an edge of the graph
of `D` and joining the four ends crosswise: `G` is put into the edge of `D`, the legs of `D` stay
where they are on the Wilson loop. The result does not depend on the two edges, because `D` is
connected. The 3-graph without vertices, the unit of `Γ`, acts as the identity: an element of `Γ`
acts by the multiplication by its term of degree `0` plus the insertion `Jacobi.edgeInsertion`
of the rest.

See more: cdm-vassiliev-book p.215
See more: cdm-vassiliev-book p.216
See more: cdm-vassiliev-book p.219
See more: cdm-vassiliev-book p.219 ; cdm-vassiliev-book p.215
Convention: Γ is the unitization of `Jacobi.connSubmodule k Empty` (3-graphs with a vertex, connected sum as product), the adjoined unit being the circle without vertices; P is `Jacobi.primitiveSpace k`; edges are those of the graph, not arcs of the Wilson loop; `k` is a field of characteristic 0. -/
def edgeAction : Unitization k ↥(connSubmodule k Empty) →ₗ[k] ↥(primitiveSpace k) →ₗ[k]
    ↥(primitiveSpace k) :=
  LinearMap.lsmul k ↥(primitiveSpace k) ∘ₗ (Unitization.fstHom k _).toLinearMap +
    edgeInsertion k ∘ₗ Unitization.sndHom k k _

end Jacobi

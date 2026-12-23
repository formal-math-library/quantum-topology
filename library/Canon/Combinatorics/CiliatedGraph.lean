/-
Ciliated graphs.
-/
import Mathlib.Data.Finite.Defs
import Mathlib.Order.Defs.LinearOrder

/-!
# Ciliated graphs

A ciliated graph is built as a ribbon graph is, with a linear order in place of the cyclic order:
it is a finite graph with a linear order on the flags at each vertex. The flags of the graph are
its half-edges, the ends of its edges, so that a loop has two flags at its vertex.

## Main definitions

* `Combinatorics.CiliatedGraph V H`: a ciliated graph with vertices `V` and half-edges `H`.
-/

namespace Combinatorics

/-- A ciliated graph with vertices `V` and flags (half-edges) `H`: a finite graph, in which loops
and multiple edges are allowed, with a linear order on the set of flags meeting each vertex.

The graph is given by its half-edges, the ends of its edges, as for a ribbon graph: `vert h` is
the vertex that the half-edge `h` meets and `flip h` is the other end of the same edge. So an
edge is a pair `{h, flip h}`, it joins `vert h` to `vert (flip h)`, and it is a loop when these
agree, in which case both of its half-edges meet that vertex. The order `order v` at the vertex
`v` is a linear order on the half-edges `h` with `vert h = v`.

See more: bzbj-integrating-quantum-groups p.35
See more: bzbj-integrating-quantum-groups p.35
Convention: the flags are the half-edges, so a loop counts twice at its vertex; a vertex may be isolated. -/
structure CiliatedGraph (V H : Type*) [Finite V] [Finite H] where
  /-- The vertex that a half-edge meets. -/
  vert : H → V
  /-- The other half-edge of the same edge. -/
  flip : H → H
  flip_flip : ∀ h, flip (flip h) = h
  flip_ne : ∀ h, flip h ≠ h
  /-- The linear order on the half-edges that meet a vertex. -/
  order : ∀ v : V, LinearOrder {h : H // vert h = v}

end Combinatorics

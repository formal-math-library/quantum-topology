import Mathlib.Algebra.Group.End
import Mathlib.Data.Finite.Defs

/-!
# Ribbon graphs

A ribbon graph, or fat graph, is a finite graph with a cyclic order on the ends of the edges at
each vertex. The graph is given here by its half-edges, the ends of its edges, so that a loop
has two half-edges at its vertex.

## Main definitions

* `Combinatorics.RibbonGraph V H`: a ribbon graph with vertices `V` and half-edges `H`.
-/

namespace Combinatorics

/-- A ribbon graph (fat graph) with vertices `V` and half-edges `H`: a finite graph, in which
loops and multiple edges are allowed, with a cyclic order on the half-edges at each vertex.

The graph is given by its half-edges, the ends of its edges: `vert h` is the vertex at which the
half-edge `h` lies and `flip h` is the other end of the same edge. So an edge is a pair
`{h, flip h}`, it joins `vert h` to `vert (flip h)`, and it is a loop when these agree, in which
case both of its half-edges lie at that vertex. The cyclic order at a vertex is given by its
successor map: `next h` is the half-edge that follows `h` at the same vertex, and from any
half-edge at a vertex repeated use of `next` reaches every half-edge at that vertex.

See more: fock-goncharov-moduli-local-systems p.45
See more: chekhov-fock-quantum-teichmuller p.2
Convention: the half-edges are ordered, not the flags `(v, E)`, so a loop counts twice at its vertex; a cyclic order on a finite set is recorded by its successor permutation, of which the set is one orbit; a vertex may be isolated. -/
structure RibbonGraph (V H : Type*) [Finite V] [Finite H] where
  /-- The vertex at which a half-edge lies. -/
  vert : H → V
  /-- The other half-edge of the same edge. -/
  flip : H → H
  flip_flip : ∀ h, flip (flip h) = h
  flip_ne : ∀ h, flip h ≠ h
  /-- The half-edge that follows a half-edge in the cyclic order at its vertex. -/
  next : Equiv.Perm H
  vert_next : ∀ h, vert (next h) = vert h
  exists_pow_next_eq : ∀ h h', vert h = vert h' → ∃ n : ℕ, (next ^ n) h = h'

end Combinatorics

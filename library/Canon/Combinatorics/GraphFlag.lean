import Mathlib.Combinatorics.Graph.Basic

/-!
# Flags of a graph

A flag of a graph is a vertex together with an edge that ends at it.  Fock and Goncharov use
flags to define ribbon graphs: a ribbon graph is a finite graph with a cyclic order on the flags
at each vertex.

## Main definitions

* `Graph.flagSet G`: the set of flags `(v, E)` of the graph `G`.
-/

namespace Graph

variable {α β : Type*}

/-- The flags of a graph `Γ`: the pairs `(v, E)` of a vertex `v` of `Γ` and an edge `E` of `Γ`
such that `v` is an endpoint of `E`.

See more: fock-goncharov-moduli-local-systems p.45
See more: fock-goncharov-moduli-local-systems p.45
Convention: a graph is Mathlib's `Graph α β`, with vertices in `α` and edges in `β`, in which loops and multiple edges are allowed; a flag is a pair, so a loop has one flag. -/
def flagSet (G : Graph α β) : Set (α × β) :=
  {p | G.Inc p.2 p.1}

end Graph

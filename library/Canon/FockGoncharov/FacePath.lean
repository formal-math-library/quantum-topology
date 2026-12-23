import Canon.FockGoncharov.RibbonGraph
import Mathlib.Data.List.Chain

/-!
# Face paths of a ribbon graph

A ribbon graph thickens to a surface glued from thin ribbons, and the boundary components of that
surface are traced on the graph by the closed paths that turn left at every vertex: the face
paths.  Here a ribbon graph of any valence is given as in `FockGoncharov.TrivalentRibbonGraph`, by
the permutation of the edge ends that sends an edge end to the next one at the same vertex; no
condition is put on that permutation.

## Main definition

* `FockGoncharov.IsFacePath rot p`: the list `p` of oriented edges is a face path of the ribbon
  graph with rotation `rot`, read from its first oriented edge.
-/

namespace FockGoncharov

variable {E : Type*}

/-- Face paths of a ribbon graph.  The graph has its edges indexed by `E`; its flags are the edge
ends `(e, b)`, two for every edge, and `rot` is the permutation of the edge ends that sends each
one to the next in the cyclic order at its vertex, so that the vertices are the cycles of `rot`.
Every valence is allowed.

An edge end `a` also stands for the oriented edge that leaves the vertex of `a` along the edge of
`a` and arrives at the other end `otherEnd a`.  A path that runs along `a` and then along `b`
turns left at the vertex between them when the end of arrival is the successor of the end of
departure, that is `rot b = otherEnd a`.

`IsFacePath rot p` says that the list `p` of oriented edges is a closed path turning left at
every vertex, also at the one where the last oriented edge arrives and the first leaves, and that
it is stopped before it repeats itself: no oriented edge occurs twice in `p`.  The list is not
empty, and it is the face path read from its first oriented edge; the rotations of `p` are the
same closed path read from its other oriented edges.

See more: fock-goncharov-moduli-local-systems p.45
See more: fock-goncharov-moduli-local-systems p.46
See more: chekhov-fock-quantum-teichmuller p.2
See more: fock-goncharov-moduli-local-systems p.46
See more: fock-goncharov-moduli-local-systems p.45
Convention: a flag is an edge end (e, b), so a loop has two flags at its vertex; a closed path is the list of its oriented edges from a first one; a graph is a permutation of the edge ends of the edges E, which may be infinite, and has no vertex without edges. -/
def IsFacePath (rot : Equiv.Perm (E × Bool)) (p : List (E × Bool)) : Prop :=
  p.Nodup ∧ ∃ d, p.head? = some d ∧ (p ++ [d]).IsChain fun a b => rot b = otherEnd a

end FockGoncharov

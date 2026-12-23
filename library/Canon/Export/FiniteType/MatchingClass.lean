/-
The trivalent graph glued from a matching of legs.
-/
import Canon.Jacobi.Sum
import Canon.Jacobi.Space

/-!
# The class of a matching

A matching of the legs of `v` tripods glues them to a trivalent graph.

## Main definitions

* `Export.matchingClass R τ hτ hne`: the class of this graph modulo AS and IHX.
-/

noncomputable section

namespace Export

open Jacobi

/-- The class in the space `A(∅; R)` of trivalent graphs modulo AS and IHX of the graph glued
from the matching `τ` of the `3 v` legs of `v` tripods: it has the `v` trivalent vertices, each
oriented by the cyclic order of its legs `(i, 0)`, `(i, 1)`, `(i, 2)`, and one edge for each pair
`{s, τ s}`.

See more: standard textbooks
See more: ggp-calculus-clovers-finite p.13
Convention: legs are numbered from 0; pairs of legs of one tripod, which give loops, are allowed, as are several edges between two vertices. -/
def matchingClass (R : Type*) [CommRing R] {v : ℕ} (τ : Equiv.Perm (Fin v × Fin 3))
    (hτ : Function.Involutive τ) (hne : ∀ s, τ s ≠ s) : Space R Empty :=
  Space.of R v (Diagram.ofPerm (Equiv.sumEmpty (Fin v × Fin 3) Empty).symm τ hτ hne)

end Export

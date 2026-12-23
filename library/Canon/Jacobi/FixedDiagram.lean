import Canon.Jacobi.Space
import Canon.Jacobi.Operations

/-!
# Fixed diagrams

A fixed diagram is a connected vertex-oriented uni-trivalent graph with numbered legs, regarded
modulo the relations AS and IHX. The fixed diagrams with `n` legs are the elements
`Jacobi.fixedDiagrams R n` of the space `Jacobi.Space R (Fin n)` of graphs on `n` numbered points
modulo AS and IHX.
-/

namespace Jacobi

/-- The fixed diagrams with `n` legs: the connected finite uni-trivalent graphs with legs numbered
`0, …, n - 1` and with a cyclic order of the three half-edges at each trivalent vertex, regarded
modulo the relations AS and IHX, without the relation STU. They are the classes of the connected
graphs in the space `Jacobi.Space R (Fin n)` of graphs on `n` numbered points modulo AS and IHX.
The numbering of the legs is the linear order on the set of legs. The empty graph is not
connected, and a fixed diagram may have no leg.

See more: cdm-vassiliev-book p.222
Convention: a fixed diagram is given by its class modulo AS and IHX in `Jacobi.Space R (Fin n)`, over any commutative ring `R` (the source: `ℚ`); its legs are numbered from `0`, the leg `i` at the point `i`; the cyclic order at a vertex `v` is that of its half-edges `(v, 0)`, `(v, 1)`, `(v, 2)`. -/
def fixedDiagrams (R : Type*) [CommRing R] (n : ℕ) : Set (Space R (Fin n)) :=
  {x | ∃ (m : ℕ) (D : Diagram (Fin m) (Fin n)), D.Connected ∧ x = Space.of R m D}

end Jacobi

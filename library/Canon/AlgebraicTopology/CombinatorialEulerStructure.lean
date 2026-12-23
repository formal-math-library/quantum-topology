/-
The set of combinatorial Euler structures of a finite CW complex.
-/
import Canon.EulerStructure.Combinatorial

/-!
# The set `Eul(X)` of combinatorial Euler structures

An Euler chain in a finite CW complex `X` is a singular 1-chain whose boundary is the
alternating sum, over the cells, of one point in each open cell
(`Topology.CWComplex.EulerChain`).  Two Euler chains `ξ`, `η` have a quotient `ξ / η` in
`H₁(X)`, the class of the cycle made of `ξ - η` and of paths inside the cells from the points of
`ξ` to the points of `η` (`Topology.CWComplex.EulerChain.IsQuotient`).  A combinatorial Euler
structure on `X` is a class of Euler chains under the relation `ξ / η = 1`.

## Main definitions

* `Topology.CombinatorialEulerStructure X`: the set `Eul(X)` of combinatorial Euler structures
  on `X`.
* `Topology.CombinatorialEulerStructure.mk ξ`: the Euler structure `[ξ]` of an Euler chain `ξ`.
-/

universe u

namespace Topology

/-- The set `Eul(X)` of **combinatorial Euler structures** on a finite CW complex `X`: the set
of classes of Euler chains in `X` for the relation that holds between two Euler chains `ξ` and
`η` when their quotient `ξ / η` in `H₁(X)` is the trivial class.  The torsions of the library
are stated for the same set under the name `Topology.CWComplex.EulerStructure X`.

See more: turaev-surgery-formula-torsions-sw p.14
See more: turaev-surgery-formula-torsions-sw p.14
Convention: the space `X` carries a Mathlib CW structure on `Set.univ` with finitely many cells; the group `H₁(X)` is written additively, so the trivial class is `0`. -/
def CombinatorialEulerStructure (X : Type u) [TopologicalSpace X]
    [cw : CWComplex (Set.univ : Set X)] [fin : CWComplex.Finite (Set.univ : Set X)] : Type u :=
  Quot fun ξ η : CWComplex.EulerChain X => ξ.IsQuotient η 0

/-- The combinatorial Euler structure `[ξ]` of an Euler chain `ξ`: the class of `ξ`. -/
def CombinatorialEulerStructure.mk {X : Type u} [TopologicalSpace X]
    [cw : CWComplex (Set.univ : Set X)] [fin : CWComplex.Finite (Set.univ : Set X)]
    (ξ : CWComplex.EulerChain X) : CombinatorialEulerStructure X :=
  Quot.mk _ ξ

end Topology

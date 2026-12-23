/-
The Arf invariant of a knot as the class modulo two of its second Conway coefficient, after
Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev knot invariants, §14.2.
-/
import Canon.Knot.ConwayPolynomial

/-!
# The Arf invariant of a knot

The Conway polynomial of a knot `K` has the form `1 + c₂(K) z² + ⋯`.  The Arf invariant of `K` is
the class of the integer `c₂(K)` modulo two.

## Main definition

* `Knot.Link.arf K`: the Arf invariant of the knot `K` of `ℝ³`, an element of `ZMod 2`.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The Arf invariant of an oriented knot `K` of `ℝ³`: the residue modulo `2` of the Conway
coefficient `c₂(K)`, the coefficient of the second power of the variable in the Conway polynomial
`C(K) = 1 + c₂(K) z² + ⋯` of `K`.  It is an element of `ZMod 2`.

See more: cdm-vassiliev-book p.423
See more: cdm-vassiliev-book p.423
Convention: a knot is a parametrized knot of `ℝ³`, oriented by its parametrization; `c₂` is `Knot.Link.conwayCoefficient` at the index `2`. -/
noncomputable def arf (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : ZMod 2 :=
  (K.conwayCoefficient 2 : ZMod 2)

end Link

end Knot

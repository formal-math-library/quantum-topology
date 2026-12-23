/-
The formal Khovanov bracket of component-preserving mutants: proof.
-/
import Canon.Khovanov.Mutation.Proofs
import Canon.FurtherTheorems.KhovanovMutation.Statements

/-!
# The formal Khovanov bracket of mutant links: proof

* `FurtherTheorems.KhovanovMutation.nonempty_formalBracket_homotopyEquiv_proved`: component-preserving
  mutants have homotopy equivalent formal brackets over the field with two elements.
-/

open scoped Manifold

namespace FurtherTheorems.KhovanovMutation

open KhovanovB

/-- **The formal Khovanov bracket of mutant links**, proved.

Route: mutants have diagrams that differ by turning a disc with equal signs, so their homologies
over `𝔽₂` have equal dimensions in every bidegree (`Knot.TurnedPair.nonempty_evenHomologyEquiv`);
these dimensions determine the formal bracket of a link diagram up to homotopy equivalence
(`KhovanovB.Wehrli.nonempty_homotopyEquiv_formalBracket`).  Both steps are in
`KhovanovB.finrank_homology_eq_of_isMutant_proved`.  Departure: the source shows that turning the
tangle in the ball does not change its bracket and glues in the other tangle; here no tangle is
taken, and the bracket of the link is recovered from its homology. -/
theorem nonempty_formalBracket_homotopyEquiv_proved {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : Wehrli.IsComponentPreservingMutant L L')
    (T T' : BarNatan.OrientedTangleDiagram [])
    (hT : T.toCode.1.IsDiagramOfSphere T.toCode.2 L)
    (hT' : T'.toCode.1.IsDiagramOfSphere T'.toCode.2 L') :
    Nonempty (HomotopyEquiv (Wehrli.formalBracket T) (Wehrli.formalBracket T')) :=
  (finrank_homology_eq_of_isMutant_proved.2.2 n L L' h).1 T T' hT hT'

end FurtherTheorems.KhovanovMutation

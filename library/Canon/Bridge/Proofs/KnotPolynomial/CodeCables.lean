/-
An oriented code and its translation have the same brackets of cables.
-/
import Canon.Bridge.Proofs.Diagram.Cable
import Canon.Bridge.Proofs.KnotPolynomial.ColoredBracket

/-!
# Brackets of cables of an oriented code and of its translation

The translation `Diagram.PD.toLinkDiagram` of an oriented code has the same brackets of cables
(`LinkPoly.cableBracketsAgree_toLinkDiagram`).
-/

open LaurentPolynomial

namespace LinkPoly

open Diagram

variable (P : PD) {o : P.Orientation}

/-- Every matching of components that sends the component through a dart to the component
through its slot carries the brackets of the cables of a code to those of its translation. -/
theorem cableBracketsAgree_of_componentEquiv {k : P.Component ≃ (P.toLinkDiagram o).Component}
    (hk : ∀ d, k (P.componentOf d) = (P.toLinkDiagram o).componentOf ((P.slotDart o).symm d)) :
    CableBracketsAgree P (P.toLinkDiagram o) k := fun m => by
  rw [kauffmanBracket, P.bracketAt_cable_of_componentEquiv hk m]
  exact eval₂_T_one_eq_self _

variable (o)

/-- An oriented code and its translation have the same brackets of cables. -/
theorem cableBracketsAgree_toLinkDiagram :
    CableBracketsAgree P (P.toLinkDiagram o) (P.componentEquiv o) :=
  cableBracketsAgree_of_componentEquiv P (P.componentEquiv_componentOf_dart o)

end LinkPoly

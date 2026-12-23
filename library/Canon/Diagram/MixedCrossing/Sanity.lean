/-
Tests for mixed crossings.
-/
import Canon.Diagram.MixedCrossing
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for mixed crossings

Both crossings of the Hopf link and of two overlapping circles are mixed, no crossing of a knot
diagram is, the Whitehead link diagram has both kinds, and changing crossings keeps the notion.
-/

namespace Diagram

namespace PD

namespace MixedCrossingSanity

open Diagram.Example

/-- Both crossings of the Hopf link are mixed. -/
theorem isMixedCrossing_hopf : ∀ c, hopf.IsMixedCrossing c := by decide

/-- Both crossings of two overlapping circles are mixed. -/
theorem isMixedCrossing_hopf_crossingChange :
    ∀ c, (hopf.crossingChange (0 : Fin 2)).IsMixedCrossing c := by decide

/-- A crossing of a knot diagram is not mixed. -/
theorem not_isMixedCrossing_knots :
    (∀ c, ¬ kink.IsMixedCrossing c) ∧ ∀ c, ¬ trefoilLeft.IsMixedCrossing c := by decide

/-- The Whitehead link diagram has four mixed crossings and one crossing of a component with
itself. -/
theorem card_isMixedCrossing_whitehead :
    (Finset.univ.filter whitehead.IsMixedCrossing).card = 4 := by decide

/-- A crossing is mixed exactly when its two pairs of opposite darts lie on different
components. -/
theorem isMixedCrossing_iff (D : PD) (c : Fin D.numCrossings) :
    D.IsMixedCrossing c ↔ D.componentOf (c, 0) ≠ D.componentOf (c, 1) := by
  unfold IsMixedCrossing overComponent underComponent
  cases D.oddOver c
  · exact Iff.rfl
  · exact ne_comm

end MixedCrossingSanity

end PD

end Diagram

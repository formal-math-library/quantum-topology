/-
The doubly pointed diagrams and the paths for which the minus complex is invariant.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath

/-!
# Valid diagrams and good paths

A doubly pointed diagram is valid when it is rigid for its further point and its circles span the
windings of the surface: then periodic domains avoiding both points vanish and any two generators
are joined by a class.  Both properties are kept by moves.  A path is good when it is a path of
structures for some analytic data and every non-constant disc between generators is regular.

## Main definitions

* `FloerAnalysis.DoublyPointed.IsGood`: paths of structures with all discs regular.
-/

open scoped ENNReal
open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis.DoublyPointed

/-- A path of structures for the data all whose non-constant discs between generators are
regular in the Sobolev exponent three. -/
def IsGood (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ P.D.IsMinusRegular 3 J

end FloerAnalysis.DoublyPointed

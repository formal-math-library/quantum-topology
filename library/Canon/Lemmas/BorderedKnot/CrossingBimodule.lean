/-
The bimodules of the two crossings satisfy the laws of type DA bimodules.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.CrossingStructure

/-!
# The bimodules of the crossings are type DA bimodules

The structure equation of a positive crossing and its other laws together, and the transfer to
a negative crossing.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.positiveCrossing_isDABimodule`, `BorderedKnot.negativeCrossing_isDABimodule`.
-/

namespace BorderedKnot

variable {m k i : ℕ} {S : Finset ℕ}

/-- The bimodule of a positive crossing is a type DA bimodule. -/
theorem positiveCrossing_isDABimodule : (positiveCrossing m k S i).IsDABimodule :=
  positiveCrossing_isDABimodule_of_structure_eq positiveCrossing_structure_eq

/-- The bimodule of a negative crossing is a type DA bimodule. -/
theorem negativeCrossing_isDABimodule : (negativeCrossing m k S i).IsDABimodule :=
  negativeCrossing_isDABimodule_of_structure_eq positiveCrossing_structure_eq

end BorderedKnot

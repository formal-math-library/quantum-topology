/-
The proof that the formal quantum group is adically separated and complete.
-/
import Canon.Export.QuantumGroup.UhAdicComplete.Statements
import Canon.QuantumGroup.UhLift

/-!
# The formal quantum group is `ℏ`-adically separated and complete: the proof
-/

namespace Export

open QuantumGroup

/-- The formal quantum group is separated and complete.

Route: `U_ℏ` is the image of the ring of series over the free algebra with kernel the closure of
the ideal of the relations; `Hadic.isAdicComplete_of_surjective` gives that such a quotient is
separated (the kernel is closed) and complete (the series ring is), which is
`QuantumGroup.UhB.instIsAdicComplete`. -/
theorem isAdicComplete_uhB_proved {I : Type*} (k : Type*) [Field k] [CharZero k] (C : CartanDatum I)
    (t : PowerSeries k) :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (UhB k C t) :=
  UhB.instIsAdicComplete k C t

end Export

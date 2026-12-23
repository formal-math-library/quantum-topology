import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedClasses
import Canon.CobordismProgram.Host.Proofs.Basic

/-!
# Classes of critical points with a lower time reversed, in a host

Reversing a time before the last changes the differential of the times at a critical point and
nothing else. So it keeps every class of critical points whose condition does not read that
differential, in particular the filtration and the middles of its steps. This is shown here in the
classes of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow

open CobordismLow.Opens (fieldBord value)

open scoped ContDiff Topology Matrix

noncomputable section

open CobordismGeneral

namespace CobordismProgram.Host

variable [Host]

open CobordismGeneral.Generation

open Values (reflectTimes timeReversal timeReversalSub revIndex reversePoint reverseStructured)

variable {n : ℕ} {i : Fin (n + 1)}

/-- **Reversing a lower time on a class of a host.** -/
def reversedCritical (hi : i ≠ Fin.last n) {Q : ℕ} :
    (criticalSub Q).toDiagram ⟶ revIndex i ⋙ (criticalSub Q).toDiagram :=
  timeReversalSub i _ _ fun z hz ↦ Host.reversal hi z hz

end CobordismProgram.Host

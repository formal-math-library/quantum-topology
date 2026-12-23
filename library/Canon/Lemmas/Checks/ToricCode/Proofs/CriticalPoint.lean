/-
The critical point on the Nishimori line separates two phases.
-/
import Canon.Lemmas.Checks.ToricThreshold
import Canon.ToricCode.RandomBond.Proofs

/-!
# The critical point on the Nishimori line

The random-bond Ising model on the Nishimori line has one phase transition between `0` and `1/2`:
below its critical point the model is ordered, above it the model is not, and the toric code with
perfect syndromes recovers exactly below this point.

See more: Dennis–Kitaev–Landahl–Preskill, *Topological quantum memory*, IV.

## Main results

* `Checks.NishimoriLine.isNishimoriOrdered_iff_lt`: the two phases.
* `Checks.NishimoriLine.tendsto_optimalFailureProbability_iff_lt`: the accuracy threshold.
-/

namespace Checks.NishimoriLine

open ToricCode Filter Topology

variable {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hne : p ≠ nishimoriCriticalPoint)
include hp hne

/-- **The accuracy threshold** for perfect syndromes is the critical point: recovery succeeds in the
limit exactly below it. -/
theorem tendsto_optimalFailureProbability_iff_lt :
    Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) atTop (𝓝 0) ↔
      p < nishimoriCriticalPoint := by
  rw [← optimalThreshold_eq_nishimoriCriticalPoint_proved.2] at hne ⊢
  exact ToricThreshold.tendsto_iff_lt hp hne

/-- **The critical point separates two phases**: the model is ordered exactly below it. -/
theorem isNishimoriOrdered_iff_lt : IsNishimoriOrdered p ↔ p < nishimoriCriticalPoint :=
  (optimalThreshold_eq_nishimoriCriticalPoint_proved.1 p hp.1 hp.2).2.symm.trans
    (tendsto_optimalFailureProbability_iff_lt hp hne)

end Checks.NishimoriLine

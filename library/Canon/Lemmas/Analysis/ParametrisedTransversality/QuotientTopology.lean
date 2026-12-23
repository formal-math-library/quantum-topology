/-
Separation of open quotients.
-/
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences

/-!
# Open quotients of zero sets

An open quotient of a first countable space is Hausdorff when limits of equivalent sequences are
equivalent.

## Main results

* `ParametrisedTransversality.t2Space_of_seqClosed_fibres`
-/

open Filter Topology

namespace ParametrisedTransversality

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] {q : S → M}

/-- An open quotient is Hausdorff if limits of equivalent sequences are equivalent. -/
theorem t2Space_of_seqClosed_fibres [FirstCountableTopology S] (hq : IsOpenQuotientMap q)
    (h : ∀ (y z : ℕ → S) (y₀ z₀ : S), (∀ n, q (y n) = q (z n)) → Tendsto y atTop (𝓝 y₀) →
      Tendsto z atTop (𝓝 z₀) → q y₀ = q z₀) : T2Space M := by
  rw [t2Space_iff_of_isOpenQuotientMap hq]
  refine IsSeqClosed.isClosed fun w w₀ hw hlim => ?_
  exact h (fun n => (w n).1) (fun n => (w n).2) w₀.1 w₀.2 hw
    ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim)

end ParametrisedTransversality

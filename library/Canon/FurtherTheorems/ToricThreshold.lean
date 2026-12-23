/-
Recovery of the toric code by error chains of minimal weight.
-/
import Canon.ToricCode.NoisyMemory
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Recovery of the toric code by chains of minimal weight

The toric code is kept for `T` rounds in which bit flips, phase flips and faulty checks occur
independently, each kind at a rate of its own. From the record of the checks one reconstructs the
most probable history of errors that explains it. In the space-time lattice this is a chain with
the boundary of the record whose weight is least, an error of rate `p` counting `log ((1 - p) / p)`.

## Main definitions

* `FurtherTheorems.ToricThreshold.historyProbability`: the probability of a history of errors.
* `FurtherTheorems.ToricThreshold.IsMinimalChainRecovery`: recovery by chains of minimal weight.
* `FurtherTheorems.ToricThreshold.failureProbability`: the probability that a recovery fails.
* `FurtherTheorems.ToricThreshold.accuracyThreshold`: the accuracy threshold for storage.
-/

noncomputable section

namespace FurtherTheorems.ToricThreshold

open ToricCode Filter Topology

variable (L : ℕ) [NeZero L] {T : ℕ}

/-- The probability of a history `ω` of `T` rounds in which bit flips occur at the rate `px`, phase
flips at the rate `pz` and faulty checks at the rate `q`, all independently: `ω.1 t` gives the bit
flips and the phase flips of round `t`, `ω.2 t` the checks recorded wrongly in it.

See more: dklp-topological-quantum-memory p.16 ; dklp-topological-quantum-memory p.17
Convention: the source takes one rate for bit flips and phase flips and allows others; the product is defined for all real rates and is a probability distribution for rates in [0, 1]. -/
def historyProbability (px pz q : ℝ) (ω : NoiseHistory L T) : ℝ :=
  (∏ t, bernoulliWeight px (ω.1 t).1 * bernoulliWeight pz (ω.1 t).2) *
    ∏ t, bernoulliWeight q (ω.2 t)

/-- `D` is a **recovery by error chains of minimal weight** at the rates `px`, `pz`, `q`: for the
record of every history it selects one of the most probable histories among all those that give this
record, and its correction is the product of the errors of that history.

See more: dklp-topological-quantum-memory p.27 ; dklp-topological-quantum-memory p.28 ; dklp-topological-quantum-memory p.33
Convention: histories of one record are chains of one boundary; most probable is of least weight, an error of rate `p` counting `log((1-p)/p)`, and makes sense at rate 0; ties are broken in any way; both kinds of flips are decoded at once, which is the same as separately for rates strictly between 0 and 1; for a record of probability 0 any of its histories may be selected. -/
def IsMinimalChainRecovery (px pz q : ℝ) (D : SyndromeRecord L T → PauliError L) : Prop :=
  ∀ ω : NoiseHistory L T, ∃ ω' : NoiseHistory L T,
    syndromeHistory L ω' = syndromeHistory L ω ∧
      (∀ ω'' : NoiseHistory L T, syndromeHistory L ω'' = syndromeHistory L ω →
        historyProbability L px pz q ω'' ≤ historyProbability L px pz q ω') ∧
      D (syndromeHistory L ω) = ∑ t, ω'.1 t

open scoped Classical in
/-- The probability that the recovery `D` fails when bit flips, phase flips and faulty checks occur
at the rates `px`, `pz` and `q`: that of the histories whose accumulated error times the correction
still has a syndrome or is a logical error.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.9
Convention: every function `D` is allowed, and one that leaves a defect has failed; after the `T` rounds the checks are read once without error. -/
def failureProbability (px pz q : ℝ) (D : SyndromeRecord L T → PauliError L) : ℝ :=
  ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2
      with syndrome L ((∑ t, e t) + D (syndromeHistory L (e, f))) ≠ 0 ∨
        IsLogicalError L ((∑ t, e t) + D (syndromeHistory L (e, f))),
    historyProbability L px pz q (e, f)

/-- The **accuracy threshold** for storage in the toric code: the greatest `p₀ ≤ 1/2` such that at
every rate `p < p₀`, common to bit flips, phase flips and faulty checks, suitable decoders fail with
a probability that tends to `0` as the size `L` of the torus grows, the code being kept for `T L`
rounds.

See more: dklp-topological-quantum-memory p.19 ; dklp-topological-quantum-memory p.26 ; dklp-topological-quantum-memory p.30
Convention: the isotropic case `q = p`; a rate above 1/2 is that of the opposite event, so the threshold is sought up to 1/2; the tori of sizes n + 2 run through all L ≥ 2. -/
def accuracyThreshold (T : ℕ → ℕ) : ℝ :=
  sSup {p₀ : ℝ | p₀ ≤ 1 / 2 ∧ ∀ p : ℝ, 0 ≤ p → p < p₀ →
    ∃ D : (n : ℕ) → SyndromeRecord (n + 2) (T (n + 2)) → PauliError (n + 2),
      (∀ n, IsMemoryDecoder (n + 2) (D n)) ∧
        Tendsto (fun n => memoryFailureProbability (n + 2) p p (D n)) atTop (𝓝 0)}

end FurtherTheorems.ToricThreshold

end

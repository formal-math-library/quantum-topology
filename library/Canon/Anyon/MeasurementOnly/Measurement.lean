import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Adaptive sequences of projective measurements

States are the vectors of a complex vector space `V` with an inner product `ip`; the effect of
obtaining an outcome is a map of `V`, an orthogonal projection in all uses. An adaptive protocol
chooses the next measurement from the outcomes recorded so far.

## Main definitions

* `Anyon.postMeasurement`: the state after an outcome, normalised.
* `Anyon.AdaptiveProtocol`: a rule for the next measurement.
* `Anyon.AdaptiveProtocol.probability`, `Anyon.AdaptiveProtocol.finalState`: the probability of
  a record of outcomes and the state after it.
* `Anyon.AdaptiveProtocol.applyHistory`: the unnormalised state after a record, the composite of
  the maps of its outcomes.
* `Anyon.AdaptiveProtocol.notHaltedProbability`, `Anyon.AdaptiveProtocol.expectedSteps`.
-/

universe u₁ u₂ u₃

namespace Anyon

variable {V : Type u₁} [AddCommGroup V] [Module ℂ V]

/-- The probability `⟨v|P|v⟩` of the outcome whose projection is `P`, in the unit state `v`: the
squared length of `P v` (`Checks.Anyon.outcomeProbability_eq_norm_sq`). The number `⟨v|P|v⟩` is real
(`Checks.Anyon.ofReal_outcomeProbability`), and the outcomes of a complete measurement have
probabilities that add up to one (`Checks.Anyon.sum_outcomeProbability`).

Convention: `ip` is the inner product `⟨·|·⟩` of the space of states, conjugate-linear in its first argument. The value is read as a probability for a unit vector `v` and an orthogonal projection `P`, where it is real and equals `‖P v‖²`; its real part is taken so as to be a real number.

See more: bfn-measurement-only-topological p.1 -/
def outcomeProbability (ip : V → V → ℂ) (P : V → V) (v : V) : ℝ :=
  (ip v (P v)).re

/-- The state `P v / √⟨v|P|v⟩` after an outcome of a projective measurement of the unit state
`v`: `ip` is the inner product of the space of states and `P` the orthogonal projection of the
outcome.  It is `P v` divided by its length (`Checks.Anyon.postMeasurement_eq`).  For an outcome of
positive probability it is the only unit vector in the range of `P` whose inner product with `v` is
`√⟨v|P|v⟩` (`Checks.Anyon.postMeasurement_eq_iff`).

Convention: `ip` stands for the inner product of the Hilbert space of states and `P` for an orthogonal projection, where the value is `P v / ‖P v‖`; other functions, and `⟨v|P|v⟩ ≤ 0` (value `0`), are outside the source's domain and get the default of this same formula.

See more: bfn-measurement-only-topological p.1 -/
noncomputable def postMeasurement (ip : V → V → ℂ) (P : V → V) (v : V) : V :=
  (((Real.sqrt (outcomeProbability ip P v))⁻¹ : ℝ) : ℂ) • P v

/-- An adaptive measurement protocol with measurements `M` and outcomes `O`: from the list of
outcomes recorded so far, oldest first, it chooses the next measurement, or halts. Only the choices
before it halts matter (`Anyon.AdaptiveProtocol.probability_finalState_congr`).

See more: bfn-measurement-only-topological p.5
See more: bfn-measurement-only-topological p.1 -/
structure AdaptiveProtocol (M : Type u₂) (O : Type u₃) where
  /-- The next measurement after a record of outcomes; `none` means that the protocol halts. -/
  next : List O → Option M

namespace AdaptiveProtocol

variable {M : Type u₂} {O : Type u₃}

/-- The protocol that remains after the first outcome `o`. -/
def afterFirst (p : AdaptiveProtocol M O) (o : O) : AdaptiveProtocol M O :=
  ⟨fun h => p.next (o :: h)⟩

/-- The probability that the protocol, started in the unit state `v`, records the outcomes of the
list in this order: the product of the probabilities of the successive outcomes, each in the state
left by the ones before it (`Anyon.AdaptiveProtocol.probability_eq_prod`). A record that goes on
after the protocol has halted has probability `0`.

See more: bfn-measurement-only-topological p.1
See more: standard textbooks -/
noncomputable def probability (ip : V → V → ℂ) (act : M → O → V → V) :
    AdaptiveProtocol M O → List O → V → ℝ
  | _, [], _ => 1
  | p, o :: h, v => (p.next []).elim 0 fun m =>
      outcomeProbability ip (act m o) v *
        probability ip act (p.afterFirst o) h (postMeasurement ip (act m o) v)

/-- The normalised state after the protocol, started in `v`, has recorded the outcomes of the list.
For orthogonal projections it is their product applied to the state, divided by its norm:
`Anyon.AdaptiveProtocol.finalState_eq_inv_norm_smul`.

Convention: the value on a record of probability `0` is `0` or meaningless, and is used for the records of positive probability alone.

See more: bfn-measurement-only-topological p.5
See more: bfn-measurement-only-topological p.1 -/
noncomputable def finalState (ip : V → V → ℂ) (act : M → O → V → V) :
    AdaptiveProtocol M O → List O → V → V
  | _, [], v => v
  | p, o :: h, v => (p.next []).elim 0 fun m =>
      finalState ip act (p.afterFirst o) h (postMeasurement ip (act m o) v)

/-- The unnormalised state left by a record `o₁, …, oₙ` of outcomes, started in `v`: the
composite `act mₙ oₙ ∘ ⋯ ∘ act m₁ o₁` of their maps applied to `v`, the measurements `mᵢ` being
those that the protocol chooses and the first acting first. For linear maps it is their product
(`Anyon.AdaptiveProtocol.applyHistory_eq_prod`). For orthogonal projections and a unit state its
squared norm is `probability` (`Anyon.AdaptiveProtocol.probability_eq_norm_sq`) and, when that is
positive, its normalisation is `finalState` (`Anyon.AdaptiveProtocol.finalState_eq_inv_norm_smul`).

Convention: no renormalising factor, so the product is linear in the state (the measurement-only paper divides the same product by `A`; that state is `finalState`); `act` is any family of maps, the sources' being their orthogonal projectors `Π_c`; a record going on after halting gives `0`.

See more: bfn-measurement-only-interferometry p.22
See more: bfn-measurement-only-topological p.5
See more: standard textbooks -/
def applyHistory (act : M → O → V → V) : AdaptiveProtocol M O → List O → V → V
  | _, [], v => v
  | p, o :: h, v => (p.next []).elim 0 fun m => applyHistory act (p.afterFirst o) h (act m o v)

/-- A possible complete run from `v`: a record of positive probability at which the protocol
halts.  For orthogonal projections these are the records after which the protocol halts and whose
product of projections does not kill `v`: `Anyon.AdaptiveProtocol.haltsWith_iff_ne_zero`.  In a
forced measurement these are the strings `f₁, e₂, f₂, …, eₙ, fₙ` of positive probability in which
`fₙ` is the first vacuum outcome of the wanted pair (`Anyon.forcedMeasurement_haltsWith_iff`).

Convention: the predicate asks nothing of `ip` and `act` themselves and is read, as in the source, for an inner product and orthogonal projections, where it says that the protocol halts after the record and the product of its projections does not kill `v`.

See more: bfn-measurement-only-topological p.4 -/
def HaltsWith (ip : V → V → ℂ) (act : M → O → V → V) (p : AdaptiveProtocol M O) (h : List O)
    (v : V) : Prop :=
  p.next h = none ∧ 0 < p.probability ip act h v

/-- The probability that the protocol, started in `v`, has not halted after `n` measurements: the
sum of the probabilities of the records of length `n` at which it goes on. For forced measurement
and `2N` it is the probability that the first `N` attempts fail
(`Anyon.forcedMeasurement_notHaltedProbability_two_mul`). For the teleportation of an anyon of
dimension `d` this is at most `(1 - d⁻²)^N`
(`FurtherTheorems.ForcedMeasurement.notHaltedProbability_le`).

Convention: the index counts measurements, so the source's `Prob(f₁, …, f_N ≠ 0)`, whose attempts are every other measurement of a forced measurement, is the value at `2N`; with infinitely many records of length `n` of non-zero probability, outside the source's domain, the value is `0`.

See more: bfn-measurement-only-topological p.4 -/
noncomputable def notHaltedProbability (ip : V → V → ℂ) (act : M → O → V → V)
    (p : AdaptiveProtocol M O) (n : ℕ) (v : V) : ℝ :=
  ∑ᶠ h ∈ {h : List O | h.length = n ∧ (p.next h).isSome}, p.probability ip act h v

/-- The expected number of the measurements satisfying `counted` that are made before halting, by
default of all of them, as an extended non-negative real: the sum over `n` of the probabilities that
the measurement after `n` outcomes is made and is counted. In a forced measurement the attempts are
the counted measurements when `counted` holds of the wanted one alone, and this is the source's
average number `⟨n⟩` of attempts, the sum over `N` of the probabilities that the first `N` attempts
all fail (`FurtherTheorems.ForcedMeasurement.expectedSteps_eq`). When the protocol halts with
probability one this is the mean over the complete runs:
`Checks.MeasurementOnly.expectedSteps_eq_mean`.

Convention: infinite if the sum diverges; outside the source's domain (finitely many outcomes, non-negative probabilities) a term of negative sum counts as `0`, and a term with infinitely many counted records of non-zero probability is `0`.

See more: bfn-measurement-only-topological p.4
See more: standard textbooks -/
noncomputable def expectedSteps (ip : V → V → ℂ) (act : M → O → V → V)
    (p : AdaptiveProtocol M O) (v : V) (counted : M → Prop := fun _ => True) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal
    (∑ᶠ h ∈ {h : List O | h.length = n ∧ ∃ m ∈ p.next h, counted m}, p.probability ip act h v)

/-- The expected number of all measurements is the sum of the probabilities of not having halted. -/
theorem expectedSteps_eq_tsum (ip : V → V → ℂ) (act : M → O → V → V)
    (p : AdaptiveProtocol M O) (v : V) :
    p.expectedSteps ip act v =
      ∑' n : ℕ, ENNReal.ofReal (p.notHaltedProbability ip act n v) := by
  simp [expectedSteps, notHaltedProbability, Option.isSome_iff_exists]

/-- The protocol that makes the measurements of a fixed list in order and then halts: a sequence
of measurements that depends on no outcome. These are the protocols that halt and do not listen to
the outcomes (`Anyon.AdaptiveProtocol.exists_eq_ofList_iff`).

See more: standard textbooks -/
def ofList (s : List M) : AdaptiveProtocol M O where
  next h := s[h.length]?

end AdaptiveProtocol

end Anyon

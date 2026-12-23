/-
Adaptive protocols that agree until one of them halts.
-/
import Canon.Anyon.MeasurementOnly.Measurement

/-!
# Protocols that agree until they halt

Only the values of a protocol on the records before whose end it has not halted matter. Two
protocols that agree there give the same probabilities, halt in the same records of positive
probability and leave the same states.

## Main results

* `Anyon.AdaptiveProtocol.notHaltedProbability_congr`
* `Anyon.AdaptiveProtocol.haltsWith_congr`
-/

universe u₁ u₂ u₃

namespace Anyon.AdaptiveProtocol

variable {V : Type u₁} [AddCommGroup V] [Module ℂ V] {M : Type u₂} {O : Type u₃}
  {ip : V → V → ℂ} {act : M → O → V → V} {p q : AdaptiveProtocol M O}

/-- `p` makes the choices of `q` on every record before whose end `q` has not halted. -/
def AgreesUntilHalt (p q : AdaptiveProtocol M O) : Prop :=
  ∀ h : List O, (∀ i < h.length, q.next (h.take i) ≠ none) → p.next h = q.next h

/-- Protocols that agree until halting start alike. -/
theorem AgreesUntilHalt.next_nil (h : AgreesUntilHalt p q) : p.next [] = q.next [] :=
  h [] (by simp)

/-- Protocols that agree until halting still do so after an outcome. -/
theorem AgreesUntilHalt.afterFirst (h : AgreesUntilHalt p q) (hq : q.next [] ≠ none) (o : O) :
    AgreesUntilHalt (p.afterFirst o) (q.afterFirst o) := by
  intro l hl
  refine h (o :: l) fun i hi => ?_
  cases i with
  | zero => simpa using hq
  | succ i => simpa [AdaptiveProtocol.afterFirst] using hl i (by simpa using hi)

/-- Protocols that agree until halting give every record the same probability and final state. -/
theorem probability_finalState_congr (h : List O) (p q : AdaptiveProtocol M O) (v : V)
    (hpq : AgreesUntilHalt p q) :
    p.probability ip act h v = q.probability ip act h v ∧
      p.finalState ip act h v = q.finalState ip act h v := by
  induction h generalizing p q v with
  | nil => exact ⟨rfl, rfl⟩
  | cons o h ih =>
    simp only [probability, finalState, hpq.next_nil]
    cases hq : q.next [] with
    | none => simp
    | some m =>
      have ih := ih (p.afterFirst o) (q.afterFirst o) (postMeasurement ip (act m o) v)
        (hpq.afterFirst (by simp [hq]) o)
      simp [ih.1, ih.2]

/-- On a record of nonzero probability protocols that agree until halting take the same value. -/
theorem next_eq_of_probability_ne_zero : ∀ (h : List O) (p q : AdaptiveProtocol M O) (v : V),
    AgreesUntilHalt p q → p.probability ip act h v ≠ 0 → p.next h = q.next h
  | [], _, _, _, hpq, _ => hpq.next_nil
  | o :: h, p, q, v, hpq, hne => by
    simp only [probability] at hne
    cases hp : p.next [] with
    | none => simp [hp] at hne
    | some m =>
      simp only [hp, Option.elim_some] at hne
      exact next_eq_of_probability_ne_zero h (p.afterFirst o) (q.afterFirst o)
        (postMeasurement ip (act m o) v)
        (hpq.afterFirst (by simp [← hpq.next_nil, hp]) o) (right_ne_zero_of_mul hne)

/-- Protocols that agree until halting have the same possible complete runs. -/
theorem haltsWith_congr (hpq : AgreesUntilHalt p q) (h : List O) (v : V) :
    p.HaltsWith ip act h v ↔ q.HaltsWith ip act h v := by
  have he := (probability_finalState_congr (ip := ip) (act := act) h p q v hpq).1
  constructor <;> rintro ⟨hn, hpos⟩
  · exact ⟨(next_eq_of_probability_ne_zero h p q v hpq hpos.ne').symm.trans hn, he ▸ hpos⟩
  · exact ⟨(next_eq_of_probability_ne_zero h p q v hpq (he ▸ hpos).ne').trans hn, he.symm ▸ hpos⟩

/-- Protocols that agree until halting have the same probability of not having halted. -/
theorem notHaltedProbability_congr (hpq : AgreesUntilHalt p q) (n : ℕ) (v : V) :
    p.notHaltedProbability ip act n v = q.notHaltedProbability ip act n v := by
  refine (finsum_mem_inter_support_eq' _ _ _ fun h hh => ?_).trans
    (finsum_mem_congr rfl fun h _ => (probability_finalState_congr h p q v hpq).1)
  simp only [Set.mem_ofPred_eq, next_eq_of_probability_ne_zero h p q v hpq hh]

end Anyon.AdaptiveProtocol

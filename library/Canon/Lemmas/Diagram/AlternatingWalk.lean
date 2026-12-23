/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Walks along an alternating diagram

A diagram is alternating when somebody who travels along one of its components goes over and under
at the successive crossings in turn.

## Main results

* `Diagram.PD.isAlternating_iff_iterate`
-/

namespace Diagram.PD

variable (D : PD)

/-- **A diagram is alternating** exactly when over- and undercrossings are met in turn along its
components: somebody who starts on the strand `d` and travels along `k` arcs, straight on at the
crossings, is on the level of the start if and only if `k` is even. -/
theorem isAlternating_iff_iterate :
    D.IsAlternating ↔ ∀ (d : D.Dart) (k : ℕ),
      D.isOver ((fun e => D.opp (D.edge e))^[k] d) = D.isOver d ↔ Even k := by
  have opp (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
    rw [← Bool.not_not (D.isOver d), ← isOver_rot_eq_not, ← isOver_rot_eq_not]
    exact congrArg (fun i => D.isOver (d.1, i)) (add_assoc d.2 1 1).symm
  constructor
  · intro h d k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', opp, h, Nat.even_add_one, ← ih, Bool.not_eq_eq_eq_not]
      exact Bool.eq_not_iff
  · intro h d
    have := (h d 1).not.2 (by decide)
    rw [Function.iterate_one, opp] at this
    exact Bool.eq_not_iff.2 this

end Diagram.PD

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Time-evolution operators

The time evolution of a quantum system with Hilbert space `H` is a family of unitary operators
`Φ_t : H → H`, one for each time `t`, that composes additively in time.
-/

/-- The time-evolution operators on a complex Hilbert space `H`, the space of states of a quantum
theory: for each time `t : ℝ` a bounded linear operator `Φ_t : H → H`, the evolution operator of
time `t`, which is unitary, and such that `Φ_t ∘ Φ_t' = Φ_(t + t')` for all times `t` and `t'`.
No continuity in `t` is asked.
See more: freed-cobordism-hypothesis p.9 -/
structure TimeEvolutionOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The evolution operator `Φ_t` of time `t`. -/
  op : ℝ → H →L[ℂ] H
  /-- Each evolution operator is unitary. -/
  op_mem_unitary : ∀ t, op t ∈ unitary (H →L[ℂ] H)
  /-- Evolution operators compose additively in time. -/
  op_comp_op : ∀ t t', op t ∘L op t' = op (t + t')

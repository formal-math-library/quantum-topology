import Canon.Computability.RandomAccessMachine

namespace Computability

namespace RAM

/-- The run of `P` from `s` has stopped within `t` instructions exactly when, for some `t' < t`,
the configuration `s'` after `t'` instructions is one in which `RAM.step` gives `none`.
Catalogue: nt-def-random-access-machine. -/
theorem exec_eq_none_iff (P : List Instr) (t : ℕ) (s : State) :
    exec P t s = none ↔ ∃ t' < t, ∃ s', exec P t' s = some s' ∧ step P s' = none := by
  induction t generalizing s with
  | zero =>
    refine ⟨fun h => (Option.some_ne_none s h).elim, fun ⟨t', ht', _⟩ => ?_⟩
    exact absurd ht' (Nat.not_lt_zero t')
  | succ t ih =>
    change (step P s).bind (exec P t) = none ↔ _
    cases hs : step P s with
    | none =>
      exact ⟨fun _ => ⟨0, Nat.succ_pos t, s, rfl, hs⟩, fun _ => rfl⟩
    | some s₁ =>
      change exec P t s₁ = none ↔ _
      rw [ih s₁]
      constructor
      · rintro ⟨t', ht', s', h1, h2⟩
        refine ⟨t' + 1, Nat.succ_lt_succ ht', s', ?_, h2⟩
        change (step P s).bind (exec P t') = some s'
        rw [hs]
        exact h1
      · rintro ⟨t', ht', s', h1, h2⟩
        cases t' with
        | zero =>
          change some s = some s' at h1
          cases h1
          rw [hs] at h2
          exact absurd h2 (Option.some_ne_none s₁)
        | succ t' =>
          change (step P s).bind (exec P t') = some s' at h1
          rw [hs] at h1
          exact ⟨t', Nat.lt_of_succ_lt_succ ht', s', h1, h2⟩

end RAM

end Computability

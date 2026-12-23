import Canon.Computability.RandomAccessMachine

namespace Computability

namespace RAM

/-- Let `P` be a program and `s` a configuration. Suppose that when the instruction at `s.pc` is an
arithmetic instruction `γ ← α ? β`, the operands `α, β` have values, that of `β` not `0` for a
division, and `γ` has an address in the memory of `s`, and that when it is a branching instruction `IF α ▷ β GOTO i`, the operands `α, β`
have values. Then `RAM.step P s` is `none` exactly when `s.pc` is at or past the length of `P` or
the instruction at `s.pc` is HALT.
Catalogue: nt-def-random-access-machine. -/
theorem step_eq_none_iff_of_defined (P : List Instr) (s : State)
    (harith : ∀ op γ α β, P[s.pc]? = some (Instr.arith op γ α β) →
      (∃ x, α.eval s.mem = some x) ∧
        (∃ y, β.eval s.mem = some y ∧ (op = .div → y ≠ 0)) ∧ ∃ k, γ.addr s.mem = some k)
    (hbranch : ∀ r α β i, P[s.pc]? = some (Instr.branch r α β i) →
      (∃ x, α.eval s.mem = some x) ∧ ∃ y, β.eval s.mem = some y) :
    step P s = none ↔ P.length ≤ s.pc ∨ P[s.pc]? = some Instr.halt := by
  cases h : P[s.pc]? with
  | none =>
    have hs : step P s = none := by
      unfold step State.instr?
      rw [h]
      rfl
    exact ⟨fun _ => Or.inl (List.getElem?_eq_none_iff.mp h), fun _ => hs⟩
  | some ins =>
    have hlt : s.pc < P.length := (List.getElem?_eq_some_iff.mp h).1
    cases ins with
    | arith op γ α β =>
      obtain ⟨⟨x, hx⟩, ⟨y, hy, hy0⟩, ⟨k, hk⟩⟩ := harith op γ α β h
      have hs : step P s ≠ none := by
        unfold step State.instr?
        rw [h]
        cases op <;> simp [hx, hy, hk, ArithOp.apply] at hy0 ⊢ <;> simp [hy0]
      refine ⟨fun h' => absurd h' hs, ?_⟩
      rintro (h' | h')
      · exact absurd hlt (Nat.not_lt.mpr h')
      · cases h'
    | branch r α β i =>
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hbranch r α β i h
      have hs : step P s ≠ none := by
        unfold step State.instr?
        rw [h]
        simp [hx, hy]
      refine ⟨fun h' => absurd h' hs, ?_⟩
      rintro (h' | h')
      · exact absurd hlt (Nat.not_lt.mpr h')
      · cases h'
    | halt =>
      have hs : step P s = none := by
        unfold step State.instr?
        rw [h]
        rfl
      exact ⟨fun _ => Or.inr rfl, fun _ => hs⟩

end RAM

end Computability

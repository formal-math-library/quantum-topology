import Canon.Lemmas.Complexity.Tableau.Correct

/-!
# The digits of the number of a window

The number `Complexity.Tableau.Layout.winIdx σ S` of the window of a state `σ` and stacks `S`
has the state as its remainder by the number of states, and the contents of the top cells as
its following digits in the base `A + 1`.

* `Complexity.Tableau.Layout.idx_mod`: the remainder by the number of states.
* `Complexity.Tableau.Layout.idx_div_mod`: the digit of a top cell.
-/

namespace Complexity

namespace Tableau

namespace Layout

variable {L : Layout} {σ : ℕ} {S : ℕ → List ℕ}

/-- The remainder, by the number of states, of the place of a state and of the contents of the
first `q` top cells is the state. -/
theorem idx_mod (hσ : σ < L.nS) (q : ℕ) : L.idx σ S q % L.nS = σ := by
  induction q with
  | zero => exact Nat.mod_eq_of_lt hσ
  | succ q ih =>
    change (L.idx σ S q + L.nS * (L.A + 1) ^ q * L.digit S q) % L.nS = σ
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, ih]

/-- The digit, at the `p`-th top cell, of the place of a state and of the contents of the first
`q` top cells, `p < q`, is the content of that cell. -/
theorem idx_div_mod (hσ : σ < L.nS) (hlet : ∀ k < L.κ, ∀ a ∈ S k, a < L.A) {p : ℕ} :
    ∀ q, p < q → q ≤ L.κ * L.B → L.idx σ S q / L.levelSize p % (L.A + 1) = L.digit S p := by
  have hpos : ∀ r, 0 < L.levelSize r := fun r =>
    Nat.mul_pos (Nat.zero_lt_of_lt hσ) (Nat.pow_pos (Nat.succ_pos _))
  intro q hpq hq
  induction q with
  | zero => omega
  | succ q ih =>
    change (L.idx σ S q + L.levelSize q * L.digit S q) / L.levelSize p % (L.A + 1) = L.digit S p
    rcases Nat.lt_succ_iff_lt_or_eq.1 hpq with hlt | rfl
    · obtain ⟨d, rfl⟩ : ∃ d, q = p + (d + 1) := ⟨q - p - 1, by omega⟩
      have hls : L.levelSize (p + (d + 1)) = L.levelSize p * ((L.A + 1) * (L.A + 1) ^ d) := by
        simp only [levelSize]
        ring
      rw [hls, Nat.mul_assoc, Nat.add_mul_div_left _ _ (hpos p), Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
      exact ih hlt (by omega)
    · rw [Nat.add_mul_div_left _ _ (hpos p),
        Nat.div_eq_of_lt (idx_lt hσ hlet p (by omega)), Nat.zero_add,
        Nat.mod_eq_of_lt (digit_lt hlet (by omega))]

end Layout

end Tableau

end Complexity

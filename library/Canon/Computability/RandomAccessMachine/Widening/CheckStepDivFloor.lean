import Canon.Computability.RandomAccessMachine
import Mathlib.Data.Rat.Floor

namespace Computability

namespace RAM

theorem step_arith_div_eq_floor (P : List Instr) (s : State) (γ : Dest) (α β : Operand)
    (x y : ℤ) (k : ℕ) (hI : P[s.pc]? = some (Instr.arith .div γ α β))
    (hx : α.eval s.mem = some x) (hy : β.eval s.mem = some y) (hy0 : y ≠ 0)
    (hk : γ.addr s.mem = some k) :
    step P s = some ⟨s.pc + 1, Function.update s.mem k ⌊(x : ℚ) / y⌋⟩ := by
  have hfl : x.fdiv y = ⌊(x : ℚ) / y⌋ := by
    rcases y with (_ | n) | n
    · exact absurd rfl hy0
    · rw [Int.ofNat_eq_natCast, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
      have h := Rat.floor_intCast_div_natCast x (n + 1)
      push_cast at h ⊢
      exact h.symm
    · have hneg : x.fdiv (Int.negSucc n) = (-x) / ((n + 1 : ℕ) : ℤ) := by
        rcases x with (_ | m) | m
        · simp
        · rfl
        · rfl
      rw [hneg, Int.negSucc_eq]
      have h := Rat.floor_intCast_div_natCast (-x) (n + 1)
      push_cast at h ⊢
      rw [div_neg, ← neg_div]
      exact h.symm
  unfold step State.instr?
  rw [hI]
  simp [hx, hy, hk, hfl, ArithOp.apply, hy0]

end RAM

end Computability

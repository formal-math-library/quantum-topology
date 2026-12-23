/-
Cycles of two permutations that agree away from a set of points.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cycles avoiding a set

If two permutations agree wherever they avoid a set, and avoid it at the same points, then their
cycles that avoid the set are the same.

## Main results

* `Equiv.Perm.sameCycle_of_avoiding`.
* `Equiv.Perm.card_cycles_avoiding_eq`.
-/

namespace Equiv.Perm

variable {α : Type*} [Finite α] {f g : Perm α} {p : α → Prop}

/-- A cycle avoiding the set is a cycle of the other permutation. -/
theorem sameCycle_of_avoiding (h : ∀ x, ¬p (f x) → g x = f x) {x y : α}
    (hx : ∀ z, f.SameCycle x z → ¬p z) : g.SameCycle x y ↔ f.SameCycle x y := by
  have hpow : ∀ k : ℕ, (g ^ k) x = (f ^ k) x := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply, ih, pow_succ', mul_apply]
      refine h _ (hx _ ?_)
      exact sameCycle_apply_right.2 ⟨k, by rw [zpow_natCast]⟩
  constructor <;> intro e <;> obtain ⟨k, rfl⟩ := e.exists_nat_pow_eq
  · exact ⟨k, by rw [zpow_natCast, hpow]⟩
  · exact ⟨k, by rw [zpow_natCast, hpow]⟩

/-- There are as many cycles of `g` as of `f` that avoid the set. -/
theorem card_cycles_avoiding_eq (h : ∀ x, ¬p (f x) → g x = f x)
    (hp : ∀ x, p (g x) ↔ p (f x)) :
    Nat.card {q : Quotient (SameCycle.setoid f) //
        ∀ t : {x // p x}, q ≠ Quotient.mk _ (t : α)} =
      Nat.card {q : Quotient (SameCycle.setoid g) //
        ∀ t : {x // p x}, q ≠ Quotient.mk _ (t : α)} := by
  have h' : ∀ x, ¬p (g x) → f x = g x := fun x hx => (h x fun e => hx ((hp x).2 e)).symm
  have hout : ∀ {k : Perm α} (q : {q : Quotient (SameCycle.setoid k) //
      ∀ t : {x // p x}, q ≠ Quotient.mk _ (t : α)}) z, k.SameCycle q.1.out z → ¬p z :=
    fun {k} q z hz hpz =>
      q.2 ⟨z, hpz⟩ ((Quotient.out_eq q.1).symm.trans (Quotient.sound hz))
  refine Nat.card_congr
    ⟨fun q => ⟨Quotient.mk _ q.1.out, fun t e => hout q t.1
        ((sameCycle_of_avoiding h (hout q)).1 (Quotient.exact e)) t.2⟩,
      fun q => ⟨Quotient.mk _ q.1.out, fun t e => hout q t.1
        ((sameCycle_of_avoiding h' (hout q)).1 (Quotient.exact e)) t.2⟩,
      fun q => Subtype.ext ?_, fun q => Subtype.ext ?_⟩
  · refine (Quotient.sound (s := SameCycle.setoid f) ?_).trans (Quotient.out_eq q.1)
    exact ((sameCycle_of_avoiding h (hout q)).1
      (Quotient.mk_out (s := SameCycle.setoid g) q.1.out).symm).symm
  · refine (Quotient.sound (s := SameCycle.setoid g) ?_).trans (Quotient.out_eq q.1)
    exact ((sameCycle_of_avoiding h' (hout q)).1
      (Quotient.mk_out (s := SameCycle.setoid f) q.1.out).symm).symm

end Equiv.Perm

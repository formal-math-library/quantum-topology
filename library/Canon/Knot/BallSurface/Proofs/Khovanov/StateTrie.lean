/-
Multisets of coded generators stored by the bits of their states.
-/
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Bitwise

/-!
# Tries of coded generators

Numbers are stored at the end of the path given by the binary digits of a state, so that joining
many small collections and checking that every number occurs an even number of times costs little
in the kernel.

## Main results

* `FarFloer.HaydenSundberg.StateTrie.even_count_of_allEven`.
-/

noncomputable section

namespace FarFloer.HaydenSundberg

/-- A binary trie with a list of numbers at each node. -/
inductive StateTrie where
  /-- The trie without numbers. -/
  | empty
  /-- A node with its numbers and the tries of the two next digits. -/
  | node (terms : List ℕ) (zero one : StateTrie)

namespace StateTrie

/-- The trie with the numbers `ts` added at the state `B` of `d` digits.

The recursion is written with the recursors, as the kernel evaluates this form faster. -/
def insert (d : ℕ) : ℕ → List ℕ → StateTrie → StateTrie :=
  Nat.rec (fun _ ts => StateTrie.rec (node ts empty empty) fun a z o _ _ => node (ts ++ a) z o)
    (fun _ next B ts => StateTrie.rec
      (bif Nat.beq (Nat.mod B 2) 0 then node [] (next (Nat.div B 2) ts empty) empty
        else node [] empty (next (Nat.div B 2) ts empty))
      fun a z o _ _ => bif Nat.beq (Nat.mod B 2) 0 then node a (next (Nat.div B 2) ts z) o
        else node a z (next (Nat.div B 2) ts o)) d

/-- How often `x` is stored at the state `B` of `d` digits. -/
def count : StateTrie → ℕ → ℕ → ℕ → ℕ
  | empty, _, _, _ => 0
  | node a _ _, 0, _, x => a.count x
  | node _ z o, d + 1, B, x => if B % 2 = 0 then z.count d (B / 2) x else o.count d (B / 2) x

/-- Whether `x` occurs an odd number of times in the list. -/
def oddOccurs (x : ℕ) : List ℕ → Bool :=
  List.rec false fun y _ r => bif Nat.beq y x then !r else r

/-- Every number is stored an even number of times at every node. -/
def allEven : StateTrie → Bool :=
  StateTrie.rec true fun a _ _ zeroEven oneEven =>
    (List.rec true (fun x _ r => !oddOccurs x a && r) a : Bool) && zeroEven && oneEven

theorem count_insert : ∀ (d : ℕ) (t : StateTrie) (B B' : ℕ) (ts : List ℕ) (x : ℕ),
    B < 2 ^ d → B' < 2 ^ d →
      (t.insert d B ts).count d B' x = t.count d B' x + if B = B' then ts.count x else 0
  | 0, t, B, B', ts, x, hB, hB' => by
    simp only [pow_zero] at hB hB'
    obtain rfl : B = B' := by omega
    cases t with
    | empty => simp [insert, count]
    | node a z o => simp [insert, count, add_comm]
  | d + 1, t, B, B', ts, x, hB, hB' => by
    rw [pow_succ] at hB hB'
    have ih := fun u => count_insert d u (B / 2) (B' / 2) ts x (by omega) (by omega)
    cases t with
    | empty =>
      show (bif Nat.beq (B % 2) 0 then node [] (empty.insert d (B / 2) ts) empty
        else node [] empty (empty.insert d (B / 2) ts)).count (d + 1) B' x = _
      rcases Nat.mod_two_eq_zero_or_one B with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one B' with h' | h' <;>
        simp only [h, show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
          cond_true, cond_false, count, h', one_ne_zero, if_true, if_false, ih] <;>
        split_ifs <;> omega
    | node a z o =>
      show (bif Nat.beq (B % 2) 0 then node a (z.insert d (B / 2) ts) o
        else node a z (o.insert d (B / 2) ts)).count (d + 1) B' x = _
      rcases Nat.mod_two_eq_zero_or_one B with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one B' with h' | h' <;>
        simp only [h, show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
          cond_true, cond_false, count, h', one_ne_zero, if_true, if_false, ih] <;>
        split_ifs <;> omega

theorem oddOccurs_eq (x : ℕ) : ∀ a : List ℕ, oddOccurs x a = decide (a.count x % 2 = 1)
  | [] => rfl
  | y :: a => by
    show (bif Nat.beq y x then !oddOccurs x a else oddOccurs x a) = _
    rw [oddOccurs_eq x a]
    by_cases h : y = x
    · subst h
      simp only [show Nat.beq y y = true from Nat.beq_refl y, cond_true, List.count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (a.count y) with e | e <;> simp [Nat.add_mod, e]
    · simp [show Nat.beq y x = false from Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e),
        h]

/-- **All counts are even.** -/
theorem even_count_of_allEven : ∀ {t : StateTrie}, t.allEven = true → ∀ d B x : ℕ,
    Even (t.count d B x)
  | empty, _, d, B, x => by simp [count]
  | node a z o, h, d, B, x => by
    obtain ⟨⟨hrec, hz⟩, ho⟩ :
        ((List.rec true (fun x _ r => !oddOccurs x a && r) a : Bool) = true ∧ z.allEven = true) ∧
          o.allEven = true := by simpa only [allEven, Bool.and_eq_true] using h
    have ha : ∀ x ∈ a, a.count x % 2 = 0 := by
      have key : ∀ b : List ℕ, (List.rec true (fun x _ r => !oddOccurs x a && r) b : Bool) = true →
          ∀ x ∈ b, a.count x % 2 = 0 := by
        intro b
        induction b with
        | nil => simp
        | cons y b ih =>
          intro hb
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
          have hy := oddOccurs_eq y a ▸ hb.1
          rw [decide_eq_false_iff_not] at hy
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact ih hb.2 x hx
      exact key a hrec
    cases d with
    | zero =>
      by_cases hx : x ∈ a
      · exact Nat.even_iff.2 (ha x hx)
      · simp [count, List.count_eq_zero.2 hx]
    | succ d =>
      simp only [count]
      split_ifs
      · exact even_count_of_allEven hz d _ x
      · exact even_count_of_allEven ho d _ x

end StateTrie

end FarFloer.HaydenSundberg

end

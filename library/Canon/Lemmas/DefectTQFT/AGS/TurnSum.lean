import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Ring

/-!
# Turns of reduced words in a ribbon rose

The letters of a free group are the ends of the loops of a rose, each at a position on a line.
A reduced word turns, between two letters, to one side or the other; the sum of these turns
defines a function whose coboundary at a product depends only on the three directions at the
branch point of the product.

## Main definitions

* `DefectTQFT.turnSum`: the sum of the turns of a word.
* `DefectTQFT.rotation`: the sum of the turns of the reduced word of an element.
-/

open FreeGroup

namespace DefectTQFT

variable {α : Type*}

/-- The opposite end of a letter. -/
abbrev letterInv (x : α × Bool) : α × Bool := (x.1, !x.2)

/-- The turn between two letters: the sign of the position of the second start after the first
end. -/
def turn (pos : α × Bool → ℤ) (x y : α × Bool) : ℤ := Int.sign (pos y - pos (letterInv x))

/-- The sum of the turns of a word. -/
def turnSum (pos : α × Bool → ℤ) : List (α × Bool) → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: l => turn pos x y + turnSum pos (y :: l)

/-- The orientation of three positions. -/
def orientationSign (p q r : ℤ) : ℤ := Int.sign (q - p) + Int.sign (r - q) + Int.sign (p - r)

variable (pos : α × Bool → ℤ)

/-- The turns of two words placed one after the other. -/
theorem turnSum_append (x : α × Bool) :
    ∀ (A : List (α × Bool)) (y : α × Bool) (B : List (α × Bool)),
    turnSum pos (A ++ [x] ++ y :: B) =
      turnSum pos (A ++ [x]) + turn pos x y + turnSum pos (y :: B)
  | [], y, B => by simp [turnSum]
  | [a], y, B => by simp [turnSum, add_assoc]
  | a :: a' :: A, y, B => by
    have ih := turnSum_append x (a' :: A) y B
    simp only [List.cons_append, turnSum] at ih ⊢
    rw [ih]
    ring

/-- A word and its inverse turn oppositely. -/
theorem turnSum_invRev : ∀ L : List (α × Bool), turnSum pos (invRev L) = -turnSum pos L
  | [] => by simp [invRev, turnSum]
  | [a] => by simp [invRev, turnSum]
  | a :: b :: L => by
    have h : invRev (a :: b :: L) = invRev L ++ [letterInv b] ++ [letterInv a] := by
      simp [invRev, letterInv]
    have h' : invRev (b :: L) = invRev L ++ [letterInv b] := by simp [invRev, letterInv]
    rw [h, turnSum_append, ← h', turnSum_invRev (b :: L)]
    simp only [turnSum, turn, letterInv, Bool.not_not]
    rw [show pos (a.1, !a.2) - pos (b.1, b.2) = -(pos b - pos (a.1, !a.2)) by simp, Int.sign_neg]
    ring

section decomposition

variable [DecidableEq α]

/-- The sum of the turns of the reduced word of an element. -/
def rotation (z : FreeGroup α) : ℤ := turnSum pos z.toWord

omit [DecidableEq α] in
/-- A letter can follow another in a reduced word unless it is its opposite end. -/
theorem isReduced_pair_iff (x y : α × Bool) :
    (x.1 = y.1 → x.2 = y.2) ↔ y ≠ letterInv x := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases b <;> cases d <;> simp [letterInv, Prod.ext_iff, eq_comm]

omit [DecidableEq α] in
/-- Two reduced words with a compatible junction form a reduced word. -/
theorem isReduced_append {A B : List (α × Bool)} (hA : IsReduced A) (hB : IsReduced B)
    (h : ∀ x ∈ A.getLast?, ∀ y ∈ B.head?, y ≠ letterInv x) : IsReduced (A ++ B) :=
  List.isChain_append.2 ⟨hA, hB, fun x hx y hy => (isReduced_pair_iff x y).2 (h x hx y hy)⟩

/-- Two reduced words cancel along a common piece and leave a reduced word. -/
theorem exists_cancel (z : List (α × Bool)) : ∀ w : List (α × Bool), IsReduced z → IsReduced w →
    ∃ A B C, z = A ++ C ∧ w = invRev C ++ B ∧ reduce (z ++ w) = A ++ B := by
  induction z using List.reverseRecOn with
  | nil => exact fun w _ hw => ⟨[], w, [], rfl, by simp [invRev], by simpa using hw.reduce_eq⟩
  | append_singleton z x ih =>
    intro w hz hw
    have hz' : IsReduced z := hz.infix (List.prefix_append z [x]).isInfix
    match w, hw with
    | [], _ => exact ⟨z ++ [x], [], [], by simp, by simp [invRev], by simpa using hz.reduce_eq⟩
    | y :: w, hw =>
      by_cases hy : y = letterInv x
      · subst hy
        obtain ⟨A, B, C, hzA, hwB, hr⟩ :=
          ih w hz' (hw.infix (List.suffix_cons (letterInv x) w).isInfix)
        refine ⟨A, B, C ++ [x], by simp [hzA], by simp [invRev, hwB, letterInv], ?_⟩
        rw [← hr]
        refine reduce.Step.eq ?_
        have := @Red.Step.not α z w x.1 x.2
        simpa [letterInv] using this
      · refine ⟨z ++ [x], y :: w, [], by simp, by simp [invRev], ?_⟩
        refine (isReduced_append hz hw fun a ha b hb => ?_).reduce_eq
        obtain rfl : x = a := by simpa using ha
        obtain rfl : y = b := by simpa using hb
        exact hy

/-- The reduced word of a product, cancelled along a common piece. -/
theorem exists_cancel_toWord (z w : FreeGroup α) :
    ∃ A B C, z.toWord = A ++ C ∧ w.toWord = invRev C ++ B ∧ (z * w).toWord = A ++ B := by
  obtain ⟨A, B, C, h₁, h₂, h₃⟩ := exists_cancel z.toWord w.toWord isReduced_toWord isReduced_toWord
  exact ⟨A, B, C, h₁, h₂, by rw [toWord_mul, h₃]⟩

/-- The change of the sum of turns by one letter depends on the last two letters only. -/
theorem rotation_mul_letter_sub {z z' : FreeGroup α} {P P' : List (α × Bool)} {p q : α × Bool}
    (hz : z.toWord = P ++ [p, q]) (hz' : z'.toWord = P' ++ [p, q]) (x : α × Bool) :
    rotation pos (z * mk [x]) - rotation pos z = rotation pos (z' * mk [x]) - rotation pos z' := by
  suffices h : ∀ (z : FreeGroup α) (P : List (α × Bool)), z.toWord = P ++ [p, q] →
      rotation pos (z * mk [x]) - rotation pos z =
        if x = letterInv q then -turn pos p q else turn pos q x by
    rw [h z P hz, h z' P' hz']
  intro z P hz
  have hx : (mk [x]).toWord = [x] := by simp [toWord_mk, IsReduced.reduce_eq (L := [x]) (by simp)]
  have hr : IsReduced (P ++ [p, q]) := hz ▸ isReduced_toWord
  have hsplit : P ++ [p, q] = P ++ [p] ++ [q] := by simp
  split_ifs with hxq
  · subst hxq
    have e : (z * mk [letterInv q]).toWord = P ++ [p] := by
      rw [toWord_mul, hx, hz, hsplit]
      have := @Red.Step.not α (P ++ [p]) [] q.1 q.2
      rw [reduce.Step.eq (L₂ := P ++ [p]) (by simpa [letterInv] using this)]
      exact (hr.infix (hsplit ▸ (List.prefix_append (P ++ [p]) [q]).isInfix)).reduce_eq
    rw [rotation, rotation, e, hz, hsplit, turnSum_append]
    simp [turnSum]
  · have e : (z * mk [x]).toWord = P ++ [p, q] ++ [x] := by
      rw [toWord_mul, hx, hz]
      refine (isReduced_append hr (by simp) fun a ha b hb => ?_).reduce_eq
      obtain rfl : q = a := by simpa using ha
      obtain rfl : x = b := by simpa using hb
      exact hxq
    rw [rotation, rotation, e, hz, show P ++ [p, q] ++ [x] = P ++ [p] ++ [q] ++ [x] by simp,
      hsplit, turnSum_append]
    simp [turnSum]

end decomposition

end DefectTQFT

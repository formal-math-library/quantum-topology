/-
Tests of many cases that the kernel runs through quickly.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

/-!
# Fast decisions

A table of numbers is often checked by `decide +kernel`.  With the usual instances the kernel needs
half a millisecond for each number in `∀ k < n, p k`, since it works out proofs and types with every
step.  The instances of this file give it nothing but numbers and Boolean values to calculate, which
takes a twentieth of the time.

Functions that are defined by recursion on a list are slow for the same reason.  Some of them are
defined once more here, so that a long calculation can use them.

## Main definitions

* `RefinedNotions.FastDecide`: a proposition with a Boolean value that is calculated quickly.
* `RefinedNotions.FastDecide.withValue`: a number is calculated before it is used.

## Main theorem

* `RefinedNotions.FastDecide.holds`: a proposition holds if its value is `true`.
-/

namespace RefinedNotions

/-- A proposition has a Boolean value that the kernel calculates quickly. -/
class FastDecide (p : Prop) where
  /-- The value. -/
  value : Bool
  /-- The value tells whether the proposition holds. -/
  value_iff : value = true ↔ p

namespace FastDecide

variable {α : Type*} {p q : Prop} {n a b : ℕ}

/-- A proposition holds if its value is `true`. -/
theorem holds [FastDecide p] (h : value p = true) : p := value_iff.1 h

/-- Whether `f` is true for all numbers less than `n`. -/
def allBelow (n : ℕ) (f : ℕ → Bool) : Bool := n.rec true fun k r => (f k).rec false r

/-- Whether `f` is true for a number less than `n`. -/
def anyBelow (n : ℕ) (f : ℕ → Bool) : Bool := n.rec false fun k r => (f k).rec r true

/-- Whether `f` is true for all members of a list. -/
def allOf (l : List α) (f : α → Bool) : Bool := l.rec true fun a _ r => (f a).rec false r

/-- Whether `f` is true for a member of a list. -/
def anyOf (l : List α) (f : α → Bool) : Bool := l.rec false fun a _ r => (f a).rec r true

/-- Whether the binary digit with the number `b` of `a` is `1`. -/
def hasDigit (a b : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight a b) 1) 1

/-- Whether two lists are equal, if `e` says whether two members are. -/
def eqList (e : α → α → Bool) (l : List α) : List α → Bool :=
  l.rec (fun l' => l'.rec true fun _ _ _ => false) fun a _ r l' => l'.rec false fun b t _ =>
    (e a b).rec false (r t)

theorem allBelow_iff {f : ℕ → Bool} : allBelow n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    change (Bool.rec false (allBelow n f) (f n) : Bool) = true ↔ _
    cases f n <;> simp

theorem anyBelow_iff {f : ℕ → Bool} : anyBelow n f = true ↔ ∃ k, k < n ∧ f k = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    rw [Nat.exists_lt_succ_right, ← ih]
    change (Bool.rec (anyBelow n f) true (f n) : Bool) = true ↔ _
    cases f n <;> simp

theorem allOf_iff {f : α → Bool} {l : List α} : allOf l f = true ↔ ∀ a, a ∈ l → f a = true := by
  induction l with
  | nil => simp [allOf]
  | cons a l ih =>
    rw [List.forall_mem_cons, ← ih]
    change (Bool.rec false (allOf l f) (f a) : Bool) = true ↔ _
    cases f a <;> simp

theorem anyOf_iff {f : α → Bool} {l : List α} : anyOf l f = true ↔ ∃ a, a ∈ l ∧ f a = true := by
  induction l with
  | nil => simp [anyOf]
  | cons a l ih =>
    rw [List.exists_mem_cons_iff, ← ih]
    change (Bool.rec (anyOf l f) true (f a) : Bool) = true ↔ _
    cases f a <;> simp

theorem eqList_iff {e : α → α → Bool} (he : ∀ a b, e a b = true ↔ a = b) {l l' : List α} :
    eqList e l l' = true ↔ l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [eqList]
  | cons a l ih =>
    cases l' with
    | nil => simp [eqList]
    | cons b t =>
      rw [List.cons.injEq, ← ih, ← he]
      change (Bool.rec false (eqList e l t) (e a b) : Bool) = true ↔ _
      cases e a b <;> simp

theorem hasDigit_eq : hasDigit a b = a.testBit b := by
  rw [Bool.eq_iff_iff, hasDigit, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
    ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]
  rfl

/-- `f n`, where `n` is calculated first. -/
def withValue {β : Type*} (n : ℕ) (f : ℕ → β) : β := n.rec (f 0) fun k _ => f (Nat.succ k)

/-- The number of members of a list. -/
def length (l : List α) : ℕ := l.rec 0 fun _ _ r => Nat.succ r

/-- The sum of the members of a list. -/
def sum (l : List ℕ) : ℕ := l.rec 0 fun a _ r => Nat.add a r

/-- The list `l` without its first `n` members. -/
def drop (n : ℕ) : List α → List α := n.rec (fun l => l) fun _ f l => l.rec [] fun _ t _ => f t

/-- The first `n` members of the list `l`. -/
def take (n : ℕ) : List α → List α :=
  n.rec (fun _ => []) fun _ f l => l.rec [] fun x t _ => x :: f t

/-- The members of the list `l`, followed by those of `l'`. -/
def append (l l' : List α) : List α := l.rec l' fun x _ r => x :: r

/-- The member of the list `l` with the number `n`, or `z` if the list is too short. -/
def get (z : α) (l : List α) : ℕ → α := l.rec (fun _ => z) fun x _ f n => n.rec x fun k _ => f k

/-- The list `l` without its member with the number `n`. -/
def erase (l : List α) : ℕ → List α :=
  l.rec (fun _ => []) fun x t f n => n.rec t fun k _ => x :: f k

theorem withValue_eq {β : Type*} (f : ℕ → β) : withValue n f = f n := by
  cases n <;> rfl

theorem length_eq (l : List α) : length l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (· + 1) ih

theorem sum_eq (l : List ℕ) : sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (congrArg (x + ·) ih).trans List.sum_cons.symm

theorem drop_eq (l : List α) : drop n l = l.drop n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l => exact ih l

theorem take_eq (l : List α) : take n l = l.take n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l => exact congrArg (x :: ·) (ih l)

theorem append_eq (l l' : List α) : append l l' = l ++ l' := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (x :: ·) ih

theorem get_eq (z : α) (l : List α) : get z l n = l.getD n z := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih

theorem erase_eq (l : List α) : erase l n = l.eraseIdx n := by
  induction l generalizing n with
  | nil => rfl
  | cons x l ih =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg (x :: ·) ih

section Instances

variable [FastDecide p] [FastDecide q] {r : ℕ → Prop} [∀ k, FastDecide (r k)] {s : α → Prop}
  [∀ a, FastDecide (s a)] {l : List α} {t t' : List ℕ} {c : α} [∀ a, FastDecide (c = a)]
  {u : Bool → Prop} [∀ b, FastDecide (u b)] {b' : Bool}

instance (priority := low) [Decidable p] : FastDecide p := ⟨decide p, decide_eq_true_iff⟩

instance : FastDecide (b' = true) := ⟨b', Iff.rfl⟩

instance : FastDecide (p ∧ q) :=
  ⟨(value p).rec false (value q), .trans (by cases value p <;> simp) (value_iff.and value_iff)⟩

instance : FastDecide (p ∨ q) :=
  ⟨(value p).rec (value q) true, .trans (by cases value p <;> simp) (value_iff.or value_iff)⟩

instance : FastDecide (p → q) :=
  ⟨(value p).rec true (value q), .trans (by cases value p <;> simp)
    (imp_congr value_iff value_iff)⟩

instance : FastDecide (a ≤ b) := ⟨Nat.ble a b, Iff.of_eq Nat.ble_eq⟩

instance : FastDecide (a < b) := ⟨Nat.ble (Nat.succ a) b, Iff.of_eq Nat.ble_eq⟩

instance : FastDecide (a = b) := ⟨Nat.beq a b, Iff.of_eq Nat.beq_eq⟩

instance : FastDecide (a.testBit b = true) := ⟨hasDigit a b, by rw [hasDigit_eq]⟩

instance : FastDecide (t = t') :=
  ⟨eqList Nat.beq t t', eqList_iff fun _ _ => Iff.of_eq Nat.beq_eq⟩

instance : FastDecide (c ∈ l) := ⟨anyOf l fun a => value (c = a), by simp [anyOf_iff, value_iff]⟩

instance : FastDecide (∀ k, k < n → r k) :=
  ⟨allBelow n fun k => value (r k), by simp [allBelow_iff, value_iff]⟩

instance : FastDecide (∃ k, k < n ∧ r k) :=
  ⟨anyBelow n fun k => value (r k), by simp [anyBelow_iff, value_iff]⟩

instance : FastDecide (∀ a, a ∈ l → s a) :=
  ⟨allOf l fun a => value (s a), by simp [allOf_iff, value_iff]⟩

instance : FastDecide (∃ a, a ∈ l ∧ s a) :=
  ⟨anyOf l fun a => value (s a), by simp [anyOf_iff, value_iff]⟩

instance : FastDecide (∀ b, u b) :=
  ⟨(value (u false)).rec false (value (u true)), .trans (by cases value (u false) <;> simp)
    ((value_iff.and value_iff).trans Bool.forall_bool.symm)⟩

end Instances

end FastDecide

end RefinedNotions

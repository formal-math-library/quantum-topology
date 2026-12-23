/-
Lanes for rings of odd characteristic.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Lanes for rings of odd characteristic

If `2 ^ w = 1` in a ring, each multiple of one is a number with `w` binary digits, and the carry of
a sum is added to its lowest digit.  The digits are kept in `w` columns, one number for each digit.

* `RefinedNotions.Lanes.odd`: the lanes of a ring with `2 ^ w = 1` and `x ^ 2 = -1`.
* `RefinedNotions.Lanes.reads_odd`: these are the operations of the ring.
-/

namespace RefinedNotions.Lanes

/-- The number with the binary digits in the lane `j` of the first `w` columns. -/
def value : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | w + 1, l, j => ((l.headD 0).testBit j).toNat + 2 * value w l.tail j

/-- The value of `f` at the first number of a list and the rest of the list. -/
def uncons {R : Type} (l : List ℕ) (f : ℕ → List ℕ → R) : R := l.rec (f 0 []) fun a l _ => f a l

/-- The carry of the sum of two numbers with `w` digits and a carry. -/
def carry (w : ℕ) : List ℕ → List ℕ → ℕ → ℕ :=
  w.rec (fun _ _ c => c) fun _ f l l' c => uncons l fun a l => uncons l' fun b l' =>
    f l l' (Nat.lor (Nat.land a b) (Nat.land c (Nat.xor a b)))

/-- The digits of the sum of two numbers with `w` digits and a carry. -/
def sumDigits (w : ℕ) : List ℕ → List ℕ → ℕ → List ℕ :=
  w.rec (fun _ _ _ => []) fun _ f l l' c => uncons l fun a l => uncons l' fun b l' =>
    (Nat.xor (Nat.xor a b) c) :: f l l' (Nat.lor (Nat.land a b) (Nat.land c (Nat.xor a b)))

/-- The sum of two numbers with `w` digits, where `2 ^ w` is one. -/
def sumColumns (w : ℕ) (l l' : List ℕ) : List ℕ := sumDigits w l l' (carry w l l' 0)

/-- A function of the digits of two numbers with `w` digits. -/
def zipColumns (f : ℕ → ℕ → ℕ) (w : ℕ) : List ℕ → List ℕ → List ℕ :=
  w.rec (fun _ _ => []) fun _ g l l' => uncons l fun a l => uncons l' fun b l' => f a b :: g l l'

/-- The opposite digits in all lanes. -/
def flip (N w : ℕ) (l : List ℕ) : List ℕ :=
  zipColumns (fun a _ => Nat.xor a (Nat.sub (Nat.shiftLeft 1 N) 1)) w l []

/-- The lanes of a ring with `2 ^ w = 1` and `x ^ 2 = -1`. -/
def odd (N w : ℕ) : Lanes (List ℕ × List ℕ) where
  width := N
  zero := ([], [])
  add a b := (sumColumns w a.1 b.1, sumColumns w a.2 b.2)
  neg a := (flip N w a.1, flip N w a.2)
  times a := (flip N w a.2, a.1)
  select m a b :=
    let f := fun a b => Nat.xor b (Nat.land m (Nat.xor a b))
    (zipColumns f w a.1 b.1, zipColumns f w a.2 b.2)

/-- The digits of a sum. -/
theorem value_sumDigits (j : ℕ) : ∀ (w : ℕ) (l l' : List ℕ) (c : ℕ),
    value w (sumDigits w l l' c) j + 2 ^ w * ((carry w l l' c).testBit j).toNat =
      value w l j + value w l' j + (c.testBit j).toNat
  | 0, l, l', c => by simp [value, carry]
  | w + 1, l, l', c => by
    have ih := value_sumDigits j w l.tail l'.tail
      (l.headD 0 &&& l'.headD 0 ||| c &&& (l.headD 0 ^^^ l'.headD 0))
    have h1 : sumDigits (w + 1) l l' c = (l.headD 0 ^^^ l'.headD 0 ^^^ c) :: sumDigits w l.tail
        l'.tail (l.headD 0 &&& l'.headD 0 ||| c &&& (l.headD 0 ^^^ l'.headD 0)) := by
      cases l <;> cases l' <;> rfl
    have h2 : carry (w + 1) l l' c = carry w l.tail l'.tail
        (l.headD 0 &&& l'.headD 0 ||| c &&& (l.headD 0 ^^^ l'.headD 0)) := by
      cases l <;> cases l' <;> rfl
    simp only [value, h1, h2, List.headD_cons, List.tail_cons, Nat.testBit_xor, Nat.testBit_or,
      Nat.testBit_and] at ih ⊢
    have : ∀ a b c : Bool, (a ^^ b ^^ c).toNat + 2 * (a && b || c && (a ^^ b)).toNat =
      a.toNat + b.toNat + c.toNat := by decide
    have := this ((l.headD 0).testBit j) ((l'.headD 0).testBit j) (c.testBit j)
    rw [pow_succ, mul_comm (2 ^ w) 2, mul_assoc]
    omega

/-- A number with `w` digits. -/
theorem value_lt (j : ℕ) : ∀ (w : ℕ) (l : List ℕ), value w l j < 2 ^ w
  | 0, _ => by simp [value]
  | w + 1, l => by
    have := value_lt j w l.tail
    have := ((l.headD 0).testBit j).toNat_lt
    rw [value, pow_succ]
    omega

/-- The carry that comes round is the right one. -/
theorem value_sumColumns (w : ℕ) (l l' : List ℕ) (j : ℕ) : ∃ c : ℕ,
    value w (sumColumns w l l') j + 2 ^ w * c = value w l j + value w l' j + c := by
  have h1 := value_sumDigits j w l l' 0
  have h2 := value_sumDigits j w l l' (carry w l l' 0)
  have h3 := value_lt j w (sumDigits w l l' 0)
  have h4 := value_lt j w (sumDigits w l l' (carry w l l' 0))
  rw [← sumColumns] at h2 h4
  rw [Nat.zero_testBit, Bool.toNat_false, add_zero] at h1
  refine ⟨((carry w l l' 0).testBit j).toNat, ?_⟩
  generalize (carry w l l' 0).testBit j = c at h1 h2 ⊢
  generalize (carry w l l' (carry w l l' 0)).testBit j = c' at h2
  cases c <;> cases c' <;>
    simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, add_zero] at h1 h2 ⊢ <;> omega

/-- The digits of a function of two numbers. -/
theorem zipColumns_succ (f : ℕ → ℕ → ℕ) (w : ℕ) (l l' : List ℕ) : zipColumns f (w + 1) l l' =
    f (l.headD 0) (l'.headD 0) :: zipColumns f w l.tail l'.tail := by
  cases l <;> cases l' <;> rfl

/-- The digits are changed into their opposites. -/
theorem value_flip {N j : ℕ} (hj : j < N) : ∀ (w : ℕ) (l : List ℕ),
    value w (flip N w l) j + value w l j + 1 = 2 ^ w
  | 0, _ => rfl
  | w + 1, l => by
    have ih := value_flip hj w l.tail
    have hbit : (Nat.xor (l.headD 0) (Nat.sub (Nat.shiftLeft 1 N) 1)).testBit j =
        ((l.headD 0).testBit j ^^ true) := by
      change (l.headD 0 ^^^ (1 <<< N - 1)).testBit j = _
      rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    have h : ∀ b : Bool, (b ^^ true).toNat + b.toNat = 1 := by decide
    have := h ((l.headD 0).testBit j)
    rw [value, flip, zipColumns_succ, List.headD_cons, List.tail_cons, List.tail_nil, ← flip, value,
      hbit, pow_succ]
    omega

/-- The digits are selected by a mask. -/
theorem value_select {m j : ℕ} : ∀ (w : ℕ) (l l' : List ℕ),
    value w (zipColumns (fun a b => Nat.xor b (Nat.land m (Nat.xor a b))) w l l') j =
      if m.testBit j then value w l j else value w l' j
  | 0, _, _ => by simp [value]
  | w + 1, l, l' => by
    have h : ∀ a b : ℕ, (Nat.xor b (Nat.land m (Nat.xor a b))).testBit j =
        if m.testBit j then a.testBit j else b.testBit j := fun a b => by
      change (b ^^^ (m &&& (a ^^^ b))).testBit j = _
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
      cases m.testBit j <;> cases a.testBit j <;> cases b.testBit j <;> rfl
    rw [value, zipColumns_succ, List.headD_cons, List.tail_cons, value_select, value, value, h]
    split_ifs <;> rfl

variable {S : Type*} [CommRing S] {x : S}

/-- These are the operations of the ring. -/
theorem reads_odd {N w : ℕ} (h2 : (2 : S) ^ w = 1) (hx : x ^ 2 = -1) :
    (odd N w).Reads x fun a j => (value w a.1 j : S) + x * value w a.2 j := by
  have hadd : ∀ l l' j, (value w (sumColumns w l l') j : S) = value w l j + value w l' j := by
    intro l l' j
    obtain ⟨c, hc⟩ := value_sumColumns w l l' j
    have := congrArg (Nat.cast (R := S)) hc
    push_cast at this
    rw [h2, one_mul] at this
    exact add_right_cancel this
  have h0 : ∀ w j, value w [] j = 0 := fun w j => by
    induction w with
    | zero => rfl
    | succ w ih => simp [value, ih]
  have hflip : ∀ l, ∀ j < N, (value w (flip N w l) j : S) = -value w l j := fun l j hj => by
    have := congrArg (Nat.cast (R := S)) (value_flip hj w l)
    push_cast at this
    rw [h2] at this
    linear_combination this
  refine ⟨fun j _ => by simp [odd, h0], fun a b j _ => ?_, fun a j hj => ?_, fun a j hj => ?_,
    fun m a b j _ => ?_⟩
  · simp only [odd, hadd]
    ring
  · simp only [odd, hflip _ j hj]
    ring
  · simp only [odd, hflip _ j hj]
    linear_combination (-(value w a.2 j : S)) * hx
  · simp only [odd, value_select]
    split_ifs <;> rfl

end RefinedNotions.Lanes

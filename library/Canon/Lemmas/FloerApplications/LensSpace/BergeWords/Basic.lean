/-
Rotation words of surgeries on simple knots in lens spaces.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Order.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation words

A simple knot in the lens space `L(p, q)` is fixed by a number `h` of steps; the window is
`a ≡ q h`.  The exterior of the knot with one tunnel has a free fundamental group on two letters
`X`, `Y`, and an integral surgery kills two words: the product over `i < p` of the letter `X` if
`i q mod p < a` and `Y` otherwise, and the part of it with `1 ≤ i < h` followed by one letter.

## Main definitions

* `FarFloer.BergeWords.segment`: the product of the letters over an interval.
* `FarFloer.BergeWords.hit`: the rotation sequence.
* `FarFloer.BergeWords.KillsBoth`: the two words generate everything.

## Main results

* `FarFloer.BergeWords.map_segment`: homomorphisms commute with the products of letters.
* `FarFloer.BergeWords.segment_rotate`: a rotated sequence gives a conjugate word.
-/

namespace FarFloer.BergeWords

variable {G : Type*} [Group G]

/-- The letter `X` for `true` and `Y` for `false`. -/
def letter (X Y : G) (b : Bool) : G := bif b then X else Y

/-- The product of the letters of the sequence `e` at the `n` places from `s` on. -/
def segment (X Y : G) (e : ℕ → Bool) (s n : ℕ) : G :=
  ((List.range' s n).map fun i => letter X Y (e i)).prod

/-- The rotation sequence: whether `i q mod p` is below the window `a`. -/
def hit (p q a i : ℕ) : Bool := decide (i * q % p < a)

/-- In every group, if the word of the lens space and the word of the surgery slope with last
letter `m` are trivial, so are both letters. -/
def KillsBoth (p q h a : ℕ) (m : Bool) : Prop :=
  ∀ (G : Type) [Group G] (X Y : G), segment X Y (hit p q a) 0 p = 1 →
    segment X Y (hit p q a) 1 (h - 1) * letter X Y m = 1 → X = 1 ∧ Y = 1

/-- A homomorphism commutes with the products of letters. -/
theorem map_segment {H : Type*} [Group H] (f : G →* H) (X Y : G) (e : ℕ → Bool) (s n : ℕ) :
    f (segment X Y e s n) = segment (f X) (f Y) e s n := by
  simp only [segment, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show f (letter X Y (e i)) = letter (f X) (f Y) (e i)
  cases e i <;> rfl

variable {X Y : G} {e f : ℕ → Bool} {s n : ℕ}

/-- The empty segment. -/
@[simp]
theorem segment_zero : segment X Y e s 0 = 1 := rfl

/-- The first letter of a segment. -/
theorem segment_succ : segment X Y e s (n + 1) = letter X Y (e s) * segment X Y e (s + 1) n := by
  simp [segment, List.range'_succ]

/-- A segment of one letter. -/
@[simp]
theorem segment_one : segment X Y e s 1 = letter X Y (e s) := by
  simp [segment]

/-- Adjacent segments multiply. -/
theorem segment_add (m n : ℕ) :
    segment X Y e s (m + n) = segment X Y e s m * segment X Y e (s + m) n := by
  simp only [segment]
  rw [← List.prod_append, ← List.map_append, List.range'_append_1]

/-- The last letter of a segment. -/
theorem segment_succ_right :
    segment X Y e s (n + 1) = segment X Y e s n * letter X Y (e (s + n)) := by
  rw [segment_add, segment_one]

/-- A segment depends on the places of it alone. -/
theorem segment_congr {t : ℕ} (h : ∀ i < n, e (s + i) = f (t + i)) :
    segment X Y e s n = segment X Y f t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [segment_succ, segment_succ, show e s = f t from h 0 n.succ_pos,
      ih (t := t + 1) fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)]

/-- Exchanging the letters. -/
theorem segment_not : segment X Y (fun i => !e i) s n = segment Y X e s n := by
  simp only [segment]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases e i <;> rfl

/-- A segment without hits. -/
theorem segment_eq_pow (h : ∀ i < n, e (s + i) = false) : segment X Y e s n = Y ^ n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [segment_succ, ih fun i hi => ?_, pow_succ', show e s = false from h 0 n.succ_pos]
    · rfl
    · simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)

/-- A block: a gap of `g` misses and then a hit. -/
theorem segment_eq_pow_mul {g : ℕ} (h : ∀ i < g, e (s + i) = false) (h' : e (s + g) = true) :
    segment X Y e s (g + 1) = Y ^ g * X := by
  rw [segment_succ_right, segment_eq_pow h, h']
  rfl

/-- Repeated segments. -/
theorem segment_mul_eq_pow (d : ℕ) {w : G} :
    ∀ {n : ℕ}, (∀ i < n, segment X Y e (s + i * d) d = w) → segment X Y e s (n * d) = w ^ n
  | 0, _ => by simp
  | n + 1, h => by
    rw [Nat.succ_mul, segment_add, segment_mul_eq_pow d fun i hi => h i (by omega),
      h n (by omega), pow_succ]

/-- A sequence rotated by `c` gives a conjugate of the word of a full period. -/
theorem segment_rotate {p c : ℕ} (hc : c ≤ p) (h : ∀ i < p, f i = e ((i + c) % p))
    (he : segment X Y f 0 p = 1) : segment X Y e 0 p = 1 := by
  have h2 : segment X Y f 0 (p - c) = segment X Y e c (p - c) := segment_congr fun i hi => by
    rw [Nat.zero_add, h i (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have h3 : segment X Y f (p - c) c = segment X Y e 0 c := segment_congr fun i hi => by
    rw [Nat.zero_add, h _ (by omega), show p - c + i + c = i + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [show p = p - c + c by omega, segment_add, Nat.zero_add, h2, h3] at he
  rw [show p = c + (p - c) by omega, segment_add, Nat.zero_add]
  exact mul_eq_one_comm.1 he

/-- Changing the letter at one place. -/
theorem segment_eq_of_eq_off {n : ℕ} (h : ∀ i < n, e (s + i) = f (s + i)) :
    segment X Y e s (n + 1) =
      segment X Y f s (n + 1) * (letter X Y (f (s + n)))⁻¹ * letter X Y (e (s + n)) := by
  rw [segment_succ_right, segment_succ_right, segment_congr h]
  group

/-- Two letters are trivial if two relations between their powers have determinant `-1`. -/
theorem eq_one_of_zpow_mul_eq_one {a b c d : ℤ} (hdet : a * d - b * c = -1)
    (h1 : X ^ a * Y ^ b = 1) (h2 : X ^ c * Y ^ d = 1) : X = 1 ∧ Y = 1 := by
  have e1 : X ^ a = (Y ^ b)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have e2 : X ^ c = (Y ^ d)⁻¹ := eq_inv_of_mul_eq_one_left h2
  have f1 : Y ^ b = (X ^ a)⁻¹ := by rw [e1, inv_inv]
  have f2 : Y ^ d = (X ^ c)⁻¹ := by rw [e2, inv_inv]
  constructor
  · have : X ^ (a * d - b * c) = 1 := by
      rw [zpow_sub, mul_comm b c, zpow_mul, zpow_mul, e1, e2, inv_zpow, inv_zpow, inv_inv,
        ← zpow_mul, ← zpow_mul, mul_comm b d, inv_mul_cancel]
    rwa [hdet, zpow_neg_one, inv_eq_one] at this
  · have : Y ^ (a * d - b * c) = 1 := by
      rw [zpow_sub, mul_comm a d, zpow_mul, zpow_mul, f1, f2, inv_zpow, inv_zpow, inv_inv,
        ← zpow_mul, ← zpow_mul, mul_comm c a, inv_mul_cancel]
    rwa [hdet, zpow_neg_one, inv_eq_one] at this

end FarFloer.BergeWords

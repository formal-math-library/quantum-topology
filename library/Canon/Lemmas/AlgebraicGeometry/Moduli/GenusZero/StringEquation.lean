/-
The multinomial numbers of genus zero and the identities that follow from their string equation.
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Multiset.Antidiagonal
import Mathlib.Data.Multiset.Lattice
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Multinomial numbers of genus zero

For a multiset `d` of exponents with `∑ d + 3 = |d|` the number `(|d| - 3)! / ∏ d!` satisfies the
string equation.  The string equation alone gives two quadratic identities: the Virasoro
constraint at any exponent and the vanishing of Mumford's expression for an odd Chern character
of the Hodge bundle.  Both are proved by induction on the number of points, removing a zero.

## Main results

* `GromovWitten.GenusZero.multinomial_zero_cons`: the string equation.
* `GromovWitten.GenusZero.virasoro_multinomial`: the Virasoro constraint.
* `GromovWitten.GenusZero.mumford_multinomial`: Mumford's expression vanishes.
-/

open Finset

namespace GromovWitten.GenusZero

/-! ### Sums over a chosen element of a multiset -/

/-- The sum of `h x r` over the elements `x` of a multiset with the rest `r`. -/
def pickSum (h : ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) : ℚ :=
  (s.map fun j => h j (s.erase j)).sum

/-- The chosen element of a multiset with a new element is the new one or an old one. -/
theorem pickSum_cons (h : ℕ → Multiset ℕ → ℚ) (x : ℕ) (s : Multiset ℕ) :
    pickSum h (x ::ₘ s) = h x s + pickSum (fun j r => h j (x ::ₘ r)) s := by
  simp only [pickSum, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
  congr 2
  exact Multiset.map_congr rfl fun j hj => by rw [Multiset.erase_cons_tail_of_mem hj]

/-- The sum over a chosen element of the empty multiset is zero. -/
@[simp] theorem pickSum_zero (h : ℕ → Multiset ℕ → ℚ) : pickSum h 0 = 0 := rfl

/-- Only values at elements of the multiset matter. -/
theorem pickSum_congr {h h' : ℕ → Multiset ℕ → ℚ} {s : Multiset ℕ}
    (e : ∀ j r, j ::ₘ r = s → h j r = h' j r) : pickSum h s = pickSum h' s :=
  congrArg Multiset.sum (Multiset.map_congr rfl fun _ hj => e _ _ (Multiset.cons_erase hj))

/-- Sums over a chosen element add. -/
theorem pickSum_add (h h' : ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    pickSum (fun j r => h j r + h' j r) s = pickSum h s + pickSum h' s := by
  simp only [pickSum, Multiset.sum_map_add]

/-- A constant factor comes out of a sum over a chosen element. -/
theorem pickSum_mul_left (c : ℚ) (h : ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    pickSum (fun j r => c * h j r) s = c * pickSum h s := by
  simp only [pickSum, Multiset.sum_map_mul_left]

/-- Two successive choices commute. -/
theorem pickSum_pickSum_comm (h : ℕ → ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    pickSum (fun j r => pickSum (fun l u => h j l u) r) s =
      pickSum (fun l r => pickSum (fun j u => h j l u) r) s := by
  induction s using Multiset.induction generalizing h with
  | empty => rfl
  | cons x s ih =>
    simp only [pickSum_cons, pickSum_add, ih fun j l u => h j l (x ::ₘ u)]
    ring

/-- A choice commutes with a finite sum. -/
theorem pickSum_sum {ι : Type*} (t : Finset ι) (h : ι → ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    pickSum (fun j r => ∑ i ∈ t, h i j r) s = ∑ i ∈ t, pickSum (h i) s := by
  simp only [pickSum, Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The sum of `f` over the ordered splittings of a multiset in two parts. -/
def splitSum (f : Multiset ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) : ℚ :=
  (s.antidiagonal.map fun p => f p.1 p.2).sum

/-- A new element lies in the second or in the first part of a splitting. -/
theorem splitSum_cons (f : Multiset ℕ → Multiset ℕ → ℚ) (x : ℕ) (s : Multiset ℕ) :
    splitSum f (x ::ₘ s) =
      splitSum (fun I J => f I (x ::ₘ J)) s + splitSum (fun I J => f (x ::ₘ I) J) s := by
  simp [splitSum, Multiset.antidiagonal_cons, Multiset.map_map]

/-- Only the splittings of the multiset matter. -/
theorem splitSum_congr {f f' : Multiset ℕ → Multiset ℕ → ℚ} {s : Multiset ℕ}
    (e : ∀ I J, I + J = s → f I J = f' I J) : splitSum f s = splitSum f' s :=
  congrArg Multiset.sum
    (Multiset.map_congr rfl fun _ hp => e _ _ (Multiset.mem_antidiagonal.1 hp))

/-- Sums over splittings add. -/
theorem splitSum_add (f f' : Multiset ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum (fun I J => f I J + f' I J) s = splitSum f s + splitSum f' s := by
  simp only [splitSum, Multiset.sum_map_add]

/-- A constant factor comes out of a sum over splittings. -/
theorem splitSum_mul_left (c : ℚ) (f : Multiset ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum (fun I J => c * f I J) s = c * splitSum f s := by
  simp only [splitSum, Multiset.sum_map_mul_left]

/-- The two parts of a splitting can be exchanged. -/
theorem splitSum_swap (f : Multiset ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum f s = splitSum (fun I J => f J I) s := by
  induction s using Multiset.induction generalizing f with
  | empty => simp [splitSum]
  | cons x s ih =>
    rw [splitSum_cons, splitSum_cons, ih, ih fun I J => f (x ::ₘ I) J]
    exact add_comm _ _

/-- An element chosen in the first part is one chosen in the whole. -/
theorem splitSum_pickSum (h : ℕ → Multiset ℕ → Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum (fun I J => pickSum (fun l r => h l r J) I) s =
      pickSum (fun l r => splitSum (h l) r) s := by
  induction s using Multiset.induction generalizing h with
  | empty => simp [splitSum]
  | cons x s ih =>
    simp only [splitSum_cons, pickSum_cons, splitSum_add, pickSum_add,
      ih fun l r J => h l r (x ::ₘ J), ih fun l r J => h l (x ::ₘ r) J]
    ring

/-- The splittings whose first part is empty. -/
theorem splitSum_ite_zero (f : Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum (fun I J => if I = 0 then f J else 0) s = f s := by
  induction s using Multiset.induction generalizing f with
  | empty => simp [splitSum]
  | cons x s ih =>
    rw [splitSum_cons, ih fun J => f (x ::ₘ J)]
    simp [splitSum]

/-- The splittings whose first part is one given element. -/
theorem splitSum_ite_singleton (x : ℕ) (f : Multiset ℕ → ℚ) (s : Multiset ℕ) :
    splitSum (fun I J => if I = {x} then f J else 0) s =
      pickSum (fun j r => if j = x then f r else 0) s := by
  induction s using Multiset.induction generalizing f with
  | empty => simp [splitSum]
  | cons y s ih =>
    have e (I : Multiset ℕ) : (y ::ₘ I = {x}) ↔ (I = 0 ∧ y = x) := by
      constructor
      · intro h
        have hI : I = 0 := by
          have := congrArg Multiset.card h
          simpa using this
        subst hI
        exact ⟨rfl, by simpa using h⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [splitSum_cons, pickSum_cons, ih fun J => f (y ::ₘ J), add_comm]
    congr 1
    by_cases hy : y = x
    · rw [if_pos hy]
      simp only [e]
      simp only [hy, and_true]
      exact splitSum_ite_zero _ _
    · simp [e, hy, splitSum]

/-! ### The multinomial numbers -/

/-- The number `(|d| - 3)! / ∏ d!` when `∑ d + 3 = |d|`, and zero otherwise. -/
def multinomial (d : Multiset ℕ) : ℚ :=
  if d.sum + 3 = d.card then
    ((d.card - 3).factorial : ℚ) / (d.map fun j => (j.factorial : ℚ)).prod
  else 0

/-- Away from the dimension of the moduli space the number is zero. -/
theorem multinomial_eq_zero {d : Multiset ℕ} (h : d.sum + 3 ≠ d.card) : multinomial d = 0 :=
  if_neg h

/-- Fewer than three points give zero. -/
theorem multinomial_of_card_lt {d : Multiset ℕ} (h : d.card < 3) : multinomial d = 0 :=
  multinomial_eq_zero (by omega)

/-- The sum of `multinomial` over the ways of lowering one exponent of `s` by one, the other
entries being kept together with those of `t`. -/
def lowerSum (t s : Multiset ℕ) : ℚ :=
  pickSum (fun l r => if 0 < l then multinomial (t + ((l - 1) ::ₘ r)) else 0) s

/-- Lowering an entry `l` multiplies the multinomial by `l` over the free dimension. -/
theorem multinomial_lower {l : ℕ} {r : Multiset ℕ} (hl : 0 < l)
    (h : (l ::ₘ r).sum + 2 = (l ::ₘ r).card) :
    multinomial ((l - 1) ::ₘ r) =
      l * (((l ::ₘ r).card - 3).factorial : ℚ) /
        ((l ::ₘ r).map fun j => (j.factorial : ℚ)).prod := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Multiset.sum_cons, Multiset.card_cons] at h
  rw [multinomial, if_pos (by simp; omega)]
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul]
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  field_simp

/-- The string equation, with its one exception at three points. -/
theorem multinomial_zero_cons (s : Multiset ℕ) :
    multinomial (0 ::ₘ s) = lowerSum 0 s + if s = {0, 0} then 1 else 0 := by
  by_cases h2 : s = {0, 0}
  · subst h2
    decide +kernel
  rw [if_neg h2, add_zero]
  by_cases h : s.sum + 2 = s.card
  · have hc : 3 ≤ s.card := by
      by_contra hc
      have hs : s.card = 2 := by omega
      obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hs
      simp at h
      exact h2 (by rw [h.1, h.2])
    rw [lowerSum, pickSum_congr (h' := fun l _ =>
        (l : ℚ) * ((s.card - 3).factorial / (s.map fun j => (j.factorial : ℚ)).prod))]
    · rw [pickSum, Multiset.sum_map_mul_right, multinomial, if_pos (by simp; omega)]
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
        Nat.factorial_zero, Nat.cast_one, one_mul]
      obtain ⟨c, hc'⟩ : ∃ c, s.card = c + 3 := ⟨s.card - 3, by omega⟩
      have hsum : (s.map fun l : ℕ => (l : ℚ)).sum = c + 1 := by
        have h1 : s.sum = c + 1 := by omega
        rw [← Nat.cast_multiset_sum, h1]
        push_cast
        rfl
      rw [hsum, hc', show c + 3 + 1 - 3 = c + 1 by omega, show c + 3 - 3 = c by omega,
        Nat.factorial_succ]
      push_cast
      ring
    · rintro l r rfl
      by_cases hl : 0 < l
      · rw [if_pos hl, zero_add, multinomial_lower hl h]
        ring
      · simp [show l = 0 by omega]
  · rw [multinomial_eq_zero (by simp; omega), lowerSum]
    symm
    refine Multiset.sum_eq_zero ?_
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
    dsimp only
    split_ifs with hl0
    · refine multinomial_eq_zero ?_
      have := congrArg Multiset.sum (Multiset.cons_erase hl)
      have := congrArg Multiset.card (Multiset.cons_erase hl)
      simp at *
      omega
    · rfl

/-- The string equation next to a marked exponent `a`. -/
theorem multinomial_zero_cons_cons (a : ℕ) (s : Multiset ℕ) :
    multinomial (a ::ₘ 0 ::ₘ s) =
      (if 0 < a then multinomial ((a - 1) ::ₘ s) else 0) + lowerSum {a} s +
        (if a = 0 then if s = {0} then 1 else 0 else 0) := by
  rw [Multiset.cons_swap, multinomial_zero_cons, lowerSum, pickSum_cons, lowerSum]
  congr 1
  · rw [zero_add]
    congr 1
    refine pickSum_congr fun l r _ => ?_
    rw [zero_add, Multiset.cons_swap, Multiset.singleton_add]
  · by_cases ha : a = 0
    · subst ha
      simp [Multiset.insert_eq_cons]
    · rw [if_neg ha, if_neg]
      intro h
      have := congrArg (fun t => a ∈ t) h
      simp [ha] at this

/-! ### The quadratic term -/

/-- The quadratic term of a constraint, with coefficients `c a b` for `a + b = K`. -/
def quad (c : ℕ → ℕ → ℚ) (K : ℕ) (s : Multiset ℕ) : ℚ :=
  ∑ p ∈ antidiagonal K, c p.1 p.2 *
    splitSum (fun I J => multinomial (p.1 ::ₘ I) * multinomial (p.2 ::ₘ J)) s

/-- Symmetric coefficients make the quadratic term symmetric in the two halves. -/
theorem sum_antidiagonal_splitSum_swap (c : ℕ → ℕ → ℚ) (K : ℕ) (s : Multiset ℕ)
    (f : ℕ → ℕ → Multiset ℕ → Multiset ℕ → ℚ) (hc : ∀ a b, a + b = K → c a b = c b a) :
    ∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (f p.1 p.2) s =
      ∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (fun I J => f p.2 p.1 J I) s := by
  rw [← Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [splitSum_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [hc p.2 p.1 (by have := Finset.mem_antidiagonal.1 hp; omega)]

/-- Removing a zero from the quadratic term. -/
theorem quad_zero_cons (c : ℕ → ℕ → ℚ) (K : ℕ) (s : Multiset ℕ)
    (hc : ∀ a b, a + b = K → c a b = c b a) :
    quad c K (0 ::ₘ s) =
      pickSum (fun l r => if 0 < l then quad c K ((l - 1) ::ₘ r) else 0) s +
        ∑ p ∈ antidiagonal K, (if 0 < p.1 then 2 * c p.1 p.2 *
          splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) s
          else 0) +
        2 * c 0 K * pickSum (fun j r => if j = 0 then multinomial (K ::ₘ r) else 0) s := by
  -- the three parts of the factor that contains the zero
  set low : ℕ → ℕ → Multiset ℕ → Multiset ℕ → ℚ :=
    fun a b I J => (if 0 < a then multinomial ((a - 1) ::ₘ I) else 0) * multinomial (b ::ₘ J)
  set deep : ℕ → ℕ → Multiset ℕ → Multiset ℕ → ℚ :=
    fun a b I J => lowerSum {a} I * multinomial (b ::ₘ J)
  set base : ℕ → ℕ → Multiset ℕ → Multiset ℕ → ℚ :=
    fun a b I J => if a = 0 then if I = {0} then multinomial (b ::ₘ J) else 0 else 0
  have expand : quad c K (0 ::ₘ s) =
      2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (low p.1 p.2) s) +
        2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (deep p.1 p.2) s) +
        2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (base p.1 p.2) s) := by
    have e (a b : ℕ) (I J : Multiset ℕ) :
        multinomial (a ::ₘ 0 ::ₘ I) * multinomial (b ::ₘ J) =
          low a b I J + deep a b I J + base a b I J := by
      simp only [multinomial_zero_cons_cons a I, add_mul, low, deep, base]
      congr 1
      split_ifs <;> simp
    simp only [quad, splitSum_cons, mul_add, sum_add_distrib]
    rw [sum_antidiagonal_splitSum_swap c K s
        (fun a b I J => multinomial (a ::ₘ I) * multinomial (b ::ₘ 0 ::ₘ J)) hc]
    simp only [mul_comm (multinomial (_ ::ₘ _)) (multinomial (_ ::ₘ 0 ::ₘ _)), e, splitSum_add,
      mul_add, sum_add_distrib]
    ring
  have hdeep :
      2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (deep p.1 p.2) s) =
        pickSum (fun l r => if 0 < l then quad c K ((l - 1) ::ₘ r) else 0) s := by
    have h1 (a b : ℕ) : splitSum (deep a b) s =
        pickSum (fun l r => if 0 < l then splitSum (fun I J =>
          multinomial (a ::ₘ (l - 1) ::ₘ I) * multinomial (b ::ₘ J)) r else 0) s := by
      have := splitSum_pickSum (fun l r J => if 0 < l then
        multinomial (a ::ₘ (l - 1) ::ₘ r) * multinomial (b ::ₘ J) else 0) s
      refine ((splitSum_congr fun I J _ => ?_).trans this).trans (pickSum_congr fun l r _ => ?_)
      · simp only [deep, lowerSum, pickSum, ← Multiset.sum_map_mul_right, Multiset.singleton_add,
          ite_mul, zero_mul]
      · split_ifs <;> simp [splitSum]
    simp only [h1, ← pickSum_mul_left, ← pickSum_sum]
    refine pickSum_congr fun l r _ => ?_
    split_ifs with hl
    · simp only [quad, splitSum_cons, mul_add, sum_add_distrib]
      rw [sum_antidiagonal_splitSum_swap c K r
        (fun a b I J => multinomial (a ::ₘ I) * multinomial (b ::ₘ (l - 1) ::ₘ J)) hc]
      simp only [mul_comm (multinomial (_ ::ₘ _)) (multinomial (_ ::ₘ (l - 1) ::ₘ _))]
      ring
    · simp
  have hlow : 2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (low p.1 p.2) s) =
      ∑ p ∈ antidiagonal K, (if 0 < p.1 then 2 * c p.1 p.2 *
        splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) s
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h <;> simp [low, h, splitSum, mul_assoc]
  have hbase : 2 * (∑ p ∈ antidiagonal K, c p.1 p.2 * splitSum (base p.1 p.2) s) =
      2 * c 0 K * pickSum (fun j r => if j = 0 then multinomial (K ::ₘ r) else 0) s := by
    rw [← splitSum_ite_singleton, mul_assoc, Finset.sum_eq_single (0, K)]
    · simp [base]
    · rintro ⟨a, b⟩ hp hne
      have ha : a ≠ 0 := by
        rintro rfl
        simp at hp
        exact hne (by rw [hp])
      simp [base, ha, splitSum]
    · simp
  rw [expand, hdeep, hlow, hbase]
  ring

/-- If no exponent is zero, the dimension condition of a constraint fails. -/
theorem zero_mem_of_sum_lt_card {s : Multiset ℕ} (h : s.sum < s.card) : 0 ∈ s := by
  by_contra h0
  have := Multiset.card_nsmul_le_sum (s := s) (a := 1) fun x hx =>
    Nat.one_le_iff_ne_zero.2 fun hx0 => h0 (hx0 ▸ hx)
  simp at this
  omega

/-- A constraint whose dimension condition fails has a zero quadratic term. -/
theorem quad_eq_zero (c : ℕ → ℕ → ℚ) {K : ℕ} {s : Multiset ℕ}
    (h : K + s.sum + 4 ≠ s.card) : quad c K s = 0 := by
  refine Finset.sum_eq_zero fun p hp => mul_eq_zero_of_right _ ?_
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨⟨I, J⟩, hIJ, rfl⟩ := Multiset.mem_map.1 hx
  rw [Multiset.mem_antidiagonal] at hIJ
  have hs := congrArg Multiset.sum hIJ
  have hn := congrArg Multiset.card hIJ
  have hK := Finset.mem_antidiagonal.1 hp
  simp only [Multiset.sum_add, Multiset.card_add] at hs hn
  by_cases h1 : (p.1 ::ₘ I).sum + 3 = (p.1 ::ₘ I).card
  · exact mul_eq_zero_of_right _ (multinomial_eq_zero (by simp at *; omega))
  · exact mul_eq_zero_of_left (multinomial_eq_zero h1) _

/-- The weight `(2k + 2j - 1)!! / (2j - 1)!!` of a linear term of the Virasoro constraint. -/
def linearWeight (k j : ℕ) : ℚ :=
  (Nat.doubleFactorial (2 * k + 2 * j - 1) : ℚ) / Nat.doubleFactorial (2 * j - 1)

/-- The coefficient `(2a+1)!! (2b+1)!!` of a quadratic term of the Virasoro constraint. -/
def quadWeight (a b : ℕ) : ℚ :=
  (Nat.doubleFactorial (2 * a + 1) : ℚ) * Nat.doubleFactorial (2 * b + 1)

/-- The Virasoro constraint at the exponent one. -/
theorem virasoro_one (s : Multiset ℕ) :
    3 * multinomial (1 ::ₘ s) = pickSum (fun j r => linearWeight 1 j * multinomial (j ::ₘ r)) s := by
  have hw (j : ℕ) : linearWeight 1 j = 2 * j + 1 := by
    rcases j with _ | j
    · simp [linearWeight]
    · rw [linearWeight, show 2 * 1 + 2 * (j + 1) - 1 = 2 * j + 1 + 2 by omega,
        show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.doubleFactorial_add_two, Nat.cast_mul,
        mul_div_cancel_right₀]
      · push_cast
        ring
      · exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  rw [pickSum_congr (h' := fun j _ => (2 * (j : ℚ) + 1) * multinomial s)
    fun j r h => by rw [h, hw], pickSum, Multiset.sum_map_mul_right, Multiset.sum_map_add,
    Multiset.sum_map_mul_left, ← Nat.cast_multiset_sum, Multiset.map_const',
    Multiset.sum_replicate, nsmul_one]
  simp only [multinomial, Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
    Multiset.prod_cons, Nat.factorial_one, Nat.cast_one, one_mul]
  by_cases h : s.sum + 3 = s.card
  · obtain ⟨n, hn⟩ : ∃ n, s.sum = n := ⟨_, rfl⟩
    rw [if_pos (by omega), if_pos h, ← h, hn, show n + 3 + 1 - 3 = n + 1 by omega,
      show n + 3 - 3 = n by omega, Nat.factorial_succ]
    push_cast
    ring
  · rw [if_neg (by omega), if_neg h]
    simp

/-- The weights of the constraints at `k` and at `k - 1` for an exponent `j`. -/
theorem linearWeight_step (K j : ℕ) :
    linearWeight (K + 2) j + (if j = 0 then (Nat.doubleFactorial (2 * K + 1) : ℚ) else 0) =
      2 * (K + 2) * linearWeight (K + 1) j +
        if 0 < j then linearWeight (K + 2) (j - 1) else 0 := by
  rcases j with _ | j
  · simp only [linearWeight, mul_zero, add_zero, Nat.zero_sub, Nat.doubleFactorial,
      Nat.cast_one, div_one, if_true, lt_irrefl, if_false]
    rw [show 2 * (K + 2) - 1 = 2 * K + 1 + 2 by omega,
      show 2 * (K + 1) - 1 = 2 * K + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring
  · have e1 : 2 * (K + 2) + 2 * (j + 1) - 1 = 2 * K + 2 * j + 3 + 2 := by omega
    have e2 : 2 * (K + 1) + 2 * (j + 1) - 1 = 2 * K + 2 * j + 3 := by omega
    have e3 : 2 * (K + 2) + 2 * j - 1 = 2 * K + 2 * j + 3 := by omega
    have e4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    simp only [linearWeight, j.succ_ne_zero, if_false, add_zero, Nat.succ_pos', if_true,
      Nat.add_sub_cancel, e1, e2, e3, e4, Nat.doubleFactorial_add_two]
    have hj : ((Nat.doubleFactorial (2 * j + 1) : ℕ) : ℚ) =
        (2 * j + 1) * (Nat.doubleFactorial (2 * j - 1) : ℚ) := by
      rcases j with _ | i
      · simp
      · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
        push_cast
        ring
    rw [hj]
    have : (Nat.doubleFactorial (2 * j - 1) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have : (2 * j + 1 : ℚ) ≠ 0 := by exact_mod_cast (2 * j).succ_ne_zero
    push_cast
    field_simp
    ring

/-- **The Virasoro constraint in genus zero.** -/
theorem virasoro_multinomial (K : ℕ) (s : Multiset ℕ) :
    (Nat.doubleFactorial (2 * K + 5) : ℚ) * multinomial ((K + 2) ::ₘ s) =
      pickSum (fun j r => linearWeight (K + 2) j * multinomial ((K + 1 + j) ::ₘ r)) s +
        2⁻¹ * quad quadWeight K s := by
  induction hn : s.card using Nat.strong_induction_on generalizing K s with
  | _ n ih =>
    subst hn
    by_cases hdim : K + 2 + s.sum + 3 = s.card + 1
    swap
    · rw [multinomial_eq_zero (by simp; omega), quad_eq_zero _ (by omega), mul_zero, mul_zero,
        add_zero]
      symm
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
      have h1 := congrArg Multiset.sum (Multiset.cons_erase hl)
      have h2 := congrArg Multiset.card (Multiset.cons_erase hl)
      refine mul_eq_zero_of_right _ (multinomial_eq_zero ?_)
      simp only [Multiset.sum_cons, Multiset.card_cons] at *
      omega
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem (zero_mem_of_sum_lt_card (s := s) (by omega))
    have hL : multinomial ((K + 2) ::ₘ 0 ::ₘ t) =
        multinomial ((K + 1) ::ₘ t) + lowerSum {K + 2} t := by
      rw [multinomial_zero_cons_cons]
      simp
    have hJ : pickSum (fun j r => linearWeight (K + 2) j *
          multinomial ((K + 1 + j) ::ₘ 0 ::ₘ r)) t =
        pickSum (fun j r => linearWeight (K + 2) j * multinomial ((K + j) ::ₘ r)) t +
          pickSum (fun l r => if 0 < l then pickSum (fun j u => linearWeight (K + 2) j *
            multinomial ((K + 1 + j) ::ₘ (l - 1) ::ₘ u)) r else 0) t := by
      have := pickSum_pickSum_comm (fun j l u => if 0 < l then linearWeight (K + 2) j *
            multinomial ((K + 1 + j) ::ₘ (l - 1) ::ₘ u) else 0) t
      rw [pickSum_congr (h' := fun j r => linearWeight (K + 2) j * multinomial ((K + j) ::ₘ r) +
        pickSum (fun l u => if 0 < l then linearWeight (K + 2) j *
            multinomial ((K + 1 + j) ::ₘ (l - 1) ::ₘ u) else 0) r), pickSum_add, this]
      · congr 1
        refine pickSum_congr fun l r _ => ?_
        split_ifs <;> simp [pickSum]
      · intro j r _
        rw [multinomial_zero_cons_cons, mul_add, mul_add, if_pos (by omega : 0 < K + 1 + j),
          if_neg (by omega : ¬ (K + 1 + j = 0)), mul_zero, add_zero, lowerSum, ← pickSum_mul_left,
          show K + 1 + j - 1 = K + j by omega]
        congr 1
        refine pickSum_congr fun l u _ => ?_
        split_ifs <;> simp only [Multiset.singleton_add, mul_zero]
    -- the constraint at `K + 1`
    have hprev : (Nat.doubleFactorial (2 * K + 3) : ℚ) * multinomial ((K + 1) ::ₘ t) =
        pickSum (fun j r => linearWeight (K + 1) j * multinomial ((K + j) ::ₘ r)) t +
          2⁻¹ * ∑ p ∈ antidiagonal K, (if 0 < p.1 then quadWeight (p.1 - 1) p.2 *
            splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) t
            else 0) := by
      rcases K with _ | K
      · simp only [zero_add, Finset.Nat.antidiagonal_zero, sum_singleton, lt_irrefl, if_false,
          mul_zero, add_zero]
        rw [show ((Nat.doubleFactorial (2 * 0 + 3) : ℕ) : ℚ) = 3 by decide, virasoro_one]
      · have := ih t.card (by simp) K t rfl
        rw [show 2 * (K + 1) + 3 = 2 * K + 5 by omega, this, Finset.Nat.sum_antidiagonal_succ]
        simp only [lt_irrefl, if_false, zero_add, Nat.succ_pos', if_true, Nat.add_sub_cancel,
          quad]
    have hshift : ∑ p ∈ antidiagonal K, (if 0 < p.1 then 2 * quadWeight p.1 p.2 *
          splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) t
          else 0) =
        2 * (K + 2) * ∑ p ∈ antidiagonal K, (if 0 < p.1 then quadWeight (p.1 - 1) p.2 *
          splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) t
          else 0) := by
      rcases K with _ | K
      · simp
      · simp only [Finset.Nat.sum_antidiagonal_succ, lt_irrefl, if_false, zero_add,
          Nat.succ_pos', if_true, Nat.add_sub_cancel]
        set W : ℕ → ℕ → ℚ := fun a b =>
          splitSum (fun I J => multinomial (a ::ₘ I) * multinomial (b ::ₘ J)) t with hW
        have hflip : ∑ p ∈ antidiagonal K, quadWeight (p.1 + 1) p.2 * W p.1 p.2 =
            ∑ p ∈ antidiagonal K, quadWeight p.1 (p.2 + 1) * W p.1 p.2 := by
          rw [← Nat.sum_antidiagonal_swap]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [Prod.fst_swap, Prod.snd_swap, quadWeight, hW]
          rw [splitSum_swap]
          exact congrArg₂ _ (mul_comm _ _) (splitSum_congr fun I J _ => mul_comm _ _)
        calc ∑ p ∈ antidiagonal K, 2 * quadWeight (p.1 + 1) p.2 * W p.1 p.2
            = ∑ p ∈ antidiagonal K,
              (quadWeight (p.1 + 1) p.2 + quadWeight p.1 (p.2 + 1)) * W p.1 p.2 := by
              simp only [add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              linear_combination hflip
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← mul_assoc]
              congr 1
              have hp' : (p.1 : ℚ) + p.2 = K := by
                exact_mod_cast Finset.mem_antidiagonal.1 hp
              simp only [quadWeight, show 2 * (p.1 + 1) + 1 = 2 * p.1 + 1 + 2 by omega,
                show 2 * (p.2 + 1) + 1 = 2 * p.2 + 1 + 2 by omega, Nat.doubleFactorial_add_two]
              push_cast
              linear_combination (2 * ((Nat.doubleFactorial (2 * p.1 + 1) : ℕ) : ℚ) *
                (Nat.doubleFactorial (2 * p.2 + 1) : ℕ)) * hp'
    -- the constraints at the lowered multisets
    have hlower : pickSum (fun l r => if 0 < l then
          (Nat.doubleFactorial (2 * K + 5) : ℚ) * multinomial ((K + 2) ::ₘ (l - 1) ::ₘ r)
          else 0) t =
        pickSum (fun l r => if 0 < l then linearWeight (K + 2) (l - 1) *
            multinomial ((K + l) ::ₘ r) else 0) t +
          pickSum (fun l r => if 0 < l then pickSum (fun j u => linearWeight (K + 2) j *
            multinomial ((K + 1 + j) ::ₘ (l - 1) ::ₘ u)) r else 0) t +
          2⁻¹ * pickSum (fun l r => if 0 < l then quad quadWeight K ((l - 1) ::ₘ r) else 0) t := by
      rw [← pickSum_mul_left, ← pickSum_add, ← pickSum_add]
      refine pickSum_congr fun l r hlr => ?_
      split_ifs with hl
      · rw [ih ((l - 1) ::ₘ r).card (by rw [← hlr]; simp) K _ rfl, pickSum_cons,
          show K + 1 + (l - 1) = K + l by omega]
      · simp
    have hw : pickSum (fun j r => linearWeight (K + 2) j * multinomial ((K + j) ::ₘ r)) t +
          (Nat.doubleFactorial (2 * K + 1) : ℚ) *
            pickSum (fun j r => if j = 0 then multinomial (K ::ₘ r) else 0) t =
        2 * (K + 2) * pickSum (fun j r => linearWeight (K + 1) j * multinomial ((K + j) ::ₘ r)) t +
          pickSum (fun l r => if 0 < l then linearWeight (K + 2) (l - 1) *
            multinomial ((K + l) ::ₘ r) else 0) t := by
      rw [← pickSum_mul_left, ← pickSum_mul_left, ← pickSum_add, ← pickSum_add]
      refine pickSum_congr fun j r _ => ?_
      have := linearWeight_step K j
      rcases j with _ | j
      · simp only [lt_irrefl, if_false, if_true, add_zero] at this ⊢
        linear_combination multinomial (K ::ₘ r) * this
      · simp only [j.succ_ne_zero, if_false, add_zero, mul_zero, Nat.succ_pos', if_true] at this ⊢
        linear_combination multinomial ((K + (j + 1)) ::ₘ r) * this
    have hlow : (Nat.doubleFactorial (2 * K + 5) : ℚ) * lowerSum {K + 2} t =
        pickSum (fun l r => if 0 < l then
          (Nat.doubleFactorial (2 * K + 5) : ℚ) * multinomial ((K + 2) ::ₘ (l - 1) ::ₘ r)
          else 0) t := by
      rw [lowerSum, ← pickSum_mul_left]
      refine pickSum_congr fun l r _ => ?_
      split_ifs <;> simp only [Multiset.singleton_add, mul_zero]
    have hdf : (Nat.doubleFactorial (2 * K + 5) : ℚ) =
        (2 * K + 5) * Nat.doubleFactorial (2 * K + 3) := by
      rw [show 2 * K + 5 = 2 * K + 3 + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast
      ring
    have hhead : linearWeight (K + 2) 0 = Nat.doubleFactorial (2 * K + 3) := by
      simp [linearWeight, show 2 * (K + 2) - 1 = 2 * K + 3 by omega]
    rw [hL, pickSum_cons, hhead, add_zero, hJ, mul_add, hlow, hlower,
      quad_zero_cons quadWeight K t fun a b _ => mul_comm _ _, hshift]
    have h0 : quadWeight 0 K = Nat.doubleFactorial (2 * K + 1) := by simp [quadWeight]
    rw [h0, hdf]
    linear_combination (2 * (K : ℚ) + 4) * hprev - hw

/-- **Mumford's expression vanishes in genus zero.** -/
theorem mumford_multinomial (j : ℕ) (s : Multiset ℕ) :
    multinomial ((2 * j + 2) ::ₘ s) -
        pickSum (fun k r => multinomial ((k + (2 * j + 1)) ::ₘ r)) s +
        2⁻¹ * quad (fun a _ => (-1) ^ a) (2 * j) s = 0 := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    by_cases hdim : 2 * j + 2 + s.sum + 3 = s.card + 1
    swap
    · rw [multinomial_eq_zero (by simp; omega), quad_eq_zero _ (by omega), mul_zero, add_zero,
        zero_sub, neg_eq_zero]
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
      have h1 := congrArg Multiset.sum (Multiset.cons_erase hl)
      have h2 := congrArg Multiset.card (Multiset.cons_erase hl)
      refine multinomial_eq_zero ?_
      simp only [Multiset.sum_cons, Multiset.card_cons] at *
      omega
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem (zero_mem_of_sum_lt_card (s := s) (by omega))
    have hsym : ∀ a b : ℕ, a + b = 2 * j → ((-1 : ℚ) ^ a) = (-1) ^ b := fun a b hab =>
      neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
    have hL : multinomial ((2 * j + 2) ::ₘ 0 ::ₘ t) =
        multinomial ((2 * j + 1) ::ₘ t) +
          pickSum (fun l r => if 0 < l then multinomial ((2 * j + 2) ::ₘ (l - 1) ::ₘ r) else 0) t := by
      rw [multinomial_zero_cons_cons, if_pos (by omega : 0 < 2 * j + 2),
        if_neg (by omega : ¬ (2 * j + 2 = 0)), add_zero, lowerSum,
        show 2 * j + 2 - 1 = 2 * j + 1 by omega]
      simp only [Multiset.singleton_add]
    have hJ : pickSum (fun k r => multinomial ((k + (2 * j + 1)) ::ₘ 0 ::ₘ r)) t =
        pickSum (fun k r => multinomial ((k + 2 * j) ::ₘ r)) t +
          pickSum (fun l r => if 0 < l then pickSum (fun k u =>
            multinomial ((k + (2 * j + 1)) ::ₘ (l - 1) ::ₘ u)) r else 0) t := by
      have := pickSum_pickSum_comm (fun k l u => if 0 < l then
            multinomial ((k + (2 * j + 1)) ::ₘ (l - 1) ::ₘ u) else 0) t
      rw [pickSum_congr (h' := fun k r => multinomial ((k + 2 * j) ::ₘ r) +
        pickSum (fun l u => if 0 < l then
            multinomial ((k + (2 * j + 1)) ::ₘ (l - 1) ::ₘ u) else 0) r), pickSum_add, this]
      · congr 1
        refine pickSum_congr fun l r _ => ?_
        split_ifs <;> simp [pickSum]
      · intro k r _
        rw [multinomial_zero_cons_cons, if_pos (by omega : 0 < k + (2 * j + 1)),
          if_neg (by omega : ¬ (k + (2 * j + 1) = 0)), add_zero, lowerSum,
          show k + (2 * j + 1) - 1 = k + 2 * j by omega]
        simp only [Multiset.singleton_add]
    have hcancel : ∑ p ∈ antidiagonal (2 * j), (if 0 < p.1 then 2 * (-1 : ℚ) ^ p.1 *
          splitSum (fun I J => multinomial ((p.1 - 1) ::ₘ I) * multinomial (p.2 ::ₘ J)) t
          else 0) = 0 := by
      rcases j with _ | i
      · simp
      · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Finset.Nat.sum_antidiagonal_succ]
        simp only [lt_irrefl, if_false, zero_add,
          Nat.succ_pos', if_true, Nat.add_sub_cancel]
        refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_antidiagonal.1 hp
          simp only [Prod.fst_swap, Prod.snd_swap]
          rw [splitSum_swap (fun I J => multinomial (p.2 ::ₘ I) * multinomial (p.1 ::ₘ J))]
          simp only [mul_comm (multinomial (p.2 ::ₘ _))]
          have : (-1 : ℚ) ^ (p.2 + 1) = (-1) ^ p.1 :=
            neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
          rw [this, pow_succ]
          ring
        · intro p hp _ h
          have hp' := Finset.mem_antidiagonal.1 hp
          have := congrArg Prod.fst h
          simp at this
          omega
        · intro p hp
          simpa [add_comm] using hp
        · intro p _
          rfl
    have hlower : pickSum (fun l r => if 0 < l then
          multinomial ((2 * j + 2) ::ₘ (l - 1) ::ₘ r) else 0) t -
        pickSum (fun k r => if 0 < k then multinomial ((k + 2 * j) ::ₘ r) else 0) t -
        pickSum (fun l r => if 0 < l then pickSum (fun k u =>
            multinomial ((k + (2 * j + 1)) ::ₘ (l - 1) ::ₘ u)) r else 0) t +
        2⁻¹ * pickSum (fun l r => if 0 < l then
          quad (fun a _ => (-1) ^ a) (2 * j) ((l - 1) ::ₘ r) else 0) t = 0 := by
      simp only [sub_eq_add_neg, ← neg_one_mul (pickSum _ _), ← pickSum_mul_left, ← pickSum_add]
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
      dsimp only
      split_ifs with hl0
      · have := ih ((l - 1) ::ₘ t.erase l).card (by
          have := congrArg Multiset.card (Multiset.cons_erase hl)
          simp at *
          omega) _ rfl
        rw [pickSum_cons, show l - 1 + (2 * j + 1) = l + 2 * j by omega] at this
        linear_combination this
      · simp
    have hsplit : pickSum (fun k r => multinomial ((k + 2 * j) ::ₘ r)) t =
        pickSum (fun k r => if 0 < k then multinomial ((k + 2 * j) ::ₘ r) else 0) t +
          pickSum (fun k r => if k = 0 then multinomial (2 * j ::ₘ r) else 0) t := by
      rw [← pickSum_add]
      refine pickSum_congr fun k r _ => ?_
      rcases k with _ | k <;> simp
    rw [hL, pickSum_cons, zero_add, hJ, quad_zero_cons _ _ _ hsym, hcancel, hsplit]
    linear_combination hlower

end GromovWitten.GenusZero

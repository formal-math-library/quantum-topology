import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Nat

/-!
# Primitive recursive tools for computing with words

Three groups of tools for proving that functions on words in the generators of a group are
primitive recursive.

## Integers

The integers are coded by the natural numbers through `Equiv.intEquivNat`: a nonnegative integer
`n` has the code `2 * n`, and `-(n + 1)` has the code `2 * n + 1`. For this coding the basic
operations are primitive recursive: `Int.toNat` (`Primrec.int_toNat`), the negation
(`Primrec.int_neg`), the difference of two natural numbers as an integer
(`Primrec.int_natCast_sub`), the addition (`Primrec.int_add`) and the subtraction
(`Primrec.int_sub`).

## Words in the generators of a free group

A list `w : List (α × Bool)` is a word in the letters `α` and their inverses, where the flag
`true` marks a letter and `false` the inverse of one; under a homomorphism `φ` from the free
group on `α` to a group it represents the element `φ (FreeGroup.mk w)`. The lemmas
`FreeGroup.hom_mk_append`, `FreeGroup.hom_mk_invRev`, `FreeGroup.hom_mk_map_true` and
`FreeGroup.hom_mk_zpowWord` compute the element of a concatenation, of the formal inverse
`FreeGroup.invRev`, of a word without inverse letters and of the word `FreeGroup.zpowWord d z`
for the power of `d` with the integral exponent `z`; the formal inverse and the power are
primitive recursive operations on words (`FreeGroup.primrec_invRev`,
`FreeGroup.primrec_zpowWord`).

## Bounded search

* `BoundedSearch.wordsLE A k` is the list of all lists of length at most `k` with members in
  the list `A` (`BoundedSearch.mem_wordsLE`); it is primitive recursive in `k`
  (`BoundedSearch.primrec_wordsLE`).
* `BoundedSearch.exists_primrec_choice`: if `R` is a primitive recursive relation, `L` a
  primitive recursive function with values in lists, and every `b` has a witness of `R b` in
  the list `L b`, then a primitive recursive function chooses such a witness.
-/

namespace Primrec

open Encodable

/-- The code of a nonnegative integer `n` is `2 * n`. -/
theorem encode_int_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.natSumNatEquivNat (Sum.inl n) = 2 * n
  rw [Equiv.natSumNatEquivNat_apply]
  rfl

/-- The code of the negative integer `-(n + 1)` is `2 * n + 1`. -/
theorem encode_int_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.natSumNatEquivNat (Sum.inr n) = 2 * n + 1
  rw [Equiv.natSumNatEquivNat_apply]
  rfl

/-- The function `Int.toNat`, the positive part of an integer, is primitive recursive. -/
theorem int_toNat : Primrec Int.toNat := by
  have h : Primrec fun z : ℤ => if encode z % 2 = 0 then encode z / 2 else 0 :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
      (nat_div.comp Primrec.encode (const 2)) (const 0)
  refine h.of_eq fun z => ?_
  rcases z with n | n
  · rw [encode_int_ofNat]
    simp
  · rw [encode_int_negSucc]
    simp [Nat.add_mod]

/-- The negation of integers is primitive recursive. -/
theorem int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : Primrec fun z : ℤ => if encode z = 0 then 0 else
      if encode z % 2 = 0 then encode z - 1 else encode z + 1 :=
    Primrec.ite (Primrec.eq.comp Primrec.encode (const 0)) (const 0)
      (Primrec.ite (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
        (nat_sub.comp Primrec.encode (const 1)) (succ.comp Primrec.encode))
  refine Primrec.encode_iff.1 (h.of_eq fun z => ?_)
  rcases z with n | n
  · rcases n with _ | n
    · rfl
    · have h₁ : -Int.ofNat (n + 1) = Int.negSucc n := rfl
      rw [h₁, encode_int_ofNat, encode_int_negSucc]
      simp
      omega
  · have h₁ : -Int.negSucc n = Int.ofNat (n + 1) := rfl
    rw [h₁, encode_int_ofNat, encode_int_negSucc]
    simp [Nat.add_mod]
    omega

/-- The difference of two natural numbers, as an integer, is primitive recursive. -/
theorem int_natCast_sub : Primrec₂ fun a b : ℕ => (a : ℤ) - (b : ℤ) := by
  have h : Primrec₂ fun a b : ℕ => if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 :=
    Primrec.ite (nat_le.comp snd fst) (nat_mul.comp (const 2) (nat_sub.comp fst snd))
      (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))
  refine Primrec₂.encode_iff.1 (h.of_eq fun a b => ?_)
  by_cases hab : b ≤ a
  · rw [if_pos hab]
    have h₁ : (a : ℤ) - (b : ℤ) = Int.ofNat (a - b) := by
      rw [Int.ofNat_eq_natCast]
      omega
    rw [h₁, encode_int_ofNat]
  · rw [if_neg hab]
    have h₁ : (a : ℤ) - (b : ℤ) = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]
      omega
    rw [h₁, encode_int_negSucc]
    omega

/-- The addition of integers is primitive recursive. -/
theorem int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ fun x y : ℤ =>
      ((x.toNat + y.toNat : ℕ) : ℤ) - (((-x).toNat + (-y).toNat : ℕ) : ℤ) :=
    int_natCast_sub.comp (nat_add.comp (int_toNat.comp fst) (int_toNat.comp snd))
      (nat_add.comp (int_toNat.comp (int_neg.comp fst)) (int_toNat.comp (int_neg.comp snd)))
  refine h.of_eq fun x y => ?_
  omega

/-- The subtraction of integers is primitive recursive. -/
theorem int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (int_add.comp fst (int_neg.comp snd)).of_eq fun p => by simp [sub_eq_add_neg]

end Primrec

namespace FreeGroup

variable {α G : Type*} [Group G] (φ : FreeGroup α →* G)

/-- The empty word represents the unit. -/
theorem hom_mk_nil : φ (mk ([] : List (α × Bool))) = 1 := by
  rw [← one_eq_mk, _root_.map_one]

/-- The element of a word with a first letter. -/
theorem hom_mk_cons (x : α × Bool) (w : List (α × Bool)) :
    φ (mk (x :: w)) = cond x.2 (φ (of x.1)) (φ (of x.1))⁻¹ * φ (mk w) := by
  have h : mk (x :: w) = mk [x] * mk w := by
    rw [mul_mk]
    rfl
  rw [h, _root_.map_mul]
  rcases x with ⟨i, _ | _⟩
  · rw [cond_false, ← _root_.map_inv]
    rfl
  · rfl

/-- A concatenation of words represents the product. -/
theorem hom_mk_append (u v : List (α × Bool)) : φ (mk (u ++ v)) = φ (mk u) * φ (mk v) := by
  rw [← mul_mk, _root_.map_mul]

/-- The formal inverse of a word represents the inverse. -/
theorem hom_mk_invRev (u : List (α × Bool)) : φ (mk (invRev u)) = (φ (mk u))⁻¹ := by
  rw [← inv_mk, _root_.map_inv]

/-- A word without inverse letters represents the product of its letters. -/
theorem hom_mk_map_true (u : List α) :
    φ (mk (u.map fun i => (i, true))) = (u.map fun i => φ (of i)).prod := by
  induction u with
  | nil => exact hom_mk_nil φ
  | cons i u ih => rw [List.map_cons, hom_mk_cons, ih, List.map_cons, List.prod_cons, cond_true]

/-- The concatenation of `k` copies of a word represents the `k`-th power. -/
theorem hom_mk_flatten_replicate (d : List (α × Bool)) (k : ℕ) :
    φ (mk (List.replicate k d).flatten) = φ (mk d) ^ k := by
  induction k with
  | zero => rw [List.replicate_zero, List.flatten_nil, hom_mk_nil, pow_zero]
  | succ k ih => rw [List.replicate_succ, List.flatten_cons, hom_mk_append, ih, pow_succ']

/-- A word for the power of the word `d` with the integral exponent `z`: copies of `d` for a
positive exponent, copies of the formal inverse of `d` for a negative one. -/
def zpowWord (d : List (α × Bool)) (z : ℤ) : List (α × Bool) :=
  (List.replicate z.toNat d).flatten ++ (List.replicate (-z).toNat (invRev d)).flatten

/-- The word `zpowWord d z` represents the power with exponent `z` of the element of `d`. -/
theorem hom_mk_zpowWord (d : List (α × Bool)) (z : ℤ) :
    φ (mk (zpowWord d z)) = φ (mk d) ^ z := by
  rw [zpowWord, hom_mk_append, hom_mk_flatten_replicate, hom_mk_flatten_replicate,
    hom_mk_invRev, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
  congr 1
  omega

section Primrec

open Primrec

variable [Primcodable α]

/-- The formal inverse of words is primitive recursive. -/
theorem primrec_invRev : Primrec (invRev : List (α × Bool) → List (α × Bool)) :=
  list_reverse.comp (list_map Primrec.id
    ((Primrec.pair fst (Primrec.not.comp snd)).comp₂ Primrec₂.right))

/-- The concatenation of `k` copies of a fixed word is primitive recursive in `k`. -/
theorem primrec_flatten_replicate (d : List (α × Bool)) :
    Primrec fun k : ℕ => (List.replicate k d).flatten := by
  have h : Primrec fun k : ℕ => (List.range k).flatMap fun _ => d :=
    list_flatMap list_range ((Primrec.const d).comp₂ Primrec₂.right)
  refine h.of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ', List.flatten_append]
    simp

/-- The word for an integral power of a fixed word is primitive recursive in the exponent. -/
theorem primrec_zpowWord (d : List (α × Bool)) : Primrec (zpowWord d) :=
  list_append.comp ((primrec_flatten_replicate d).comp int_toNat)
    ((primrec_flatten_replicate (invRev d)).comp (int_toNat.comp int_neg))

end Primrec

end FreeGroup

namespace BoundedSearch

open Primrec

variable {α β γ : Type*}

/-- The lists of length at most `k` whose members belong to the list `A`. -/
def wordsLE (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => [] :: (wordsLE A k).flatMap fun u => A.map fun a => a :: u

/-- A list belongs to `wordsLE A k` exactly when its length is at most `k` and its members
belong to `A`. -/
theorem mem_wordsLE {A : List α} {k : ℕ} {u : List α} :
    u ∈ wordsLE A k ↔ u.length ≤ k ∧ ∀ a ∈ u, a ∈ A := by
  induction k generalizing u with
  | zero =>
    rw [wordsLE, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨le_rfl, by simp⟩
    · rintro ⟨h, -⟩
      exact List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
  | succ k ih =>
    rw [wordsLE, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨v, hv, hu⟩)
      · exact ⟨Nat.zero_le _, by simp⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
        obtain ⟨h₁, h₂⟩ := ih.1 hv
        refine ⟨by simpa using h₁, fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ha
        · exact h₂ b hb
    · rintro ⟨h₁, h₂⟩
      rcases u with _ | ⟨a, v⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨v, ih.2 ⟨by simpa using h₁, fun b hb => h₂ b (List.mem_cons_of_mem _ hb)⟩,
          List.mem_map.2 ⟨a, h₂ a List.mem_cons_self, rfl⟩⟩

variable [Primcodable α] [Primcodable β] [Primcodable γ]

/-- The enumeration of the lists of bounded length over a fixed list of letters is primitive
recursive in the bound. -/
theorem primrec_wordsLE (A : List α) : Primrec (wordsLE A) := by
  have hstep : Primrec₂ fun (_ : ℕ) (W : List (List α)) =>
      [] :: W.flatMap fun u => A.map fun a => a :: u :=
    list_cons.comp (const []) (list_flatMap snd
      (show Primrec₂ fun (_ : ℕ × List (List α)) (u : List α) => A.map fun a => a :: u from
        list_map (const A) (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))))
  refine (nat_rec₁ [[]] hstep).of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => rw [wordsLE, ← ih]

/-- **Bounded choice.** If every `b` has a witness of the primitive recursive relation `R` in
the primitive recursive list `L b`, then a witness is chosen by a primitive recursive
function. -/
theorem exists_primrec_choice {R : β → γ → Prop} {L : β → List γ} (hR : PrimrecRel R)
    (hL : Primrec L) (hex : ∀ b, ∃ x ∈ L b, R b x) :
    ∃ c : β → γ, Primrec c ∧ ∀ b, c b ∈ L b ∧ R b (c b) := by
  classical
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨b₀⟩⟩
  · exact ⟨fun b => isEmptyElim b, Primrec.dom_finite _, fun b => isEmptyElim b⟩
  · obtain ⟨x₀, -, -⟩ := hex b₀
    have hR' : PrimrecRel fun (x : γ) (b : β) => R b x := hR.comp snd fst
    refine ⟨fun b => (((L b).filter fun x => R b x).head?).getD x₀,
      option_getD.comp (list_head?.comp (hR'.listFilter.comp hL Primrec.id)) (const x₀),
      fun b => ?_⟩
    obtain ⟨x, hx, hRx⟩ := hex b
    have hne : (L b).filter (fun x => R b x) ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, by simpa using hRx⟩)
    obtain ⟨y, l, hy⟩ := List.exists_cons_of_ne_nil hne
    have hy' : y ∈ (L b).filter fun x => R b x := by
      rw [hy]
      exact List.mem_cons_self
    change ((L b).filter fun x => R b x).head?.getD x₀ ∈ L b ∧
      R b (((L b).filter fun x => R b x).head?.getD x₀)
    rw [hy, List.head?_cons, Option.getD_some]
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hy'
    exact ⟨h₁, by simpa using h₂⟩

end BoundedSearch

/-
Twist regions act periodically on tuples of permutations of three letters.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.TrivialJonesWords
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# The Artin action of a twist region

Under the Artin action of braid words on tuples of elements of a group, two equal letters
`σᵢ σᵢ` conjugate the entries `i` and `i + 1` of a tuple by their product, and keep this product;
two letters `σᵢ⁻¹ σᵢ⁻¹` conjugate them by the inverse of the product.  Hence a twist region of
`2 j` equal letters conjugates the two entries by the `j`-th power of their product or of its
inverse.  In a group in which every sixth power is trivial, such as the symmetric group on three
letters, twelve equal letters therefore act trivially, and the action of the words
`Braid.TrivialJones.blockWord n` depends on `n` modulo `12` only.

## Main results

* `Braid.artinTuple_replicate_two_mul`: the action of `2 j` equal letters.
* `Braid.artinTuple_replicate_twelve_mul_add`: in a group with trivial sixth powers,
  `12 m + k` equal letters act as `k` of them.
* `Braid.TrivialJones.artinTuple_blockWord_twelve_mul`: on tuples of permutations of three
  letters, `blockWord (12 m)` acts as `blockWord 0`.
-/

namespace Braid

variable {G : Type*} [Group G] {n : ℕ}

/-- The element by which two equal letters conjugate the entries `i` and `i + 1` of a tuple:
the product of the two entries for the letter `σᵢ`, its inverse for `σᵢ⁻¹`. -/
def twistConj (a : Fin (n - 1) × Bool) (f : Fin n → G) : G :=
  cond a.2 (f (Burau.lo a.1) * f (Burau.hi a.1)) (f (Burau.lo a.1) * f (Burau.hi a.1))⁻¹

/-- Two equal letters conjugate the entries `i` and `i + 1` of a tuple by the product of these
entries, or by its inverse for a negative letter, and fix the other entries. -/
theorem artinTuple_pair (a : Fin (n - 1) × Bool) (f : Fin n → G) (k : Fin n) :
    artinTuple [a, a] f k =
      if k = Burau.lo a.1 ∨ k = Burau.hi a.1 then twistConj a f * f k * (twistConj a f)⁻¹
      else f k := by
  obtain ⟨i, s⟩ := a
  have hlh := Burau.lo_ne_hi i
  rw [artinTuple_cons]
  cases s
  · simp only [artinTuple_false, twistConj, cond_false]
    by_cases h1 : k = Burau.lo i
    · subst h1
      simp only [if_true, true_or, if_neg hlh.symm, if_neg hlh]
      group
    · by_cases h2 : k = Burau.hi i
      · subst h2
        simp only [if_true, or_true, if_neg hlh.symm, if_neg hlh]
        group
      · simp only [if_neg h1, if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩)]
  · simp only [artinTuple_true, twistConj, cond_true]
    by_cases h1 : k = Burau.lo i
    · subst h1
      simp only [if_true, true_or, if_neg hlh.symm, if_neg hlh]
      group
    · by_cases h2 : k = Burau.hi i
      · subst h2
        simp only [if_true, or_true, if_neg hlh.symm, if_neg hlh]
        group
      · simp only [if_neg h1, if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩)]

/-- Two equal letters keep the element by which they conjugate. -/
theorem twistConj_artinTuple_pair (a : Fin (n - 1) × Bool) (f : Fin n → G) :
    twistConj a (artinTuple [a, a] f) = twistConj a f := by
  have hlh := Burau.lo_ne_hi a.1
  have h : artinTuple [a, a] f (Burau.lo a.1) * artinTuple [a, a] f (Burau.hi a.1) =
      f (Burau.lo a.1) * f (Burau.hi a.1) := by
    rw [artinTuple_pair, artinTuple_pair, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    obtain ⟨i, s⟩ := a
    cases s
    · simp only [twistConj, cond_false]
      group
    · simp only [twistConj, cond_true]
      group
  unfold twistConj
  rw [h]

/-- **The action of a twist region**: `2 j` equal letters conjugate the entries `i` and `i + 1`
of a tuple by the `j`-th power of their product, or of its inverse for negative letters, and
fix the other entries. -/
theorem artinTuple_replicate_two_mul (a : Fin (n - 1) × Bool) (j : ℕ) (f : Fin n → G)
    (k : Fin n) :
    artinTuple (List.replicate (2 * j) a) f k =
      if k = Burau.lo a.1 ∨ k = Burau.hi a.1 then
        twistConj a f ^ j * f k * (twistConj a f ^ j)⁻¹
      else f k := by
  induction j generalizing f k with
  | zero => simp
  | succ j ih =>
    have e : List.replicate (2 * (j + 1)) a = List.replicate (2 * j) a ++ [a, a] := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, List.replicate_add]
      rfl
    rw [e, artinTuple_append, ih, twistConj_artinTuple_pair, artinTuple_pair]
    by_cases hk : k = Burau.lo a.1 ∨ k = Burau.hi a.1
    · simp only [if_pos hk, pow_succ]
      group
    · simp only [if_neg hk]

/-- In a group in which every sixth power is trivial, twelve equal letters act trivially on
tuples. -/
theorem artinTuple_replicate_twelve (hG : ∀ g : G, g ^ 6 = 1) (a : Fin (n - 1) × Bool)
    (f : Fin n → G) : artinTuple (List.replicate 12 a) f = f := by
  funext k
  rw [show 12 = 2 * 6 from rfl, artinTuple_replicate_two_mul, hG]
  simp

/-- In a group in which every sixth power is trivial, `12 m + k` equal letters act on tuples as
`k` of them. -/
theorem artinTuple_replicate_twelve_mul_add (hG : ∀ g : G, g ^ 6 = 1) (a : Fin (n - 1) × Bool)
    (m k : ℕ) (f : Fin n → G) :
    artinTuple (List.replicate (12 * m + k) a) f = artinTuple (List.replicate k a) f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 12 * (m + 1) + k = 12 + (12 * m + k) by ring, List.replicate_add, artinTuple_append,
      ih, artinTuple_replicate_twelve hG]

namespace TrivialJones

/-- Every permutation of three letters has a trivial sixth power. -/
theorem perm_three_pow_six (g : Equiv.Perm (Fin 3)) : g ^ 6 = 1 := by
  have h := pow_card_eq_one (x := g)
  rwa [Fintype.card_perm, Fintype.card_fin] at h

/-- **Periodicity.**  On tuples of permutations of three letters the word `blockWord (12 m)`
acts as the word `blockWord 0`. -/
theorem artinTuple_blockWord_twelve_mul (m : ℕ) (f : Fin 8 → Equiv.Perm (Fin 3)) :
    artinTuple (blockWord (12 * m)) f = artinTuple (blockWord 0) f := by
  simp only [blockWord, coreWord, artinTuple_append,
    artinTuple_replicate_twelve_mul_add perm_three_pow_six, Nat.zero_add]

end TrivialJones

end Braid

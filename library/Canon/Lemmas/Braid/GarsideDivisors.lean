import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.LeftCanonicalForm
import Mathlib.Data.Set.Finite.List

/-!
# Positive braids and the Garside element: word length, divisors, positive words, the centre

A positive braid `x` is a left divisor of the Garside element `Δ` when `x⁻¹ * Δ` is positive,
and a right divisor when `Δ * x⁻¹` is positive. This file collects what the lattice of positive
braids (`Canon.Lemmas.Braid.PositiveLattice`) says about these divisors, about the positive
words that represent `Δ`, and about the centre of the braid group, in the language of the braid
group. It starts with the elementary consequences of the word length on the positive braid
monoid.

## Word length and small cases of the positive braid monoid

Only the empty word represents the identity of the positive braid monoid `B_n⁺`, no element
other than the identity is invertible, and every element is represented by finitely many
positive words. The monoid is trivial for `n ≤ 1` and free on one generator for `n = 2`.
Through the permutation of a braid, distinct generators are distinct and neighbouring
generators do not commute. The generators are the atoms.

* `Braid.PositiveBraidMonoid.length_eq_of_mk_eq`, `Braid.PositiveBraidMonoid.mk_eq_one_iff`,
  `Braid.PositiveBraidMonoid.finite_setOf_mk_eq`: words of one element.
* `Braid.PositiveBraidMonoid.mul_eq_one_iff`: no invertible element besides the identity.
* `Braid.PositiveBraidMonoid.eq_one_of_le_one`, `Braid.PositiveBraidMonoid.eq_σ_pow_length`: at
  most two strands.
* `Braid.PositiveBraidMonoid.σ_injective`, `Braid.PositiveBraidMonoid.σ_mul_σ_ne`: the generators
  are distinct, and neighbours do not commute.
* `Braid.PositiveBraidMonoid.eq_one_or_eq_one_of_σ_eq_mul`,
  `Braid.PositiveBraidMonoid.exists_eq_σ_of_forall_eq_mul`: the atoms are the generators.

## Reduced words of a permutation

* `Garside.Perm.wordsOf`: the finite set of words of a given length in the adjacent
  transpositions with a given permutation.
* `Garside.Perm.reducedCount`, `Garside.Perm.card_wordsOf`: a recursion on the first letter
  for the number of reduced words, which the kernel evaluates for small permutations.

## Divisors of the Garside element

* `Braid.inv_mul_garside_mem_iff`: the left divisors of `Δ` are its right divisors.
* `Braid.card_divisors_garside`: there are `n!` of them.
* `Braid.eq_of_toPerm_eq_of_inv_mul_garside_mem`, `Braid.exists_toPerm_eq_of_perm`: a divisor of
  `Δ` is determined by its permutation, and every permutation occurs.
* `Braid.eq_garside_of_toPerm_eq_revPerm`: a positive braid of exponent sum `n (n - 1) / 2` whose
  permutation reverses the order of the points is `Δ`.
* `Braid.exists_lcm_of_mem`, `Braid.exists_gcd_of_mem`: least common right multiples and greatest
  common left divisors of positive braids.
* `Braid.exists_greatest_garside_zpow`: the greatest power of `Δ` that divides a braid.
* `Braid.PositiveBraidMonoid.dvd_iff_inv_mul_mem`, `Braid.PositiveBraidMonoid.card_dvd`,
  `Braid.PositiveBraidMonoid.dvd_iff_exists_mul_eq`, `Braid.PositiveBraidMonoid.exists_gcd`: the
  same facts inside the positive braid monoid.

## Positive words of the Garside element

A word in the Artin generators represents `Δ` exactly when it is a reduced word of the order
reversing permutation. So these words all have `n (n - 1) / 2` letters, and their number is the
number of reduced words of that permutation: two on three strands, sixteen on four and 768 on
five.

* `Braid.prod_map_σ_eq_garside_iff`: the words of the Garside element.
* `Braid.length_eq_of_prod_map_σ_eq_garside`: their length.
* `Braid.ncard_words_garside_five`: their number on five strands.
* `Braid.ncard_words_garside_eq_hook`: up to five strands their number is the one given by the
  hook length formula for a staircase.

## The centre

With at least three strands the centre of the braid group is the infinite cyclic group generated
by the full twist `Δ ^ 2`. The proof is Garside's. A central braid is `Δ ^ r * p` with `p`
positive and `r` greatest. The positive braid `p` commutes with the generators up to the flip of
their indices. If `p` is not trivial, then some generator divides it on the left; by Garside's
lemma on common multiples of two neighbouring generators the neighbours of a generator that
divides `p` divide `p`, so all generators do, and then `Δ` divides `p`, against the choice of
`r`. Hence the braid is a power of `Δ`, with an even exponent because `Δ` itself is not central.

* `Braid.inv_mul_mem_of_neighbour`: Garside's lemma for two neighbouring generators.
* `Braid.inv_mul_garside_mem_of_forall`: a positive braid that every generator divides on the
  left is divisible by `Δ`.
* `Braid.center_eq_zpowers_garside_sq`: the centre.
-/

/-! ### Word length and small cases of the positive braid monoid -/

namespace Braid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- Two positive words that represent the same element of the positive braid monoid have the
same number of letters. -/
theorem length_eq_of_mk_eq {u v : FreeMonoid (Fin (n - 1))} (h : mk n u = mk n v) :
    u.length = v.length := by
  have h1 := congrArg (length n) h
  rw [length_mk, length_mk] at h1
  exact Multiplicative.ofAdd.injective h1

/-- Only the empty word represents the identity of the positive braid monoid. -/
theorem mk_eq_one_iff {w : FreeMonoid (Fin (n - 1))} : mk n w = 1 ↔ w = 1 := by
  constructor
  · intro h
    have h1 : w.length = (1 : FreeMonoid (Fin (n - 1))).length :=
      length_eq_of_mk_eq (h.trans (map_one (mk n)).symm)
    rw [FreeMonoid.length_one] at h1
    exact FreeMonoid.length_eq_zero.1 h1
  · rintro rfl
    exact map_one _

/-- The identity is the only element of length zero. -/
theorem length_eq_one_iff {x : PositiveBraidMonoid n} : length n x = 1 ↔ x = 1 := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := mk_surjective n x
    rw [length_mk] at h
    have h1 : w.length = 0 := Multiplicative.ofAdd.injective h
    rw [mk_eq_one_iff]
    exact FreeMonoid.length_eq_zero.1 h1
  · rintro rfl
    exact map_one _

/-- A product in the positive braid monoid is the identity only if both factors are: no
element other than the identity has an inverse. -/
theorem mul_eq_one_iff {x y : PositiveBraidMonoid n} : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h
    have h1 : length n x * length n y = 1 := by rw [← map_mul, h, map_one]
    have h2 : Multiplicative.toAdd (length n x) + Multiplicative.toAdd (length n y) = 0 := by
      rw [← toAdd_mul, h1]
      rfl
    have hx : length n x = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      omega
    have hy : length n y = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_one]
      omega
    exact ⟨length_eq_one_iff.1 hx, length_eq_one_iff.1 hy⟩
  · rintro ⟨rfl, rfl⟩
    exact one_mul 1

/-- A generator of the positive braid monoid is not the identity. -/
theorem σ_ne_one (i : Fin (n - 1)) : σ i ≠ (1 : PositiveBraidMonoid n) := by
  intro h
  have h1 : length n (σ i) = 1 := length_eq_one_iff.2 h
  rw [length_σ] at h1
  exact absurd (Multiplicative.ofAdd.injective h1 : (1 : ℕ) = 0) one_ne_zero

/-- An element of the positive braid monoid is represented by finitely many positive words. -/
theorem finite_setOf_mk_eq (x : PositiveBraidMonoid n) : {w | mk n w = x}.Finite := by
  obtain ⟨w₀, rfl⟩ := mk_surjective n x
  refine Set.Finite.subset (List.finite_length_eq (Fin (n - 1)) w₀.length) ?_
  intro w hw
  exact length_eq_of_mk_eq hw

/-- With at most one strand there is no generator, and the positive braid monoid is trivial. -/
theorem eq_one_of_le_one (hn : n ≤ 1) (x : PositiveBraidMonoid n) : x = 1 := by
  obtain ⟨w, rfl⟩ := mk_surjective n x
  have hw : w = 1 := by
    induction w using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul a w _ => exact absurd a.isLt (by omega)
  rw [hw, map_one]

/-- On two strands every element of the positive braid monoid is a power of the single
generator, the exponent being its length. -/
theorem eq_σ_pow_length (x : PositiveBraidMonoid 2) :
    x = σ 0 ^ Multiplicative.toAdd (length 2 x) := by
  obtain ⟨w, rfl⟩ := mk_surjective 2 x
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih =>
    have ha : a = 0 := Fin.ext (by have := a.isLt; change a.val = 0; omega)
    subst ha
    rw [map_mul, map_mul, mk_of, length_σ, toAdd_mul, toAdd_ofAdd, pow_add, pow_one, ← ih]

/-- On two strands the word length is injective. -/
theorem length_two_injective : Function.Injective (length 2) := by
  intro x y h
  rw [eq_σ_pow_length x, eq_σ_pow_length y, h]

/-- On two strands the word length is surjective. -/
theorem length_two_surjective : Function.Surjective (length 2) := by
  intro k
  refine ⟨σ 0 ^ Multiplicative.toAdd k, ?_⟩
  rw [map_pow, length_σ, ← ofAdd_nsmul]
  simp

/-- The image in the symmetric group of a generator of the positive braid monoid is the
permutation of the Artin generator of the same index. -/
theorem toPerm_toBraidGroup_σ (i : Fin (n - 1)) :
    BraidGroup.toPerm n (toBraidGroup n (σ i)) = BraidGroup.toPerm n (BraidGroup.σ i) := by
  rw [toBraidGroup_σ]

/-- Generators of the positive braid monoid with distinct indices are distinct. -/
theorem σ_injective : Function.Injective (σ : Fin (n - 1) → PositiveBraidMonoid n) := by
  intro i j h
  have h1 := congrArg (fun x => BraidGroup.toPerm n (toBraidGroup n x)) h
  simp only [toPerm_toBraidGroup_σ] at h1
  have hi := i.isLt
  have h2 := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨i.val, by omega⟩).val) h1
  simp only [BraidGroup.toPerm_σ_apply_val] at h2
  have h3 := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨i.val + 1, by omega⟩).val) h1
  simp only [BraidGroup.toPerm_σ_apply_val] at h3
  apply Fin.ext
  split_ifs at h2 h3 <;> omega

/-- Neighbouring generators of the positive braid monoid do not commute. -/
theorem σ_mul_σ_ne {i j : Fin (n - 1)} (h : i.val + 1 = j.val) : σ i * σ j ≠ σ j * σ i := by
  intro h0
  have h1 := congrArg (fun x => BraidGroup.toPerm n (toBraidGroup n x)) h0
  simp only [map_mul, toPerm_toBraidGroup_σ] at h1
  have hj := j.isLt
  have h2 := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨i.val, by omega⟩).val) h1
  simp only [Equiv.Perm.mul_apply, BraidGroup.toPerm_σ_apply_val] at h2
  split_ifs at h2 <;> omega

/-- A generator of the positive braid monoid is an atom: in a factorisation of it one of the
two factors is the identity. -/
theorem eq_one_or_eq_one_of_σ_eq_mul {i : Fin (n - 1)} {a b : PositiveBraidMonoid n}
    (h : σ i = a * b) : a = 1 ∨ b = 1 := by
  have h1 : Multiplicative.toAdd (length n a) + Multiplicative.toAdd (length n b) = 1 := by
    rw [← toAdd_mul, ← map_mul, ← h, length_σ]
    rfl
  rcases Nat.eq_zero_or_pos (Multiplicative.toAdd (length n a)) with h2 | h2
  · exact Or.inl (length_eq_one_iff.1 (Multiplicative.toAdd.injective h2))
  · refine Or.inr (length_eq_one_iff.1 (Multiplicative.toAdd.injective ?_))
    rw [toAdd_one]
    omega

/-- An element of the positive braid monoid other than the identity has a generator as a left
factor. -/
theorem exists_eq_σ_mul {x : PositiveBraidMonoid n} (hx : x ≠ 1) : ∃ i y, x = σ i * y := by
  obtain ⟨w, rfl⟩ := mk_surjective n x
  induction w using FreeMonoid.inductionOn' with
  | one => exact absurd (map_one _) hx
  | of_mul i w _ => exact ⟨i, mk n w, by rw [map_mul, mk_of]⟩

/-- The atoms of the positive braid monoid are the generators: an element other than the
identity that is not a product of two elements other than the identity is a generator. -/
theorem exists_eq_σ_of_forall_eq_mul {x : PositiveBraidMonoid n} (hx : x ≠ 1)
    (h : ∀ a b, x = a * b → a = 1 ∨ b = 1) : ∃ i, x = σ i := by
  obtain ⟨i, y, hxy⟩ := exists_eq_σ_mul hx
  rcases h _ _ hxy with h1 | h1
  · exact absurd h1 (σ_ne_one i)
  · exact ⟨i, by rw [hxy, h1, mul_one]⟩

end PositiveBraidMonoid

end Braid

/-! ### Reduced words of a permutation -/

namespace Garside.Perm

open Equiv

variable {m : ℕ}

/-- The words of length `k` in the adjacent transpositions whose permutation is `v`. -/
def wordsOf (m : ℕ) : ℕ → Equiv.Perm (Fin (m + 1)) → Finset (List (Fin m))
  | 0, v => if v = 1 then {[]} else ∅
  | k + 1, v => Finset.univ.biUnion fun i : Fin m =>
      (wordsOf m k (adjSwap i * v)).image (List.cons i)

/-- Membership in `wordsOf`: the words of length `k` with permutation `v`. -/
theorem mem_wordsOf {k : ℕ} {v : Equiv.Perm (Fin (m + 1))} {w : List (Fin m)} :
    w ∈ wordsOf m k v ↔ w.length = k ∧ wordPerm w = v := by
  induction k generalizing v w with
  | zero =>
    unfold wordsOf
    split_ifs with hv
    · rw [Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl
        exact ⟨rfl, by rw [wordPerm_nil, hv]⟩
      · exact fun h => h.1
    · simp only [Finset.notMem_empty, List.length_eq_zero_iff, false_iff, not_and]
      rintro rfl h
      exact hv (by rw [← h, wordPerm_nil])
  | succ k ih =>
    unfold wordsOf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, w', hw', rfl⟩
      obtain ⟨h1, h2⟩ := ih.1 hw'
      refine ⟨by rw [List.length_cons, h1], ?_⟩
      rw [wordPerm_cons, h2, ← mul_assoc, adjSwap_mul_self, one_mul]
    · rintro ⟨h1, h2⟩
      rcases w with _ | ⟨i, w'⟩
      · simp at h1
      · refine ⟨i, w', ih.2 ⟨by simpa using h1, ?_⟩, rfl⟩
        rw [← h2, wordPerm_cons, ← mul_assoc, adjSwap_mul_self, one_mul]

/-- There is no word shorter than the number of inversions of its permutation. -/
theorem wordsOf_eq_empty {k : ℕ} {v : Equiv.Perm (Fin (m + 1))} (h : k < invCount v) :
    wordsOf m k v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨h1, h2⟩ := mem_wordsOf.1 hw
  have h3 := invCount_wordPerm_le w
  rw [h1, h2] at h3
  omega

/-- The number of words of length `k + 1` with permutation `v`, by their first letter. -/
theorem card_wordsOf_succ (k : ℕ) (v : Equiv.Perm (Fin (m + 1))) :
    (wordsOf m (k + 1) v).card = ∑ i : Fin m, (wordsOf m k (adjSwap i * v)).card := by
  have h1 : wordsOf m (k + 1) v = Finset.univ.biUnion fun i : Fin m =>
      (wordsOf m k (adjSwap i * v)).image (List.cons i) := by
    rw [wordsOf]
  rw [h1, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ (List.cons_injective)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwi hwj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hwi
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hwj
    exact hij (List.cons_eq_cons.1 hb).1.symm

/-- The recursion for the number of reduced words of a permutation with `k` inversions: sum
over the descents `i` of the inverse, the first letters, of the count for `adjSwap i * v`. -/
def reducedCount (m : ℕ) : ℕ → Equiv.Perm (Fin (m + 1)) → ℕ
  | 0, _ => 1
  | k + 1, v => ∑ i : Fin m,
      if v⁻¹ i.succ < v⁻¹ i.castSucc then reducedCount m k (adjSwap i * v) else 0

/-- A permutation without inversions is the identity. -/
theorem eq_one_of_invCount_eq_zero {v : Equiv.Perm (Fin (m + 1))} (h : invCount v = 0) :
    v = 1 := by
  obtain ⟨w, rfl, hw⟩ := exists_isReduced v
  rw [IsReduced, h] at hw
  rw [List.length_eq_zero_iff.1 hw.symm, wordPerm_nil]

/-- The number of reduced words of a permutation with `k` inversions is given by the
recursion. -/
theorem card_wordsOf {k : ℕ} {v : Equiv.Perm (Fin (m + 1))} (h : invCount v = k) :
    (wordsOf m k v).card = reducedCount m k v := by
  induction k generalizing v with
  | zero =>
    rw [wordsOf, if_pos (eq_one_of_invCount_eq_zero h), reducedCount, Finset.card_singleton]
  | succ k ih =>
    rw [card_wordsOf_succ, reducedCount]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have h1 := invCount_adjSwap_mul_of_gt hi
      exact ih (by omega)
    · have h2 : v⁻¹ i.castSucc < v⁻¹ i.succ := by
        refine lt_of_le_of_ne (not_lt.1 hi) ?_
        intro he
        have h3 := (v⁻¹).injective he
        simp [Fin.ext_iff] at h3
      have h1 := invCount_adjSwap_mul_of_lt h2
      rw [wordsOf_eq_empty (by omega), Finset.card_empty]

/-- The order reversing permutation of three points has two reduced words. -/
theorem reducedCount_revPerm_two : reducedCount 2 3 Fin.revPerm = 2 := by
  decide +kernel

/-- The order reversing permutation of four points has sixteen reduced words. -/
theorem reducedCount_revPerm_three : reducedCount 3 6 Fin.revPerm = 16 := by
  decide +kernel

/-- The order reversing permutation of five points has 768 reduced words. -/
theorem reducedCount_revPerm_four : reducedCount 4 10 Fin.revPerm = 768 := by
  decide +kernel

end Garside.Perm

open Garside.Perm

namespace Braid

/-! ### Divisors of the Garside element -/

variable {n : ℕ}

/-- Conjugation by the Garside element keeps positive braids positive. -/
theorem garside_inv_mul_mul_garside_mem {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    (garside n)⁻¹ * x * garside n ∈ positiveSubmonoid n := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [garside_inv_mul_σ_mul_garside]
    exact σ_mem_positiveSubmonoid _
  | one => simp
  | mul y z _ _ hy hz =>
    have h : (garside n)⁻¹ * (y * z) * garside n =
        ((garside n)⁻¹ * y * garside n) * ((garside n)⁻¹ * z * garside n) := by group
    rw [h]
    exact Submonoid.mul_mem _ hy hz

/-- Conjugation by the inverse of the Garside element keeps positive braids positive. -/
theorem garside_mul_mul_garside_inv_mem {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    garside n * x * (garside n)⁻¹ ∈ positiveSubmonoid n := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [garside_mul_σ, mul_inv_cancel_right]
    exact σ_mem_positiveSubmonoid _
  | one => simp
  | mul y z _ _ hy hz =>
    have h : garside n * (y * z) * (garside n)⁻¹ =
        (garside n * y * (garside n)⁻¹) * (garside n * z * (garside n)⁻¹) := by group
    rw [h]
    exact Submonoid.mul_mem _ hy hz

/-- The left divisors of the Garside element are its right divisors: `x⁻¹ * Δ` is positive
exactly when `Δ * x⁻¹` is. -/
theorem inv_mul_garside_mem_iff (x : BraidGroup n) :
    x⁻¹ * garside n ∈ positiveSubmonoid n ↔ garside n * x⁻¹ ∈ positiveSubmonoid n := by
  constructor
  · intro h
    have h1 := garside_mul_mul_garside_inv_mem h
    have h2 : garside n * (x⁻¹ * garside n) * (garside n)⁻¹ = garside n * x⁻¹ := by group
    rwa [h2] at h1
  · intro h
    have h1 := garside_inv_mul_mul_garside_mem h
    have h2 : (garside n)⁻¹ * (garside n * x⁻¹) * garside n = x⁻¹ * garside n := by group
    rwa [h2] at h1

/-- A braid has a positive right complement into the Garside element exactly when `x⁻¹ * Δ` is
positive. -/
theorem exists_mul_eq_garside_iff (x : BraidGroup n) :
    (∃ y ∈ positiveSubmonoid n, x * y = garside n) ↔ x⁻¹ * garside n ∈ positiveSubmonoid n := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h, inv_mul_cancel_left]
    exact hy
  · intro h
    exact ⟨_, h, mul_inv_cancel_left _ _⟩

/-- A braid has a positive left complement into the Garside element exactly when `Δ * x⁻¹` is
positive. -/
theorem exists_mul_eq_garside_iff' (x : BraidGroup n) :
    (∃ y ∈ positiveSubmonoid n, y * x = garside n) ↔ garside n * x⁻¹ ∈ positiveSubmonoid n := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h, mul_inv_cancel_right]
    exact hy
  · intro h
    exact ⟨_, h, inv_mul_cancel_right _ _⟩

/-- With at least two strands, among the powers of the Garside element that divide a braid on
the left with a positive quotient there is a greatest one. -/
theorem exists_greatest_garside_zpow (hn : 2 ≤ n) (β : BraidGroup n) :
    ∃ r : ℤ, (garside n ^ r)⁻¹ * β ∈ positiveSubmonoid n ∧
      ∀ s : ℤ, (garside n ^ s)⁻¹ * β ∈ positiveSubmonoid n → s ≤ r :=
  (summitHyp n hn).isGarside.exists_greatest_zpow_prefix β

/-- A positive braid divides the fundamental element of the lattice of positive braids exactly
when its quotient into the Garside element is positive. -/
theorem dvd_fundamental_iff_inv_mul_garside_mem {m : ℕ} (x : positiveSubmonoid (m + 1)) :
    x ∣ fundamental (posGen m) ↔
      (x : BraidGroup (m + 1))⁻¹ * garside (m + 1) ∈ positiveSubmonoid (m + 1) := by
  rw [positiveSubmonoid_dvd_iff, fundamental_posGen]
  rfl

/-- With no strand every braid is trivial, so the trivial braid is the only divisor of the
Garside element. -/
theorem garside_zero_eq_one : garside 0 = 1 :=
  (BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _

/-- There are `n!` positive braids that divide the Garside element on `n` strands. -/
theorem card_divisors_garside (n : ℕ) :
    Nat.card {x : BraidGroup n //
      x ∈ positiveSubmonoid n ∧ x⁻¹ * garside n ∈ positiveSubmonoid n} = n.factorial := by
  rcases n with _ | m
  · have h0 : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    have h1 : Unique {x : BraidGroup 0 //
        x ∈ positiveSubmonoid 0 ∧ x⁻¹ * garside 0 ∈ positiveSubmonoid 0} :=
      ⟨⟨⟨1, one_mem _, by rw [Subsingleton.elim ((1 : BraidGroup 0)⁻¹ * garside 0) 1]
                          exact one_mem _⟩⟩,
        fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Nat.card_unique]
    rfl
  · rw [← (garsideSystem_positive m).toBraidSystem.card_dvd_fundamental]
    exact Nat.card_congr
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, (dvd_fundamental_iff_inv_mul_garside_mem _).2 x.2.2⟩
        invFun := fun y => ⟨y.1.1, y.1.2, (dvd_fundamental_iff_inv_mul_garside_mem _).1 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Two positive braids that divide the Garside element and have the same permutation are
equal. -/
theorem eq_of_toPerm_eq_of_inv_mul_garside_mem {x y : BraidGroup n}
    (hx : x ∈ positiveSubmonoid n) (hx' : x⁻¹ * garside n ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) (hy' : y⁻¹ * garside n ∈ positiveSubmonoid n)
    (h : BraidGroup.toPerm n x = BraidGroup.toPerm n y) : x = y := by
  rcases n with _ | m
  · exact (BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _
  · have hs := (garsideSystem_positive m).toBraidSystem
    obtain ⟨u, hu⟩ := hs.dvd_fundamental_iff.1
      ((dvd_fundamental_iff_inv_mul_garside_mem ⟨x, hx⟩).2 hx')
    obtain ⟨v, hv⟩ := hs.dvd_fundamental_iff.1
      ((dvd_fundamental_iff_inv_mul_garside_mem ⟨y, hy⟩).2 hy')
    have h1 : posPerm m ⟨x, hx⟩ = u := by rw [← hu, hs.perm_permBraid]
    have h2 : posPerm m ⟨y, hy⟩ = v := by rw [← hv, hs.perm_permBraid]
    have h3 : u = v := by
      rw [← h1, ← h2]
      exact h
    have h4 : (⟨x, hx⟩ : positiveSubmonoid (m + 1)) = ⟨y, hy⟩ := by rw [← hu, ← hv, h3]
    exact congrArg Subtype.val h4

/-- Every permutation is the permutation of a positive braid that divides the Garside
element. -/
theorem exists_toPerm_eq_of_perm (v : Equiv.Perm (Fin n)) :
    ∃ x ∈ positiveSubmonoid n, x⁻¹ * garside n ∈ positiveSubmonoid n ∧
      BraidGroup.toPerm n x = v := by
  rcases n with _ | m
  · refine ⟨1, one_mem _, ?_, Subsingleton.elim _ _⟩
    rw [garside_zero_eq_one, inv_one, one_mul]
    exact one_mem _
  · have hs := (garsideSystem_positive m).toBraidSystem
    refine ⟨(permBraid (posGen m) v : positiveSubmonoid (m + 1)), (permBraid (posGen m) v).2,
      (dvd_fundamental_iff_inv_mul_garside_mem _).1 (hs.dvd_fundamental_iff.2 ⟨v, rfl⟩), ?_⟩
    exact hs.perm_permBraid v

/-- A positive braid on `n` strands of exponent sum `n (n - 1) / 2` whose permutation reverses
the order of the points is the Garside element. -/
theorem eq_garside_of_toPerm_eq_revPerm {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (hp : BraidGroup.toPerm n x = Fin.revPerm)
    (hl : Multiplicative.toAdd (BraidGroup.exponentSum n x) = ((n * (n - 1) / 2 : ℕ) : ℤ)) :
    x = garside n := by
  rcases n with _ | m
  · exact (BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _
  · have hs := (garsideSystem_positive m).toBraidSystem
    have h1 : posPerm m ⟨x, hx⟩ = Fin.revPerm := hp
    have h2 : posLen m ⟨x, hx⟩ = invCount (posPerm m ⟨x, hx⟩) := by
      rw [h1]
      have h3 := two_mul_invCount_revPerm (m := m)
      have h4 : posLen m ⟨x, hx⟩ = (m + 1) * (m + 1 - 1) / 2 := by
        unfold posLen
        rw [hl]
        rfl
      rw [h4, Nat.add_sub_cancel]
      omega
    obtain ⟨v, hv⟩ := hs.mem_range_permBraid_iff.2 h2
    have h5 : v = Fin.revPerm := by rw [← h1, ← hv, hs.perm_permBraid]
    rw [← fundamental_posGen]
    have h6 : (⟨x, hx⟩ : positiveSubmonoid (m + 1)) = fundamental (posGen m) := by
      rw [← hv, h5]
      rfl
    exact congrArg Subtype.val h6

/-- Two positive braids have a least common right multiple among positive braids. -/
theorem exists_lcm_of_mem {x y : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) :
    ∃ l ∈ positiveSubmonoid n, x⁻¹ * l ∈ positiveSubmonoid n ∧ y⁻¹ * l ∈ positiveSubmonoid n ∧
      ∀ z, x⁻¹ * z ∈ positiveSubmonoid n → y⁻¹ * z ∈ positiveSubmonoid n →
        l⁻¹ * z ∈ positiveSubmonoid n := by
  rcases n with _ | m
  · have h0 : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    refine ⟨1, one_mem _, ?_, ?_, fun z _ _ => ?_⟩ <;>
    · rw [Subsingleton.elim (_ * _) (1 : BraidGroup 0)]
      exact one_mem _
  · obtain ⟨l, hxl, hyl, hl⟩ := (garsideSystem_positive m).exists_lcm ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨l, l.2, (positiveSubmonoid_dvd_iff _ _).1 hxl, (positiveSubmonoid_dvd_iff _ _).1 hyl,
      fun z hxz hyz => ?_⟩
    have hz : z ∈ positiveSubmonoid (m + 1) := by
      have h1 := Submonoid.mul_mem _ hx hxz
      rwa [mul_inv_cancel_left] at h1
    exact (positiveSubmonoid_dvd_iff l ⟨z, hz⟩).1
      (hl ⟨z, hz⟩ ((positiveSubmonoid_dvd_iff _ _).2 hxz) ((positiveSubmonoid_dvd_iff _ _).2 hyz))

/-- Two positive braids have a greatest common left divisor among positive braids. -/
theorem exists_gcd_of_mem {x y : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (hy : y ∈ positiveSubmonoid n) :
    ∃ d ∈ positiveSubmonoid n, d⁻¹ * x ∈ positiveSubmonoid n ∧ d⁻¹ * y ∈ positiveSubmonoid n ∧
      ∀ z ∈ positiveSubmonoid n, z⁻¹ * x ∈ positiveSubmonoid n →
        z⁻¹ * y ∈ positiveSubmonoid n → z⁻¹ * d ∈ positiveSubmonoid n := by
  rcases n with _ | m
  · have h0 : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    refine ⟨1, one_mem _, ?_, ?_, fun z _ _ _ => ?_⟩ <;>
    · rw [Subsingleton.elim (_ * _) (1 : BraidGroup 0)]
      exact one_mem _
  · obtain ⟨d, hdx, hdy, hd⟩ := (garsideSystem_positive m).exists_gcd ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨d, d.2, (positiveSubmonoid_dvd_iff _ _).1 hdx, (positiveSubmonoid_dvd_iff _ _).1 hdy,
      fun z hz hzx hzy => ?_⟩
    exact (positiveSubmonoid_dvd_iff ⟨z, hz⟩ d).1
      (hd ⟨z, hz⟩ ((positiveSubmonoid_dvd_iff ⟨z, hz⟩ ⟨x, hx⟩).2 hzx)
        ((positiveSubmonoid_dvd_iff ⟨z, hz⟩ ⟨y, hy⟩).2 hzy))

/-! ### Positive words of the Garside element -/

/-- The product of a word in the generators of the submonoid of positive braids is the product
of the word in the Artin generators. -/
theorem coe_prod_map_posGen {m : ℕ} (w : List (Fin m)) :
    (((w.map (posGen m)).prod : positiveSubmonoid (m + 1)) : BraidGroup (m + 1)) =
      (w.map (BraidGroup.σ (n := m + 1))).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Submonoid.coe_mul, ih]
    rfl

/-- A word in the Artin generators represents the Garside element exactly when it is a reduced
word of the order reversing permutation. -/
theorem prod_map_σ_eq_garside_iff {m : ℕ} (w : List (Fin m)) :
    (w.map (BraidGroup.σ (n := m + 1))).prod = garside (m + 1) ↔
      w ∈ wordsOf m (invCount (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) Fin.revPerm := by
  have hs := (garsideSystem_positive m).toBraidSystem
  rw [mem_wordsOf, ← coe_prod_map_posGen, ← fundamental_posGen]
  constructor
  · intro h
    have h1 : (w.map (posGen m)).prod = fundamental (posGen m) := Subtype.ext h
    have h2 := hs.len_prod w
    have h3 := hs.perm_prod w
    rw [h1] at h2 h3
    refine ⟨?_, ?_⟩
    · rw [← h2]
      exact hs.len_permBraid Fin.revPerm
    · rw [← h3]
      exact hs.perm_permBraid Fin.revPerm
  · rintro ⟨h1, h2⟩
    have h3 : Garside.Perm.IsReduced w := by rw [Garside.Perm.IsReduced, h2, h1]
    have h4 := permBraid_wordPerm hs.toBraidRel h3
    rw [h2] at h4
    exact congrArg Subtype.val h4.symm

/-- The positive words that represent the Garside element on `n` strands have `n (n - 1) / 2`
letters. -/
theorem length_eq_of_prod_map_σ_eq_garside {n : ℕ} {w : List (Fin (n - 1))}
    (h : (w.map BraidGroup.σ).prod = garside n) : w.length = n * (n - 1) / 2 := by
  have h1 := toAdd_exponentSum_prod_map_σ w
  rw [h, toAdd_exponentSum_garside] at h1
  exact_mod_cast h1.symm

/-- The number of positive words that represent the Garside element on `m + 1` strands is the
number of reduced words of the order reversing permutation. -/
theorem ncard_words_garside (m : ℕ) :
    Set.ncard {w : List (Fin m) | (w.map (BraidGroup.σ (n := m + 1))).prod = garside (m + 1)} =
      reducedCount m (invCount (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) Fin.revPerm := by
  have h : {w : List (Fin m) | (w.map (BraidGroup.σ (n := m + 1))).prod = garside (m + 1)} =
      ↑(wordsOf m (invCount (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) Fin.revPerm) := by
    ext w
    exact prod_map_σ_eq_garside_iff w
  rw [h, Set.ncard_coe_finset, card_wordsOf rfl]

/-- The Garside element on three strands is represented by two positive words. -/
theorem ncard_words_garside_three :
    Set.ncard {w : List (Fin 2) | (w.map (BraidGroup.σ (n := 3))).prod = garside 3} = 2 := by
  have h : invCount (Fin.revPerm : Equiv.Perm (Fin (2 + 1))) = 3 := by
    have := two_mul_invCount_revPerm (m := 2)
    omega
  rw [ncard_words_garside 2, h]
  exact reducedCount_revPerm_two

/-- The Garside element on four strands is represented by sixteen positive words. -/
theorem ncard_words_garside_four :
    Set.ncard {w : List (Fin 3) | (w.map (BraidGroup.σ (n := 4))).prod = garside 4} = 16 := by
  have h : invCount (Fin.revPerm : Equiv.Perm (Fin (3 + 1))) = 6 := by
    have := two_mul_invCount_revPerm (m := 3)
    omega
  rw [ncard_words_garside 3, h]
  exact reducedCount_revPerm_three

/-- The Garside element on five strands is represented by 768 positive words. -/
theorem ncard_words_garside_five :
    Set.ncard {w : List (Fin 4) | (w.map (BraidGroup.σ (n := 5))).prod = garside 5} = 768 := by
  have h : invCount (Fin.revPerm : Equiv.Perm (Fin (4 + 1))) = 10 := by
    have := two_mul_invCount_revPerm (m := 4)
    omega
  rw [ncard_words_garside 4, h]
  exact reducedCount_revPerm_four

/-- For at most five strands the number of positive words that represent the Garside element on
`m + 1` strands is the number that the hook length formula gives for the staircase with rows of
`m, m - 1, …, 1` boxes: `(m (m + 1) / 2)!` divided by `1 ^ m * 3 ^ (m - 1) * ⋯ * (2 m - 1) ^ 1`. -/
theorem ncard_words_garside_eq_hook {m : ℕ} (hm : m ≤ 4) :
    Set.ncard {w : List (Fin m) | (w.map (BraidGroup.σ (n := m + 1))).prod = garside (m + 1)} =
      ((m + 1) * m / 2).factorial / ∏ k ∈ Finset.range m, (2 * k + 1) ^ (m - k) := by
  obtain rfl | rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  · have h : invCount (Fin.revPerm : Equiv.Perm (Fin (0 + 1))) = 0 := by
      have := two_mul_invCount_revPerm (m := 0)
      omega
    rw [ncard_words_garside 0, h]
    decide +kernel
  · have h : invCount (Fin.revPerm : Equiv.Perm (Fin (1 + 1))) = 1 := by
      have := two_mul_invCount_revPerm (m := 1)
      omega
    rw [ncard_words_garside 1, h]
    decide +kernel
  · rw [ncard_words_garside_three]
    decide +kernel
  · rw [ncard_words_garside_four]
    decide +kernel
  · rw [ncard_words_garside_five]
    decide +kernel

/-- The two positive words that represent the Garside element on three strands. -/
theorem words_garside_three (w : List (Fin 2)) :
    (w.map (BraidGroup.σ (n := 3))).prod = garside 3 ↔ w = [0, 1, 0] ∨ w = [1, 0, 1] := by
  have h : invCount (Fin.revPerm : Equiv.Perm (Fin (2 + 1))) = 3 := by
    have := two_mul_invCount_revPerm (m := 2)
    omega
  have h2 : wordsOf 2 3 Fin.revPerm = {[0, 1, 0], [1, 0, 1]} := by decide +kernel
  rw [prod_map_σ_eq_garside_iff, h, h2, Finset.mem_insert, Finset.mem_singleton]

/-! ### The centre of the braid group -/

/-- **Garside's lemma** for two neighbouring generators, in the braid group: a braid that both
`σ i` and `σ j`, with `j = i + 1`, divide on the left with positive quotients is divisible on the
left by `σ i * σ j * σ i` with a positive quotient. -/
theorem inv_mul_mem_of_neighbour {i j : Fin (n - 1)} (h : i.val + 1 = j.val) {X : BraidGroup n}
    (hi : (BraidGroup.σ i)⁻¹ * X ∈ positiveSubmonoid n)
    (hj : (BraidGroup.σ j)⁻¹ * X ∈ positiveSubmonoid n) :
    (BraidGroup.σ i * BraidGroup.σ j * BraidGroup.σ i)⁻¹ * X ∈ positiveSubmonoid n := by
  rw [← mrange_toBraidGroup] at hi hj ⊢
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hab : PositiveBraidMonoid.σ i * a = PositiveBraidMonoid.σ j * b := by
    apply PositiveBraidMonoid.injective_of_map_σ (PositiveBraidMonoid.toBraidGroup n)
      PositiveBraidMonoid.toBraidGroup_σ
    rw [map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_σ, PositiveBraidMonoid.toBraidGroup_σ,
      ha, hb, mul_inv_cancel_left, mul_inv_cancel_left]
  obtain ⟨(Z : PositiveBraidMonoid n), hX, -⟩ :=
    (PositiveBraidMonoid.isArtinRel n).of_mul_eq_of_mul i j a b hab
  rw [(Garside.IsArtinRel.artinCompl_near (m := n - 1) h).1] at hX
  have hX' : a = PositiveBraidMonoid.σ j * PositiveBraidMonoid.σ i * Z := hX
  refine ⟨Z, ?_⟩
  have h1 : X = BraidGroup.σ i * PositiveBraidMonoid.toBraidGroup n a := by
    rw [ha, mul_inv_cancel_left]
  rw [h1, hX', map_mul, map_mul, PositiveBraidMonoid.toBraidGroup_σ,
    PositiveBraidMonoid.toBraidGroup_σ]
  group

/-- Let `p` be a braid such that every generator can be moved across `p` from the left to the
right, becoming a generator again. If a generator divides `p` on the left with a positive
quotient, then so do its neighbours. -/
theorem inv_mul_mem_of_neighbour_of_comm {p : BraidGroup n}
    (hH : ∀ i : Fin (n - 1), ∃ i' : Fin (n - 1), BraidGroup.σ i * p = p * BraidGroup.σ i')
    {j k : Fin (n - 1)} (hjk : j.val + 1 = k.val ∨ k.val + 1 = j.val)
    (hj : (BraidGroup.σ j)⁻¹ * p ∈ positiveSubmonoid n) :
    (BraidGroup.σ k)⁻¹ * p ∈ positiveSubmonoid n := by
  obtain ⟨j', hj'⟩ := hH j
  obtain ⟨k', hk'⟩ := hH k
  have hX1 : (BraidGroup.σ k)⁻¹ * (BraidGroup.σ k * BraidGroup.σ j * p) ∈
      positiveSubmonoid n := by
    have h1 : (BraidGroup.σ k)⁻¹ * (BraidGroup.σ k * BraidGroup.σ j * p) =
        BraidGroup.σ j * (BraidGroup.σ j * ((BraidGroup.σ j)⁻¹ * p)) := by group
    rw [h1]
    exact Submonoid.mul_mem _ (σ_mem_positiveSubmonoid j)
      (Submonoid.mul_mem _ (σ_mem_positiveSubmonoid j) hj)
  have hX2 : (BraidGroup.σ j)⁻¹ * (BraidGroup.σ k * BraidGroup.σ j * p) ∈
      positiveSubmonoid n := by
    have h1 : (BraidGroup.σ j)⁻¹ * (BraidGroup.σ k * BraidGroup.σ j * p) =
        (BraidGroup.σ j)⁻¹ * p * (BraidGroup.σ k' * BraidGroup.σ j') := by
      rw [mul_assoc (BraidGroup.σ k), hj', ← mul_assoc (BraidGroup.σ k), hk']
      group
    rw [h1]
    exact Submonoid.mul_mem _ hj
      (Submonoid.mul_mem _ (σ_mem_positiveSubmonoid k') (σ_mem_positiveSubmonoid j'))
  have h3 : (BraidGroup.σ k * BraidGroup.σ j * BraidGroup.σ k)⁻¹ *
      (BraidGroup.σ k * BraidGroup.σ j * p) ∈ positiveSubmonoid n := by
    rcases hjk with h | h
    · rw [← BraidGroup.σ_braid h]
      exact inv_mul_mem_of_neighbour h hX2 hX1
    · exact inv_mul_mem_of_neighbour h hX1 hX2
  have h4 : (BraidGroup.σ k * BraidGroup.σ j * BraidGroup.σ k)⁻¹ *
      (BraidGroup.σ k * BraidGroup.σ j * p) = (BraidGroup.σ k)⁻¹ * p := by group
  rwa [h4] at h3

/-- Let `p` be a braid such that every generator can be moved across `p` from the left to the
right, becoming a generator again. If one generator divides `p` on the left with a positive
quotient, then every generator does. -/
theorem forall_inv_mul_mem_of_comm {p : BraidGroup n}
    (hH : ∀ i : Fin (n - 1), ∃ i' : Fin (n - 1), BraidGroup.σ i * p = p * BraidGroup.σ i')
    {j : Fin (n - 1)} (hj : (BraidGroup.σ j)⁻¹ * p ∈ positiveSubmonoid n) (k : Fin (n - 1)) :
    (BraidGroup.σ k)⁻¹ * p ∈ positiveSubmonoid n := by
  have key : ∀ (d : ℕ) (k : Fin (n - 1)), k.val + d = j.val ∨ j.val + d = k.val →
      (BraidGroup.σ k)⁻¹ * p ∈ positiveSubmonoid n := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkj : k = j := Fin.ext (by omega)
      rw [hkj]
      exact hj
    | succ d ih =>
      intro k hk
      rcases hk with hk | hk
      · have hlt : k.val + 1 < n - 1 := by have := j.isLt; omega
        exact inv_mul_mem_of_neighbour_of_comm hH (j := ⟨k.val + 1, hlt⟩) (k := k)
          (Or.inr rfl) (ih ⟨k.val + 1, hlt⟩ (Or.inl (by change k.val + 1 + d = j.val; omega)))
      · have hlt : k.val - 1 < n - 1 := by have := k.isLt; omega
        exact inv_mul_mem_of_neighbour_of_comm hH (j := ⟨k.val - 1, hlt⟩) (k := k)
          (Or.inl (by change k.val - 1 + 1 = k.val; omega))
          (ih ⟨k.val - 1, hlt⟩ (Or.inr (by change j.val + d = k.val - 1; omega)))
  rcases Nat.le_total k.val j.val with h | h
  · exact key (j.val - k.val) k (Or.inl (by omega))
  · exact key (k.val - j.val) k (Or.inr (by omega))

/-- A positive braid that every generator divides on the left, with positive quotients, is
divisible on the left by the Garside element, with a positive quotient. -/
theorem inv_mul_garside_mem_of_forall {m : ℕ} {p : BraidGroup (m + 1)}
    (hp : p ∈ positiveSubmonoid (m + 1))
    (h : ∀ k : Fin m, (BraidGroup.σ (n := m + 1) k)⁻¹ * p ∈ positiveSubmonoid (m + 1)) :
    (garside (m + 1))⁻¹ * p ∈ positiveSubmonoid (m + 1) := by
  have hs := garsideSystem_positive m
  have hb := hs.toBraidSystem
  obtain ⟨d, hdp, hdΔ, hd⟩ := hs.exists_gcd (⟨p, hp⟩ : positiveSubmonoid (m + 1))
    (fundamental (posGen m))
  obtain ⟨v, hv⟩ := hb.dvd_fundamental_iff.1 hdΔ
  have hgen : ∀ k : Fin m, posGen m k ∣ d := fun k =>
    hd _ ((positiveSubmonoid_dvd_iff (posGen m k) ⟨p, hp⟩).2 (h k)) (hb.gen_dvd_fundamental k)
  have hdesc : ∀ k : Fin m, v⁻¹ k.succ < v⁻¹ k.castSucc := by
    intro k
    obtain ⟨y, hy⟩ := hgen k
    rw [← hv] at hy
    obtain ⟨u, hu⟩ := (hb.mem_range_of_mul_mem_range (a := posGen m k) (b := y) ⟨v, hy⟩).2
    have h1 : v = adjSwap k * u := by
      have h2 := congrArg (posPerm m) hy
      rw [hb.perm_permBraid, map_mul, hb.perm_gen, ← hu, hb.perm_permBraid] at h2
      exact h2
    have h3 : invCount v = 1 + invCount u := by
      have h2 := congrArg (posLen m) hy
      rw [hb.len_permBraid, hb.len_mul, hb.len_gen, ← hu, hb.len_permBraid] at h2
      exact h2
    have h4 : adjSwap k * v = u := by rw [h1, ← mul_assoc, adjSwap_mul_self, one_mul]
    have h5 : ¬ v⁻¹ k.castSucc < v⁻¹ k.succ := by
      intro hlt
      have h6 := invCount_adjSwap_mul_of_lt hlt
      rw [h4] at h6
      omega
    refine lt_of_le_of_ne (not_lt.1 h5) ?_
    intro he
    have h7 := (v⁻¹).injective he
    simp [Fin.ext_iff] at h7
  have hv' : v = Fin.revPerm := by
    have h1 : Fin.revPerm * v⁻¹ = 1 := by
      apply eq_one_of_forall_lt
      intro k
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      exact hdesc k
    exact (mul_inv_eq_one.1 h1).symm
  have hd' : d = fundamental (posGen m) := by
    rw [← hv, hv']
    rfl
  rw [hd'] at hdp
  have h2 := (positiveSubmonoid_dvd_iff (fundamental (posGen m)) ⟨p, hp⟩).1 hdp
  rw [fundamental_posGen] at h2
  exact h2

/-- A power of the Garside element can be moved across a generator, which becomes a generator
again. -/
theorem exists_garside_zpow_mul_σ (r : ℤ) :
    ∀ i : Fin (n - 1), ∃ i' : Fin (n - 1),
      garside n ^ r * BraidGroup.σ i = BraidGroup.σ i' * garside n ^ r := by
  induction r using Int.induction_on with
  | zero => exact fun i => ⟨i, by simp⟩
  | succ r ih =>
    intro i
    obtain ⟨i', hi'⟩ := ih i.rev
    refine ⟨i', ?_⟩
    rw [zpow_add_one, mul_assoc, garside_mul_σ, ← mul_assoc, hi', mul_assoc]
  | pred r ih =>
    intro i
    obtain ⟨i', hi'⟩ := ih i.rev
    refine ⟨i', ?_⟩
    have h1 : (garside n)⁻¹ * BraidGroup.σ i = BraidGroup.σ i.rev * (garside n)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, σ_mul_garside, inv_mul_cancel_left]
    rw [zpow_sub_one, mul_assoc, h1, ← mul_assoc, hi', mul_assoc]

/-- With at least three strands the Garside element is not central. -/
theorem garside_notMem_center (hn : 3 ≤ n) : garside n ∉ Subgroup.center (BraidGroup n) := by
  intro hc
  rw [Subgroup.mem_center_iff] at hc
  have h0 : 0 < n - 1 := by omega
  have h1 := hc (BraidGroup.σ ⟨0, h0⟩)
  rw [σ_mul_garside] at h1
  have h2 : (⟨0, h0⟩ : Fin (n - 1)).rev = ⟨0, h0⟩ :=
    BraidGroup.σ_injective n (mul_left_cancel h1)
  have h3 := congrArg Fin.val h2
  rw [Fin.val_rev] at h3
  simp only at h3
  omega

/-- With at least three strands every central braid is a power of the full twist. -/
theorem mem_zpowers_garside_sq_of_mem_center (hn : 3 ≤ n) {z : BraidGroup n}
    (hz : z ∈ Subgroup.center (BraidGroup n)) : z ∈ Subgroup.zpowers (garside n ^ 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r, hr, hmax⟩ := exists_greatest_garside_zpow (by omega) z
  have hzc := Subgroup.mem_center_iff.1 hz
  have hH : ∀ i : Fin (m + 1 - 1), ∃ i' : Fin (m + 1 - 1),
      BraidGroup.σ i * ((garside (m + 1) ^ r)⁻¹ * z) =
        (garside (m + 1) ^ r)⁻¹ * z * BraidGroup.σ i' := by
    intro i
    obtain ⟨i', hi'⟩ := exists_garside_zpow_mul_σ (n := m + 1) r i
    refine ⟨i', ?_⟩
    have h1 : BraidGroup.σ i * (garside (m + 1) ^ r)⁻¹ =
        (garside (m + 1) ^ r)⁻¹ * BraidGroup.σ i' := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hi', inv_mul_cancel_left]
    rw [← mul_assoc, h1, mul_assoc, mul_assoc, hzc]
  by_cases hp1 : (garside (m + 1) ^ r)⁻¹ * z = 1
  · have hzr : z = garside (m + 1) ^ r := by
      rw [inv_mul_eq_one] at hp1
      exact hp1.symm
    rcases Int.even_or_odd' r with ⟨k, rfl | rfl⟩
    · rw [hzr, zpow_mul, zpow_two, ← pow_two]
      exact Subgroup.zpow_mem_zpowers _ k
    · exfalso
      apply garside_notMem_center hn
      have h1 : garside (m + 1) = ((garside (m + 1) ^ 2) ^ k)⁻¹ * z := by
        rw [hzr, zpow_add_one, zpow_mul, zpow_two, ← pow_two, inv_mul_cancel_left]
      rw [h1]
      exact Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.zpow_mem _ (garside_sq_mem_center (m + 1)) k)) hz
  · exfalso
    obtain ⟨w, hw⟩ := mem_positiveSubmonoid_iff_exists_list.1 hr
    rcases w with _ | ⟨j, w⟩
    · exact hp1 (by simpa using hw)
    · have hj : (BraidGroup.σ j)⁻¹ * ((garside (m + 1) ^ r)⁻¹ * z) ∈
          positiveSubmonoid (m + 1) := by
        rw [hw, List.map_cons, List.prod_cons, inv_mul_cancel_left]
        exact prod_map_σ_mem_positiveSubmonoid w
      have hall := forall_inv_mul_mem_of_comm hH hj
      have hΔ := inv_mul_garside_mem_of_forall hr hall
      have h2 : (garside (m + 1) ^ (r + 1))⁻¹ * z ∈ positiveSubmonoid (m + 1) := by
        rw [zpow_add_one, mul_inv_rev, mul_assoc]
        exact hΔ
      have := hmax (r + 1) h2
      omega

/-- With at least three strands the centre of the braid group is generated by the full twist,
the square of the Garside element. -/
theorem center_eq_zpowers_garside_sq (hn : 3 ≤ n) :
    Subgroup.center (BraidGroup n) = Subgroup.zpowers (garside n ^ 2) := by
  apply le_antisymm
  · intro z hz
    exact mem_zpowers_garside_sq_of_mem_center hn hz
  · rw [Subgroup.zpowers_le]
    exact garside_sq_mem_center n

/-! ### In the positive braid monoid -/

namespace PositiveBraidMonoid

/-- Left divisibility in the positive braid monoid, seen in the braid group: `x` divides `y`
exactly when the quotient of their images is a positive braid. -/
theorem dvd_iff_inv_mul_mem (x y : PositiveBraidMonoid n) :
    x ∣ y ↔ (toBraidGroup n x)⁻¹ * toBraidGroup n y ∈ positiveSubmonoid n := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, inv_mul_cancel_left, ← mrange_toBraidGroup]
    exact ⟨c, rfl⟩
  · intro h
    rw [← mrange_toBraidGroup] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, injective_of_map_σ (toBraidGroup n) toBraidGroup_σ ?_⟩
    rw [map_mul, hc, mul_inv_cancel_left]

/-- Right divisibility in the positive braid monoid, seen in the braid group. -/
theorem exists_mul_eq_iff_mul_inv_mem (x y : PositiveBraidMonoid n) :
    (∃ c, c * x = y) ↔ toBraidGroup n y * (toBraidGroup n x)⁻¹ ∈ positiveSubmonoid n := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [map_mul, mul_inv_cancel_right, ← mrange_toBraidGroup]
    exact ⟨c, rfl⟩
  · intro h
    rw [← mrange_toBraidGroup] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, injective_of_map_σ (toBraidGroup n) toBraidGroup_σ ?_⟩
    rw [map_mul, hc, inv_mul_cancel_right]

/-- The Garside element is the image of an element of the positive braid monoid. -/
theorem exists_toBraidGroup_eq_garside (n : ℕ) : ∃ D, toBraidGroup n D = garside n := by
  have h := garside_mem_positiveSubmonoid n
  rw [← mrange_toBraidGroup] at h
  exact h

/-- In the positive braid monoid the left divisors of the Garside element are its right
divisors. -/
theorem dvd_iff_exists_mul_eq {D : PositiveBraidMonoid n} (hD : toBraidGroup n D = garside n)
    (x : PositiveBraidMonoid n) : x ∣ D ↔ ∃ c, c * x = D := by
  rw [dvd_iff_inv_mul_mem, exists_mul_eq_iff_mul_inv_mem, hD, inv_mul_garside_mem_iff]

/-- In the positive braid monoid on `n` strands the Garside element has `n!` left divisors. -/
theorem card_dvd {D : PositiveBraidMonoid n} (hD : toBraidGroup n D = garside n) :
    Nat.card {x : PositiveBraidMonoid n // x ∣ D} = n.factorial := by
  rw [← card_divisors_garside n]
  have hinj := injective_of_map_σ (toBraidGroup n) toBraidGroup_σ
  refine Nat.card_congr (Equiv.ofBijective
    (fun x => ⟨toBraidGroup n x.1, by rw [← mrange_toBraidGroup]; exact ⟨x.1, rfl⟩,
      by rw [← hD]; exact (dvd_iff_inv_mul_mem x.1 D).1 x.2⟩) ⟨?_, ?_⟩)
  · intro x y hxy
    exact Subtype.ext (hinj (congrArg Subtype.val hxy))
  · rintro ⟨b, hb, hb'⟩
    rw [← mrange_toBraidGroup] at hb
    obtain ⟨x, rfl⟩ := hb
    rw [← hD] at hb'
    exact ⟨⟨x, (dvd_iff_inv_mul_mem x D).2 hb'⟩, rfl⟩

/-- Two elements of the positive braid monoid have a greatest common left divisor. -/
theorem exists_gcd (x y : PositiveBraidMonoid n) :
    ∃ d, d ∣ x ∧ d ∣ y ∧ ∀ z, z ∣ x → z ∣ y → z ∣ d := by
  have hx : toBraidGroup n x ∈ positiveSubmonoid n := by
    rw [← mrange_toBraidGroup]
    exact ⟨x, rfl⟩
  have hy : toBraidGroup n y ∈ positiveSubmonoid n := by
    rw [← mrange_toBraidGroup]
    exact ⟨y, rfl⟩
  obtain ⟨d, hd, hdx, hdy, hmax⟩ := exists_gcd_of_mem hx hy
  rw [← mrange_toBraidGroup] at hd
  obtain ⟨d, rfl⟩ := hd
  refine ⟨d, (dvd_iff_inv_mul_mem d x).2 hdx, (dvd_iff_inv_mul_mem d y).2 hdy, fun z hzx hzy => ?_⟩
  refine (dvd_iff_inv_mul_mem z d).2 (hmax _ ?_ ((dvd_iff_inv_mul_mem z x).1 hzx)
    ((dvd_iff_inv_mul_mem z y).1 hzy))
  rw [← mrange_toBraidGroup]
  exact ⟨z, rfl⟩

/-- The image in the braid group of the element of the positive braid monoid that a positive
word represents is the product of the Artin generators named by the letters of the word. -/
theorem toBraidGroup_mk_eq_prod {n : ℕ} (w : FreeMonoid (Fin (n - 1))) :
    toBraidGroup n (mk n w) =
      ((FreeMonoid.toList w).map BraidGroup.σ).prod := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i w ih =>
    rw [map_mul, map_mul, ih, mk_of, toBraidGroup_σ,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.map_cons,
      List.prod_cons]

/-- In the positive braid monoid on five strands 768 positive words represent the element whose
image in the braid group is the Garside element. -/
theorem ncard_mk_eq_garside_five :
    Set.ncard {w : FreeMonoid (Fin 4) | toBraidGroup 5
      (mk 5 w) = garside 5} = 768 := by
  have h : {w : FreeMonoid (Fin 4) | toBraidGroup 5
      (mk 5 w) = garside 5} =
      {w : List (Fin 4) | (w.map (BraidGroup.σ (n := 5))).prod = garside 5} := by
    ext w
    rw [Set.mem_ofPred_eq, toBraidGroup_mk_eq_prod]
    rfl
  rw [h]
  exact ncard_words_garside_five

end PositiveBraidMonoid

end Braid

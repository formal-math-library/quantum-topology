import Canon.Braid.Perm
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.CrossOnce
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Lemmas.Burau.Alexander
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Garside.Inversion
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Index

/-!
# Tests for the permutation of a braid

Values of `Braid.BraidGroup.toPerm` on generators and on small braids, its meaning for the
strands of the geometric braid of a word, the relations of the symmetric group, surjectivity,
the index of the kernel, a braid with trivial permutation that is not trivial, conjugate braids
and braids with equal cubes that the permutation tells apart, the link with the exponent sum
through the sign of a permutation and with the permutation on the braid group of the Coxeter
matrix, the inversions of the permutation: they bound the number
of letters of a word from below, every permutation is attained by a product of as many
generators as it has inversions, and such a product is the same braid for every reduced word of
the permutation; the crossings of the strands: any two strands of a word cross at most once
exactly when the word has as many letters as the permutation has inversions; and the Burau
matrices at `t = 1`, which are the permutation matrices.
-/

namespace Braid

namespace BraidGroup

section Values

/-- Value. The permutation of the generator `σ i` is the transposition of `i` and `i + 1`. -/
theorem toPerm_σ_is_swap {n : ℕ} (i : Fin (n - 1)) :
    toPerm n (σ i) = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ :=
  toPerm_σ_eq_swap i

/-- Value. On three strands the first generator exchanges the points `0` and `1` and fixes the
point `2`. -/
theorem toPerm_three_σ_zero_apply :
    toPerm 3 (σ 0) 0 = 1 ∧ toPerm 3 (σ 0) 1 = 0 ∧ toPerm 3 (σ 0) 2 = 2 := by
  rw [toPerm_σ_eq_swap]
  decide

/-- Value. On three strands the second generator exchanges the points `1` and `2` and fixes the
point `0`. -/
theorem toPerm_three_σ_one_apply :
    toPerm 3 (σ 1) 0 = 0 ∧ toPerm 3 (σ 1) 1 = 2 ∧ toPerm 3 (σ 1) 2 = 1 := by
  rw [toPerm_σ_eq_swap]
  decide

/-- Value. On three strands the braid `σ 0 * σ 1` has the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0`
(the permutation of a product is the composite, the right factor acting first). -/
theorem toPerm_three_σ_zero_mul_σ_one_apply :
    toPerm 3 (σ 0 * σ 1) 0 = 1 ∧ toPerm 3 (σ 0 * σ 1) 1 = 2 ∧ toPerm 3 (σ 0 * σ 1) 2 = 0 := by
  rw [map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
  decide

/-- Convention. In the geometric braid of a word, drawn downwards from its first letter, the
strand that starts on the top at the point `k` ends on the bottom at the point
`(toPerm n β)⁻¹ k`, where `β` is the braid of the word: `toPerm n β` sends the bottom end of
each strand to its top end. -/
theorem strand_length_eq_toPerm_inv {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) :
    strand w k w.length = ((((toPerm n (mk n (FreeGroup.mk w)))⁻¹ k).val : ℕ) : ℂ) := by
  rw [strand_length, strandPerm_eq_toPerm_inv]

/-- Value. On four strands the braid `σ 0 * σ 1 * σ 2` has the cyclic permutation
`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`. -/
theorem toPerm_four_σ_zero_mul_σ_one_mul_σ_two_apply :
    toPerm 4 (σ 0 * σ 1 * σ 2) 0 = 1 ∧ toPerm 4 (σ 0 * σ 1 * σ 2) 1 = 2 ∧
      toPerm 4 (σ 0 * σ 1 * σ 2) 2 = 3 ∧ toPerm 4 (σ 0 * σ 1 * σ 2) 3 = 0 := by
  rw [map_mul, map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
  decide

/-- Value. On four strands the braid `σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹` has the
transposition of the points `0` and `3` as its permutation. -/
theorem toPerm_four_swap_zero_three :
    toPerm 4 (σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹) = Equiv.swap 0 3 := by
  simp only [map_mul, map_inv, toPerm_σ_eq_swap]
  decide

/-- Value. The inverse of a generator has the same permutation as the generator. -/
theorem toPerm_σ_inv_eq {n : ℕ} (i : Fin (n - 1)) : toPerm n (σ i)⁻¹ = toPerm n (σ i) := by
  rw [toPerm_σ_inv, toPerm_σ]

end Values

section Properties

/-- Property. The permutations of the generators are involutions: the relation `s_i ^ 2 = 1` of
the symmetric group. -/
theorem toPerm_σ_mul_self {n : ℕ} (i : Fin (n - 1)) :
    toPerm n (σ i) * toPerm n (σ i) = 1 := by
  rw [← map_mul, ← pow_two, toPerm_σ_sq]

/-- Property. The homomorphism `toPerm n` is onto the symmetric group. -/
theorem toPerm_onto (n : ℕ) : Function.Surjective (toPerm n) :=
  toPerm_surjective n

/-- Property. The kernel of `toPerm n` has index `n!` in the braid group. -/
theorem toPerm_ker_index (n : ℕ) : (toPerm n).ker.index = n.factorial :=
  index_ker_toPerm n

/-- Property. `toPerm n` is the only homomorphism to the symmetric group that sends each
generator `σ i` to the transposition of `i` and `i + 1`. -/
theorem toPerm_unique {n : ℕ} (φ : BraidGroup n →* Equiv.Perm (Fin n))
    (h : ∀ i : Fin (n - 1), φ (σ i) = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :
    φ = toPerm n := by
  ext1 i
  rw [h i, toPerm_σ_eq_swap]

/-- Link. Under the isomorphism `artinEquiv` with the braid group of the Coxeter matrix of type
`A`, which matches the generators, `toPerm n` is the permutation `_root_.BraidGroup.toPerm n`. -/
theorem toPerm_artinEquiv_eq (n : ℕ) (β : _root_.BraidGroup n) :
    toPerm n (_root_.BraidGroup.artinEquiv n β) = _root_.BraidGroup.toPerm n β :=
  _root_.BraidGroup.toPerm_artinEquiv β

/-- Property. The sign of the permutation of a braid is `(-1)` to the power of its exponent
sum. -/
theorem sign_toPerm_eq {n : ℕ} (b : BraidGroup n) :
    Equiv.Perm.sign (toPerm n b) = (-1 : ℤˣ) ^ Multiplicative.toAdd (exponentSum n b) := by
  have h : Equiv.Perm.sign.comp (toPerm n) = (zpowersHom ℤˣ (-1)).comp (exponentSum n) := by
    ext1 i
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, toPerm_σ_eq_swap, exponentSum_σ,
      Equiv.Perm.sign_swap (by rw [Ne, Fin.ext_iff]; simp)]
    simp
  exact congrArg (fun f : BraidGroup n →* ℤˣ => f b) h

/-- Degenerate case. With at most one strand every braid has the identity permutation. -/
theorem toPerm_eq_one_of_le_one {n : ℕ} (hn : n ≤ 1) (b : BraidGroup n) : toPerm n b = 1 := by
  have := subsingleton_of_le_one hn
  rw [Subsingleton.elim b 1, map_one]

end Properties

section Inversions

/-- Property. The permutation of the braid of a word has at most as many inversions as the word
has letters: each crossing exchanges the order of at most one pair of strands. -/
theorem card_inversions_toPerm_le {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      toPerm n (mk n (FreeGroup.mk w)) p.2 < toPerm n (mk n (FreeGroup.mk w)) p.1).card ≤
        w.length := by
  rcases n with _ | m
  · exact le_trans (le_of_eq (by simp)) (Nat.zero_le _)
  · change Garside.Perm.invCount (toPerm (m + 1) (mk (m + 1) (FreeGroup.mk w))) ≤ w.length
    induction w with
    | nil =>
      have h : (FreeGroup.mk ([] : List (Fin (m + 1 - 1) × Bool))) = 1 := rfl
      rw [h, map_one, map_one, Garside.Perm.invCount_one]
      exact le_rfl
    | cons a w ih =>
      have h : FreeGroup.mk (a :: w) = FreeGroup.mk [a] * FreeGroup.mk w := by
        rw [FreeGroup.mul_mk]
        rfl
      have ha : toPerm (m + 1) (mk (m + 1) (FreeGroup.mk [a])) = Garside.Perm.adjSwap a.1 := by
        obtain ⟨i, b⟩ := a
        cases b
        · have h1 : mk (m + 1) (FreeGroup.mk [(i, false)]) = (σ i)⁻¹ := rfl
          rw [h1, toPerm_σ_inv]
          rfl
        · have h1 : mk (m + 1) (FreeGroup.mk [(i, true)]) = σ i := rfl
          rw [h1, toPerm_σ]
          rfl
      rw [h, map_mul, map_mul, ha, List.length_cons]
      exact le_trans (Garside.Perm.invCount_adjSwap_mul_le _ _) (Nat.succ_le_succ ih)

/-- Value. On four strands a word whose braid has the transposition of the points `0` and `3` as
its permutation has at least five letters, and a word with five letters has it: the word of
the braid `σ 0 * σ 1 * (σ 2)⁻¹ * σ 1 * (σ 0)⁻¹`. -/
theorem five_le_length_of_toPerm_eq_swap :
    (∀ w : List (Fin (4 - 1) × Bool),
      toPerm 4 (mk 4 (FreeGroup.mk w)) = Equiv.swap 0 3 → 5 ≤ w.length) ∧
      ∃ w : List (Fin (4 - 1) × Bool),
        w.length = 5 ∧ toPerm 4 (mk 4 (FreeGroup.mk w)) = Equiv.swap 0 3 := by
  refine ⟨fun w h => ?_,
    [(0, true), (1, true), (2, false), (1, true), (0, false)], rfl, toPerm_four_swap_zero_three⟩
  have h1 := card_inversions_toPerm_le w
  rw [h] at h1
  exact le_trans (by decide) h1

/-- Property. Every permutation is the permutation of a product of generators with as many
factors as the permutation has inversions. -/
theorem exists_prod_σ_toPerm_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ l : List (Fin (n - 1)), toPerm n (l.map σ).prod = π ∧ l.length =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1).card := by
  rcases n with _ | m
  · exact ⟨[], Subsingleton.elim _ _, by simp⟩
  · obtain ⟨w, hw, hr⟩ := Garside.Perm.exists_isReduced π
    refine ⟨w, ?_, ?_⟩
    · rw [← hw]
      clear hw hr
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, Garside.Perm.wordPerm_cons, toPerm_σ]
        rfl
    · rw [← hw]
      exact hr.symm

/-- Property. Let a braid be a product of `r` generators, where `r` is the number of inversions
of its permutation. If a word of `r` adjacent transpositions has this permutation as its
product, then the braid is the product of the generators with the same indices: along all
reduced words of its permutation the generators have the same product. -/
theorem prod_σ_eq_of_prod_swap_eq {n : ℕ} (l l' : List (Fin (n - 1)))
    (hl : l.length = (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      toPerm n (l.map σ).prod p.2 < toPerm n (l.map σ).prod p.1).card)
    (hl' : l'.length = l.length)
    (h : (l'.map fun i : Fin (n - 1) =>
      Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩).prod =
        toPerm n (l.map σ).prod) :
    (l'.map σ).prod = (l.map σ).prod := by
  rcases n with _ | m
  · cases l' with
    | nil =>
      cases l with
      | nil => rfl
      | cons i _ => exact i.elim0
    | cons i _ => exact i.elim0
  · have key : ∀ w : List (Fin m),
        toPerm (m + 1) ((w.map (σ (n := m + 1))).prod) = Garside.Perm.wordPerm w := by
      intro w
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, Garside.Perm.wordPerm_cons, toPerm_σ]
        rfl
    have key' : ∀ w : List (Fin m),
        (w.map fun i : Fin (m + 1 - 1) =>
          Equiv.swap (⟨i.val, by omega⟩ : Fin (m + 1)) ⟨i.val + 1, by omega⟩).prod =
            Garside.Perm.wordPerm w := by
      intro w
      induction w with
      | nil => simp
      | cons i w ih =>
        rw [List.map_cons, List.prod_cons, ih, Garside.Perm.wordPerm_cons]
        rfl
    have hr : Garside.Perm.IsReduced l := by
      change Garside.Perm.invCount (Garside.Perm.wordPerm l) = l.length
      rw [← key l]
      exact hl.symm
    have hp : Garside.Perm.wordPerm l' = Garside.Perm.wordPerm l := by
      rw [← key' l', ← key l]
      exact h
    have hr' : Garside.Perm.IsReduced l' := by
      change Garside.Perm.invCount (Garside.Perm.wordPerm l') = l'.length
      rw [hp, hl']
      exact hr
    exact Garside.Perm.matsumoto (σ := fun i : Fin m => σ (n := m + 1) i)
      (fun i j hij => σ_comm hij) (fun i j hij => σ_braid hij) hr' hr hp

end Inversions

section Crossings

/-- Property. In the geometric braid of a word any two strands cross at most once, that is,
have the same first coordinate at no more than one depth, exactly when the word has as many
letters as the permutation of its braid has inversions. -/
theorem strands_cross_at_most_once_iff {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (∀ k k' : Fin n, k ≠ k' →
      {t : ℝ | (strand w k t).re = (strand w k' t).re}.Subsingleton) ↔
      w.length = (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
        toPerm n (mk n (FreeGroup.mk w)) p.2 < toPerm n (mk n (FreeGroup.mk w)) p.1).card := by
  rcases n with _ | m
  · have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact a.1.elim0
    subst hw
    exact ⟨fun _ => by simp, fun _ k => k.elim0⟩
  · refine (crossOnce_iff_invCount_strandPerm (m := m) w).trans ?_
    rw [strandPerm_eq_toPerm_inv, Garside.Perm.invCount_inv, eq_comm]
    rfl

/-- Property. The following are equivalent for a braid: it is the braid of a word in the
generators, without inverses, in whose geometric braid any two strands cross at most once; it is
a product of `r` generators, where `r` is the number of inversions of its permutation. -/
theorem exists_positive_word_cross_once_iff {n : ℕ} (β : BraidGroup n) :
    (∃ l : List (Fin (n - 1)), (l.map σ).prod = β ∧ ∀ k k' : Fin n, k ≠ k' →
      {t : ℝ | (strand (l.map fun i => (i, true)) k t).re =
        (strand (l.map fun i => (i, true)) k' t).re}.Subsingleton) ↔
      ∃ l : List (Fin (n - 1)), (l.map σ).prod = β ∧ l.length =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
          toPerm n β p.2 < toPerm n β p.1).card := by
  have key : ∀ l : List (Fin (n - 1)),
      mk n (FreeGroup.mk (l.map fun i => (i, true))) = (l.map σ).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : FreeGroup.mk ((i, true) :: l.map fun i => (i, true)) =
          FreeGroup.mk [(i, true)] * FreeGroup.mk (l.map fun i => (i, true)) := by
        rw [FreeGroup.mul_mk]
        rfl
      rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, h, map_mul]
      rfl
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rw [strands_cross_at_most_once_iff, key, hl, List.length_map]

end Crossings

section Burau

open LaurentPolynomial in
/-- Property. Substituting `t = 1` in the Burau matrix of a braid gives the permutation matrix
of its permutation: the entry in the row `k` and the column `l` becomes `1` if the permutation
sends the point `l` to the point `k`, and `0` otherwise. -/
theorem burau_eval_one_eq_toPerm {m : ℕ} (β : BraidGroup m) (k l : Fin m) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      ((Burau.burau m β : Matrix (Fin m) (Fin m) (LaurentPolynomial ℤ)) k l) =
      if toPerm m β l = k then 1 else 0 := by
  have h1 : Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ) :
      LaurentPolynomial ℤ →* ℤ) Burau.tUnit = 1 := by
    apply Units.ext
    rw [Units.coe_map]
    change LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have h := Burau.rep_map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : LaurentPolynomial ℤ →+* ℤ)
    Burau.tUnit 1 β
  rw [h1, map_one] at h
  rw [Burau.burau_eq_rep, ← Burau.rep_one_one_apply, h]
  rfl

end Burau

section NonExamples

/-- Non-example. The permutation of a generator is never the identity. -/
theorem toPerm_σ_not_one {n : ℕ} (i : Fin (n - 1)) : toPerm n (σ i) ≠ 1 :=
  toPerm_σ_ne_one i

/-- Non-example. On three strands the two generators have different permutations. -/
theorem toPerm_three_σ_zero_ne_σ_one : toPerm 3 (σ 0) ≠ toPerm 3 (σ 1) := by
  intro h
  have h1 := toPerm_three_σ_zero_apply.1
  rw [h, toPerm_three_σ_one_apply.1] at h1
  exact absurd h1 (by decide)

/-- Non-example. On three strands the permutations of `σ 0 * σ 1` and `σ 1 * σ 0` differ, so
the braid group on three strands is not commutative. -/
theorem toPerm_three_not_commute : toPerm 3 (σ 0 * σ 1) ≠ toPerm 3 (σ 1 * σ 0) := by
  rw [map_mul, map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
  decide

/-- Consequence. The two generators of the braid group on three strands do not commute. -/
theorem σ_zero_mul_σ_one_ne_three : (σ 0 * σ 1 : BraidGroup 3) ≠ σ 1 * σ 0 := fun h =>
  toPerm_three_not_commute (congrArg (toPerm 3) h)

/-- Value and non-example. For neighbouring generators `σ i` and `σ j`, so with more than two
strands, the braid `σ i * σ j * σ i` conjugates `σ i * (σ j)⁻¹` to `σ j * (σ i)⁻¹`; the two
have different permutations, so they are distinct braids. -/
theorem conj_σ_mul_σ_inv_and_toPerm_ne {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    (σ i * σ j * σ i) * (σ i * (σ j)⁻¹) * (σ i * σ j * σ i)⁻¹ = σ j * (σ i)⁻¹ ∧
      toPerm n (σ i * (σ j)⁻¹) ≠ toPerm n (σ j * (σ i)⁻¹) ∧
      σ i * (σ j)⁻¹ ≠ σ j * (σ i)⁻¹ := by
  have hb : σ i * σ j * σ i = σ j * σ i * σ j := σ_braid h
  have h0 : (σ i * σ j * σ i) * σ i = σ j * (σ i * σ j * σ i) := by
    calc (σ i * σ j * σ i) * σ i = σ j * σ i * σ j * σ i := by rw [hb]
      _ = σ j * (σ i * σ j * σ i) := by simp only [mul_assoc]
  have h1 : (σ i * σ j * σ i) * (σ j)⁻¹ = (σ i)⁻¹ * (σ i * σ j * σ i) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
    calc σ i * (σ i * σ j * σ i) = σ i * (σ j * σ i * σ j) := by rw [hb]
      _ = σ i * σ j * σ i * σ j := by simp only [mul_assoc]
  have hne : toPerm n (σ i * (σ j)⁻¹) ≠ toPerm n (σ j * (σ i)⁻¹) := by
    rw [map_mul, map_mul, map_inv, map_inv, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
    intro he
    have hi := i.isLt
    have hj := j.isLt
    have := congrArg (fun π : Equiv.Perm (Fin n) => (π ⟨j.val + 1, by omega⟩).val) he
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_inv, Equiv.swap_apply_def,
      Fin.ext_iff] at this
    split_ifs at this <;> simp only at * <;> omega
  refine ⟨?_, hne, fun h' => hne (congrArg (toPerm n) h')⟩
  rw [mul_inv_eq_iff_eq_mul, ← mul_assoc, h0, mul_assoc, h1, ← mul_assoc]

/-- Non-example. With more than two strands the braid group does not have unique roots: for
neighbouring generators `σ i` and `σ j` the braids `σ i * σ j` and `σ j * σ i`, whose
permutations differ, have the same cube. -/
theorem σ_mul_σ_pow_three_and_toPerm_ne {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    (σ i * σ j) ^ 3 = (σ j * σ i) ^ 3 ∧ toPerm n (σ i * σ j) ≠ toPerm n (σ j * σ i) := by
  have hb : σ i * σ j * σ i = σ j * σ i * σ j := σ_braid h
  refine ⟨?_, ?_⟩
  · have e1 : (σ i * σ j) ^ 3 = (σ i * σ j * σ i) * (σ j * σ i * σ j) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e2 : (σ j * σ i) ^ 3 = (σ j * σ i * σ j) * (σ i * σ j * σ i) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [e1, e2, hb]
  · rw [map_mul, map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
    intro he
    have hi := i.isLt
    have hj := j.isLt
    have := congrArg (fun π : Equiv.Perm (Fin n) => (π ⟨j.val + 1, by omega⟩).val) he
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
      Fin.ext_iff] at this
    split_ifs at this <;> simp only at * <;> omega

/-- Non-example. The square of a generator has the identity permutation but is not the trivial
braid: with at least two strands `toPerm n` is not injective. -/
theorem toPerm_not_injective {n : ℕ} (hn : 2 ≤ n) : ¬ Function.Injective (toPerm n) := by
  intro h
  have h1 : toPerm n (σ (⟨0, by omega⟩ : Fin (n - 1)) ^ 2) = toPerm n 1 := by
    rw [toPerm_σ_sq, map_one]
  have h2 := toAdd_exponentSum_σ_pow (⟨0, by omega⟩ : Fin (n - 1)) 2
  rw [h h1, map_one] at h2
  exact absurd h2 (by decide)

/-- Non-example. The kernel of `toPerm n` is not trivial when there are at least two strands:
it contains the square of the first generator, which is not the trivial braid. -/
theorem σ_sq_mem_ker_toPerm {n : ℕ} (i : Fin (n - 1)) :
    σ i ^ 2 ∈ (toPerm n).ker ∧ σ i ^ 2 ≠ 1 :=
  ⟨toPerm_σ_sq i, fun h => σ_zpow_ne_one i (k := 2) (by decide) (by rw [← h]; rfl)⟩

end NonExamples

end BraidGroup

end Braid

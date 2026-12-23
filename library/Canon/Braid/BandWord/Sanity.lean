import Canon.Braid.BandWord
import Canon.Braid.ExponentSum
import Canon.Braid.Perm
import Canon.Braid.Pure
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.BandBridge
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.TetrahedralModel
import Canon.Lemmas.Braid.WordProblem
import Canon.Lemmas.Garside.Computable
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests for words in the band generators

The braids of one-letter words, of the empty word, of concatenations and of reversed words with
inverted letters; the characterisation of the map as the only homomorphism with the band
generators as its values on the letters; the comparison with words in the Artin generators;
values on three strands; the relations between the band generators as equalities of braids of
distinct words; the two letters of a pair of strands and the letters of a strand paired with
itself; the words without inverted letters, whose braids are the products of band generators;
the permutation and the exponent sum of the braid of a word; the pure braid of a letter written
twice, the presentation of the braid group by band words and the decidability of their word
problem; the conjugacy of the braids of the letters, a letter that is not conjugate to its
inverse and the decidability of the conjugacy problem; and words that represent distinct braids:
a letter and its inverse, two words that differ in the order of their letters, the letters of
distinct pairs of strands.
-/

namespace Braid

namespace BandWordSanity

open BraidGroup

variable {n : ℕ}

section Letters

/-- Value. The letter `(t, s)` is sent to the band generator of the strands `t` and `s`. -/
theorem bandMk_of (t s : Fin n) : bandMk n (FreeGroup.of (t, s)) = band t s :=
  FreeGroup.lift_apply_of

/-- Value. The word with the single letter `(t, s)` represents the band generator of the
strands `t` and `s`. -/
theorem bandMk_letter (t s : Fin n) : bandMk n (FreeGroup.mk [((t, s), true)]) = band t s :=
  FreeGroup.lift_apply_of

/-- Value. The word with the single letter `(t, s)`, inverted, represents the inverse of the
band generator of the strands `t` and `s`. -/
theorem bandMk_inv_letter (t s : Fin n) :
    bandMk n (FreeGroup.mk [((t, s), false)]) = (band t s)⁻¹ := by
  have h : FreeGroup.mk [((t, s), false)] = (FreeGroup.of (t, s))⁻¹ := rfl
  rw [h, map_inv]
  exact congrArg _ FreeGroup.lift_apply_of

/-- Value. The empty word represents the trivial braid. -/
theorem bandMk_nil : bandMk n (FreeGroup.mk []) = 1 :=
  map_one (bandMk n)

/-- Property. The braid of a word is the product of its letters, read from left to right: a
letter marked `true` contributes its band generator, a letter marked `false` the inverse of its
band generator. -/
theorem bandMk_word (w : List ((Fin n × Fin n) × Bool)) :
    bandMk n (FreeGroup.mk w) =
      (w.map fun x => cond x.2 (band x.1.1 x.1.2) (band x.1.1 x.1.2)⁻¹).prod := by
  induction w with
  | nil => exact map_one (bandMk n)
  | cons x w ih =>
    have h : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
    rw [h, map_mul, ih, List.map_cons, List.prod_cons]
    rcases x with ⟨⟨t, s⟩, _ | _⟩
    · rw [bandMk_inv_letter]; rfl
    · rw [bandMk_letter]; rfl

/-- Property. The braid of a concatenation of two words is the product of their braids. -/
theorem bandMk_append (v w : List ((Fin n × Fin n) × Bool)) :
    bandMk n (FreeGroup.mk (v ++ w)) = bandMk n (FreeGroup.mk v) * bandMk n (FreeGroup.mk w) := by
  rw [← map_mul, FreeGroup.mul_mk]

/-- Property. The word read backwards with every letter inverted represents the inverse
braid. -/
theorem bandMk_invRev (w : List ((Fin n × Fin n) × Bool)) :
    bandMk n (FreeGroup.mk (FreeGroup.invRev w)) = (bandMk n (FreeGroup.mk w))⁻¹ := by
  rw [← map_inv, FreeGroup.inv_mk]

/-- Property. Inserting a letter followed by its inverse into a word does not change its
braid. -/
theorem bandMk_insert_cancel (v w : List ((Fin n × Fin n) × Bool)) (t s : Fin n) :
    bandMk n (FreeGroup.mk (v ++ ((t, s), true) :: ((t, s), false) :: w)) =
      bandMk n (FreeGroup.mk (v ++ w)) := by
  simp [bandMk_word]

/-- Property. The map is the only homomorphism from the free group on the pairs of strands
that sends every letter to the band generator of its two strands. -/
theorem eq_bandMk_of_forall_of (φ : FreeGroup (Fin n × Fin n) →* BraidGroup n)
    (h : ∀ t s : Fin n, φ (FreeGroup.of (t, s)) = band t s) : φ = bandMk n := by
  apply FreeGroup.ext_hom
  rintro ⟨t, s⟩
  rw [h]
  exact FreeGroup.lift_apply_of.symm

end Letters

section Artin

/-- Value. The letter of two neighbouring strands represents the Artin generator between
them. -/
theorem bandMk_neighbours (i : Fin (n - 1)) :
    bandMk n (FreeGroup.mk [(((⟨i.val + 1, by omega⟩ : Fin n), (⟨i.val, by omega⟩ : Fin n)),
      true)]) = σ i := by
  rw [bandMk_letter]
  exact band_succ i

/-- Property. Replacing every letter `i` of a word in the Artin generators by the letter of the
strands `i + 1` and `i` gives a word in the band generators that represents the same braid. -/
theorem bandMk_map_artin (W : List (Fin (n - 1) × Bool)) :
    bandMk n (FreeGroup.mk (W.map fun x =>
      (((⟨x.1.val + 1, by omega⟩ : Fin n), (⟨x.1.val, by omega⟩ : Fin n)), x.2))) =
      BraidGroup.mk n (FreeGroup.mk W) := by
  induction W with
  | nil => rw [List.map_nil, bandMk_nil]; exact (map_one (BraidGroup.mk n)).symm
  | cons x W ih =>
    have h : FreeGroup.mk (x :: W) = FreeGroup.mk [x] * FreeGroup.mk W := rfl
    rw [List.map_cons, ← List.singleton_append, bandMk_append, ih, h, map_mul]
    congr 1
    rcases x with ⟨i, _ | _⟩
    · have h' : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [bandMk_inv_letter, h', map_inv, band_succ i]
      rfl
    · rw [bandMk_letter, band_succ i]
      rfl

/-- Property. Every braid is represented by a word in the band generators and their inverses,
and even by one whose letters `(t, s)` all have `s < t`. -/
theorem exists_bandMk_eq (b : BraidGroup n) :
    ∃ w : List ((Fin n × Fin n) × Bool), (∀ x ∈ w, x.1.2 < x.1.1) ∧
      bandMk n (FreeGroup.mk w) = b := by
  obtain ⟨x, rfl⟩ := mk_surjective n b
  obtain ⟨W, rfl⟩ := Quot.exists_rep x
  refine ⟨_, ?_, bandMk_map_artin W⟩
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Fin.mk_lt_mk.2 (Nat.lt_succ_self _)

/-- Property. The map from words to braids is onto. -/
theorem bandMk_onto (n : ℕ) : Function.Surjective (bandMk n) := fun b => by
  obtain ⟨w, -, hw⟩ := exists_bandMk_eq b
  exact ⟨_, hw⟩

end Artin

section Values

/-- Value. On three strands the letter of the two outer strands represents the conjugate of
`σ 0` by `σ 1`. -/
theorem three_bandMk_outer :
    bandMk 3 (FreeGroup.mk [((2, 0), true)]) = σ 1 * σ 0 * (σ 1)⁻¹ := by
  rw [bandMk_letter]
  simp [band, descendingSegment, List.finRange_succ]

/-- Value. A word is read from left to right, and an inverted letter contributes the inverse of
its band generator. -/
theorem three_bandMk_word :
    bandMk 3 (FreeGroup.mk [((2, 0), true), ((2, 1), false), ((1, 0), true)]) =
      σ 1 * σ 0 * (σ 1)⁻¹ * (σ 1)⁻¹ * σ 0 := by
  have h1 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h0 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  have h2 : band (2 : Fin 3) 0 = σ 1 * σ 0 * (σ 1)⁻¹ := by
    simp [band, descendingSegment, List.finRange_succ]
  rw [bandMk_word]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    h0, h1, h2, mul_one, mul_assoc]

/-- Value. On three strands the word of the letters `(2, 1)`, `(2, 0)`, the first inverted and
repeated at the end, represents the braid of the letter `(1, 0)`: the band generators of the
strands `0, 2` and `0, 1` are conjugate by the one of the strands `1, 2`. -/
theorem three_bandMk_conj :
    bandMk 3 (FreeGroup.mk [((2, 1), false), ((2, 0), true), ((2, 1), true)]) =
      bandMk 3 (FreeGroup.mk [((1, 0), true)]) := by
  have h1 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h0 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  have h2 : band (2 : Fin 3) 0 = σ 1 * σ 0 * (σ 1)⁻¹ := by
    simp [band, descendingSegment, List.finRange_succ]
  rw [bandMk_word, bandMk_word]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    h0, h1, h2, mul_one]
  group

/-- Value. The element `δ_n` is the braid of the word of the letters `(i + 1, i)` of
neighbouring strands, in decreasing order of `i`. -/
theorem bandMk_dualGarside (n : ℕ) :
    bandMk n (FreeGroup.mk ((List.finRange (n - 1)).reverse.map fun i : Fin (n - 1) =>
      (((⟨i.val + 1, by omega⟩ : Fin n), (⟨i.val, by omega⟩ : Fin n)), true))) =
      dualGarside n := by
  rw [bandMk_word, dualGarside_eq_prod_band, List.map_map]
  rfl

end Values

section Relations

/-- Property. The two words of a relation of the first family represent the same braid: the
letters of two pairs of strands that are disjoint and do not interlace may be exchanged. -/
theorem bandMk_relation_comm {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    bandMk n (FreeGroup.mk [((t, s), true), ((r, q), true)]) =
      bandMk n (FreeGroup.mk [((r, q), true), ((t, s), true)]) := by
  rw [bandMk_word, bandMk_word]
  simpa using (band_commute hst hqr h).eq

/-- Property. The three words of a relation of the second family represent the same braid: for
three strands `r < s < t` these are the words `(t, s) (s, r)`, `(t, r) (t, s)` and
`(s, r) (t, r)`. -/
theorem bandMk_relation_triangle {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    bandMk n (FreeGroup.mk [((t, s), true), ((s, r), true)]) =
        bandMk n (FreeGroup.mk [((t, r), true), ((t, s), true)]) ∧
      bandMk n (FreeGroup.mk [((t, r), true), ((t, s), true)]) =
        bandMk n (FreeGroup.mk [((s, r), true), ((t, r), true)]) := by
  rw [bandMk_word, bandMk_word, bandMk_word]
  simpa using And.intro (band_mul_band hrs hst) (band_mul_band' hrs hst)

/-- Property. On three strands two distinct reduced words with letters `(t, s)`, `s < t`,
represent the same braid: distinct words may represent one braid. -/
theorem three_bandMk_distinct_words :
    (FreeGroup.mk [(((2 : Fin 3), (1 : Fin 3)), true), ((1, 0), true)] ≠
        FreeGroup.mk [((2, 0), true), ((2, 1), true)]) ∧
      bandMk 3 (FreeGroup.mk [((2, 1), true), ((1, 0), true)]) =
        bandMk 3 (FreeGroup.mk [((2, 0), true), ((2, 1), true)]) := by
  refine ⟨fun h => ?_, (bandMk_relation_triangle (n := 3) (t := 2) (s := 1) (r := 0)
    (by decide) (by decide)).1⟩
  have h' := FreeGroup.reduce.sound h
  revert h'
  decide

/-- Property. With at least two strands the map from words to braids is not injective. -/
theorem not_injective_bandMk (hn : 2 ≤ n) : ¬ Function.Injective (bandMk n) := by
  intro h
  have h1 : bandMk n (FreeGroup.of ((⟨1, by omega⟩ : Fin n), (⟨0, by omega⟩ : Fin n))) =
      bandMk n (FreeGroup.of ((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))) := by
    rw [bandMk_of, bandMk_of, band_comm]
  have h2 := congrArg (fun p : Fin n × Fin n => p.1.val) (FreeGroup.of_injective (h h1))
  simp at h2

end Relations

section Conventions

/-- Property. The two letters of a pair of strands stand for the same band generator. -/
theorem bandMk_letter_symm (t s : Fin n) (e : Bool) :
    bandMk n (FreeGroup.mk [((t, s), e)]) = bandMk n (FreeGroup.mk [((s, t), e)]) := by
  rw [bandMk_word, bandMk_word, List.map_singleton, List.map_singleton, band_comm t s]

/-- Degenerate case. The letter of a strand paired with itself, inverted or not, represents
the trivial braid. -/
theorem bandMk_letter_diag (t : Fin n) (e : Bool) : bandMk n (FreeGroup.mk [((t, t), e)]) = 1 := by
  rw [bandMk_word, List.map_singleton, band_self]
  cases e <;> simp

/-- Property. The letters outside the source's range can be avoided: every word represents the
same braid as a word whose letters `(t, s)` all have `s < t`. -/
theorem exists_ordered_word (w : List ((Fin n × Fin n) × Bool)) :
    ∃ w' : List ((Fin n × Fin n) × Bool), (∀ x ∈ w', x.1.2 < x.1.1) ∧
      bandMk n (FreeGroup.mk w') = bandMk n (FreeGroup.mk w) :=
  exists_bandMk_eq _

/-- Degenerate case. With at most one strand every word represents the trivial braid. -/
theorem bandMk_of_le_one (hn : n ≤ 1) (x : FreeGroup (Fin n × Fin n)) : bandMk n x = 1 :=
  (subsingleton_of_le_one hn).elim _ _

end Conventions

section Invariants

/-- Property. The permutation of the braid of a word is the product of the transpositions of
the pairs of strands of its letters. -/
theorem toPerm_bandMk (w : List ((Fin n × Fin n) × Bool)) :
    toPerm n (bandMk n (FreeGroup.mk w)) = (w.map fun x => Equiv.swap x.1.1 x.1.2).prod := by
  induction w with
  | nil => rw [bandMk_nil, map_one]; rfl
  | cons x w ih =>
    rw [← List.singleton_append, bandMk_append, map_mul, ih, List.singleton_append,
      List.map_cons, List.prod_cons]
    congr 1
    rcases x with ⟨⟨t, s⟩, _ | _⟩
    · rw [bandMk_inv_letter, map_inv, toPerm_band, Equiv.swap_inv]
    · rw [bandMk_letter, toPerm_band]

/-- Property. The exponent sum of the braid of a word whose letters are pairs of distinct
strands is the number of its letters that are generators minus the number of its letters that
are inverses of generators. -/
theorem toAdd_exponentSum_bandMk (w : List ((Fin n × Fin n) × Bool))
    (hw : ∀ x ∈ w, x.1.1 ≠ x.1.2) :
    Multiplicative.toAdd (exponentSum n (bandMk n (FreeGroup.mk w))) =
      (w.countP fun x => x.2 = true) - (w.countP fun x => x.2 = false) := by
  induction w with
  | nil => rw [bandMk_nil, map_one]; simp
  | cons x w ih =>
    rw [← List.singleton_append, bandMk_append, toAdd_exponentSum_mul,
      ih fun y hy => hw y (List.mem_cons_of_mem _ hy), List.singleton_append]
    have hx := hw x List.mem_cons_self
    rcases x with ⟨⟨t, s⟩, _ | _⟩
    · rw [bandMk_inv_letter, toAdd_exponentSum_inv, exponentSum_band hx]
      simp
      omega
    · rw [bandMk_letter, exponentSum_band hx]
      simp
      omega

end Invariants

section PositiveWords

/-- Value. A word without inverted letters represents the product of the band generators of
its letters. -/
theorem bandMk_positive_word (Q : List (Fin n × Fin n)) :
    bandMk n (FreeGroup.mk (Q.map fun x => (x, true))) = (Q.map fun x => band x.1 x.2).prod := by
  rw [bandMk_word, List.map_map]
  rfl

/-- Property. The products of band generators are exactly the braids of the words without
inverted letters. -/
theorem mem_bandSubmonoid_iff_exists_positive_word (b : BraidGroup n) :
    b ∈ bandSubmonoid n ↔
      ∃ Q : List (Fin n × Fin n), bandMk n (FreeGroup.mk (Q.map fun x => (x, true))) = b := by
  constructor
  · intro hb
    obtain ⟨Q, -, rfl⟩ := exists_list_of_mem_bandSubmonoid hb
    exact ⟨Q, bandMk_positive_word Q⟩
  · rintro ⟨Q, rfl⟩
    rw [bandMk_positive_word]
    apply list_prod_mem
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact band_mem_bandSubmonoid y.1 y.2

/-- Property. Every braid is a power of `δ_n`, with an integer exponent, times the braid of a
word without inverted letters, all of whose letters `(t, s)` have `s < t`. -/
theorem exists_zpow_dualGarside_mul_bandMk (b : BraidGroup n) :
    ∃ (p : ℤ) (Q : List (Fin n × Fin n)), (∀ x ∈ Q, x.2 < x.1) ∧
      b = dualGarside n ^ p * bandMk n (FreeGroup.mk (Q.map fun x => (x, true))) := by
  obtain ⟨p, Q, hQ, rfl⟩ := exists_dualGarside_zpow_mul_bandWord n b
  exact ⟨p, Q, hQ, by rw [bandMk_positive_word]⟩

/-- Non-example. The inverse of the letter of two distinct strands is not the braid of a word
without inverted letters. -/
theorem bandMk_inv_letter_not_positive {t s : Fin n} (h : t ≠ s) :
    ¬ ∃ Q : List (Fin n × Fin n),
      bandMk n (FreeGroup.mk (Q.map fun x => (x, true))) =
        bandMk n (FreeGroup.mk [((t, s), false)]) := by
  rintro ⟨Q, hQ⟩
  obtain ⟨Q', hQ', h'⟩ := exists_list_of_mem_bandSubmonoid
    ((mem_bandSubmonoid_iff_exists_positive_word _).2 ⟨Q, hQ⟩)
  have h2 := toAdd_exponentSum_bandMk (Q'.map fun x => (x, true)) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hQ' y hy).ne')
  have h3 : ((Q'.map fun x : Fin n × Fin n => (x, true)).countP fun x => x.2 = false) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simp
  rw [bandMk_positive_word, ← h', bandMk_inv_letter, toAdd_exponentSum_inv,
    exponentSum_band h, h3] at h2
  simp only [toAdd_ofAdd] at h2
  omega

end PositiveWords

section Source

/-- Value. A letter written twice represents a pure braid, the full twist of the two strands of
the letter around each other. -/
theorem bandMk_letter_sq_mem_pureBraidGroup (t s : Fin n) :
    bandMk n (FreeGroup.mk [((t, s), true), ((t, s), true)]) ∈ PureBraidGroup n := by
  rw [PureBraidGroup, MonoidHom.mem_ker, toPerm_bandMk]
  simp

/-- Property. The words in the band generators, taken up to the two families of relations,
present the braid group: a family of elements of a group that satisfies the relations is the
image of the letters `(t, s)` with `s < t` under exactly one homomorphism from the braid
group. -/
theorem existsUnique_hom_bandMk {G : Type*} [Group G] (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    ∃! φ : BraidGroup n →* G,
      ∀ t s : Fin n, s < t → φ (bandMk n (FreeGroup.of (t, s))) = f t s := by
  simpa only [bandMk_of] using existsUnique_hom_band f hcomm h₁ h₂

/-- Property. The word problem for words in the band generators is decidable: whether two
words represent the same braid is a computable predicate. -/
theorem computablePred_bandMk_eq (n : ℕ) :
    ComputablePred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2) :=
  (primrecPred_bandWord_eq n).computablePred

end Source

section Conjugacy

/-- Value. The letters of any two pairs of distinct strands represent conjugate braids. -/
theorem isConj_bandMk_letter {t s r q : Fin n} (h : t ≠ s) (h' : r ≠ q) :
    IsConj (bandMk n (FreeGroup.mk [((t, s), true)]))
      (bandMk n (FreeGroup.mk [((r, q), true)])) := by
  have hn : 2 ≤ n := by
    have ht := t.isLt
    have hs := s.isLt
    have hts : t.val ≠ s.val := fun e => h (Fin.ext e)
    omega
  rw [bandMk_letter, bandMk_letter]
  exact (isConj_σ_band ⟨0, by omega⟩ h).symm.trans (isConj_σ_band ⟨0, by omega⟩ h')

/-- Non-example. The letter of two distinct strands and its inverse do not represent conjugate
braids. -/
theorem not_isConj_bandMk_letter_inv {t s : Fin n} (h : t ≠ s) :
    ¬ IsConj (bandMk n (FreeGroup.mk [((t, s), true)]))
      (bandMk n (FreeGroup.mk [((t, s), false)])) := by
  intro h1
  obtain ⟨c, hc⟩ := isConj_iff.1 h1
  have h2 := congrArg (fun b => Multiplicative.toAdd (exponentSum n b)) hc
  simp only [bandMk_letter, bandMk_inv_letter, exponentSum_conj, toAdd_exponentSum_inv,
    exponentSum_band h] at h2
  revert h2
  decide

/-- Property. The conjugacy problem for words in the band generators is decidable: whether two
words represent conjugate braids is a computable predicate. -/
theorem computablePred_isConj_bandMk (n : ℕ) :
    ComputablePred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      IsConj (bandMk n (FreeGroup.mk p.1)) (bandMk n (FreeGroup.mk p.2)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := subsingleton_of_le_one (n := n) (by omega)
    exact (computablePred_bandMk_eq n).of_eq fun p =>
      ⟨fun h => h ▸ IsConj.refl _, fun _ => Subsingleton.elim _ _⟩
  · exact (primrecPred_bandWord_isConj hn).computablePred

end Conjugacy

section NonExamples

/-- Non-example. The letter of two distinct strands does not represent the trivial braid. -/
theorem bandMk_letter_ne_one {t s : Fin n} (h : t ≠ s) :
    bandMk n (FreeGroup.mk [((t, s), true)]) ≠ 1 := by
  rw [bandMk_letter]
  exact band_ne_one h

/-- Non-example. The letter of two distinct strands and its inverse represent distinct
braids. -/
theorem bandMk_letter_ne_inv {t s : Fin n} (h : t ≠ s) :
    bandMk n (FreeGroup.mk [((t, s), true)]) ≠ bandMk n (FreeGroup.mk [((t, s), false)]) := by
  intro h1
  have h2 := congrArg (fun b => Multiplicative.toAdd (exponentSum n b)) h1
  simp only [bandMk_letter, bandMk_inv_letter, toAdd_exponentSum_inv, exponentSum_band h] at h2
  revert h2
  decide

/-- Non-example. The letters of distinct pairs of strands represent distinct braids. -/
theorem bandMk_letter_separates {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : bandMk n (FreeGroup.mk [((t, s), true)]) = bandMk n (FreeGroup.mk [((r, q), true)])) :
    t = r ∧ s = q := by
  rw [bandMk_letter, bandMk_letter] at h
  exact (band_eq_band_iff hst hqr).1 h

/-- Non-example. The order of the letters matters: on three strands the words `(1, 0) (2, 1)`
and `(2, 1) (1, 0)` represent distinct braids. -/
theorem three_bandMk_order :
    bandMk 3 (FreeGroup.mk [((1, 0), true), ((2, 1), true)]) ≠
      bandMk 3 (FreeGroup.mk [((2, 1), true), ((1, 0), true)]) := by
  intro h
  have h1 := congrArg (toPerm 3) h
  rw [toPerm_bandMk, toPerm_bandMk] at h1
  revert h1
  decide

/-- Non-example. On three strands the letter of the two outer strands does not represent an
Artin generator. -/
theorem three_bandMk_outer_ne_σ (i : Fin (3 - 1)) :
    bandMk 3 (FreeGroup.mk [((2, 0), true)]) ≠ σ i := by
  intro h
  have h1 : Equiv.swap (2 : Fin 3) 0 =
      Equiv.swap (⟨i.val, by omega⟩ : Fin 3) ⟨i.val + 1, by omega⟩ := by
    rw [← toPerm_σ_eq_swap, ← h, toPerm_bandMk]
    rfl
  clear h
  revert h1
  revert i
  decide

/-- Non-example. On three strands the letter of the two outer strands does not represent the
mirror conjugate `σ 0 * σ 1 * (σ 0)⁻¹`, which has the same permutation and the same exponent
sum. -/
theorem three_bandMk_outer_ne_mirror :
    bandMk 3 (FreeGroup.mk [((2, 0), true)]) ≠ σ 0 * σ 1 * (σ 0)⁻¹ := by
  rw [three_bandMk_outer]
  exact σ_one_conj_ne_σ_zero_conj

end NonExamples

end BandWordSanity

end Braid

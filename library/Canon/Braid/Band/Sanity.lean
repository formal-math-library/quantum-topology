import Canon.Braid.Band
import Canon.Braid.Perm
import Canon.Braid.ExponentSum
import Canon.Braid.Positive
import Canon.Braid.Pure
import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.BandInvariants
import Canon.Lemmas.Braid.BandEmbedding
import Canon.Lemmas.Braid.DualGarside
import Canon.Lemmas.Garside.BandCancel
import Canon.Lemmas.Braid.TetrahedralModel
import Canon.Lemmas.Braid.Torus

/-!
# Tests for the band generators

Values of the band generators and of `δ_n` on few strands, their permutations and exponent sums,
the pure braids that are squares of band generators,
the two families of relations in the braid group and in the monoid of positive band words, the
universal property of that monoid, its cancellation laws and its embedding in the braid group,
and braids, sets and relations that the definitions exclude: the mirror image of a band
generator, interlaced pairs of strands, inverses of generators, the product of the generators
in increasing order.
-/

namespace Braid

namespace BandSanity

open BraidGroup

variable {n : ℕ}

section Band

/-- Value. The band generator of two neighbouring strands is the Artin generator between
them. -/
theorem band_neighbours (i : Fin (n - 1)) :
    band (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩ = σ i :=
  band_succ i

/-- Value. On three strands the band generator of the two outer strands is the conjugate of
`σ 0` by `σ 1`. -/
theorem band_three_two_zero : band (2 : Fin 3) 0 = σ 1 * σ 0 * (σ 1)⁻¹ := by
  simp [band, descendingSegment, List.finRange_succ]

/-- Value. On four strands the band generator of the strands `0` and `2` is the conjugate of
`σ 0` by `σ 1`. -/
theorem band_four_two_zero : band (2 : Fin 4) 0 = σ 1 * σ 0 * (σ 1)⁻¹ := by
  simp [band, descendingSegment, List.finRange_succ]

/-- Value. On four strands the band generator of the strands `1` and `3` is the conjugate of
`σ 1` by `σ 2`. -/
theorem band_four_three_one : band (3 : Fin 4) 1 = σ 2 * σ 1 * (σ 2)⁻¹ := by
  simp [band, descendingSegment, List.finRange_succ]

/-- Value. On four strands the band generator of the two outer strands is the conjugate of
`σ 0` by `σ 2 * σ 1`. -/
theorem band_four_three_zero :
    band (3 : Fin 4) 0 = σ 2 * σ 1 * σ 0 * (σ 1)⁻¹ * (σ 2)⁻¹ := by
  simp [band, descendingSegment, List.finRange_succ, mul_assoc]

/-- Property. The band generator does not depend on the order of the two strands. -/
theorem band_symm (t s : Fin n) : band t s = band s t :=
  band_comm t s

/-- Degenerate case. The band generator of a strand paired with itself is the trivial braid. -/
theorem band_diag (t : Fin n) : band t t = 1 :=
  band_self t

/-- Property. Raising the upper strand by one conjugates the band generator by the Artin
generator that is crossed. -/
theorem band_raise {t s : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    band (⟨t.val + 1, ht⟩ : Fin n) s =
      σ ⟨t.val, by omega⟩ * band t s * (σ ⟨t.val, by omega⟩)⁻¹ :=
  band_succ_left h ht

/-- Property. For `s < t` the band generator is the conjugate of `σ s` by the product of the
generators `σ (t - 1), …, σ (s + 1)` in decreasing order. -/
theorem band_formula {t s : Fin n} (h : s < t) :
    band t s =
      ((List.range' (s.val + 1) (t.val - (s.val + 1))).reverse.map (σNat n)).prod *
          σ ⟨s.val, by omega⟩ *
        (((List.range' (s.val + 1) (t.val - (s.val + 1))).reverse.map (σNat n)).prod)⁻¹ := by
  have ht := t.isLt
  rw [band_eq_conj h, descendingSegment_eq_prod_range' (by omega)]

/-- Property. The permutation of a band generator is the transposition of its two strands. -/
theorem toPerm_band_eq_swap (t s : Fin n) : toPerm n (band t s) = Equiv.swap t s :=
  toPerm_band t s

/-- Value. The square of a band generator is a pure braid: the strands `t` and `s` make a full
twist around each other and every strand returns to its place. -/
theorem band_sq_mem_pureBraidGroup (t s : Fin n) : band t s ^ 2 ∈ PureBraidGroup n := by
  rw [PureBraidGroup, MonoidHom.mem_ker, map_pow, toPerm_band, sq, Equiv.swap_mul_self]

/-- Non-example. A band generator of two distinct strands is not a pure braid: it exchanges its
two strands. -/
theorem band_not_mem_pureBraidGroup {t s : Fin n} (h : t ≠ s) : band t s ∉ PureBraidGroup n := by
  rw [PureBraidGroup, MonoidHom.mem_ker, toPerm_band]
  intro h1
  have h2 := congrArg (fun f : Equiv.Perm (Fin n) => f t) h1
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h2
  exact h h2.symm

/-- Property. A band generator of two distinct strands has exponent sum one. -/
theorem exponentSum_band_eq {t s : Fin n} (h : t ≠ s) :
    exponentSum n (band t s) = Multiplicative.ofAdd 1 :=
  exponentSum_band h

/-- Property. Every band generator of two distinct strands is conjugate to every Artin
generator. -/
theorem band_isConj_σ (i : Fin (n - 1)) {t s : Fin n} (h : t ≠ s) : IsConj (σ i) (band t s) :=
  isConj_σ_band i h

/-- Property. Band generators of two pairs of strands that are disjoint and do not interlace
commute: the first family of relations. -/
theorem band_relation_comm {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    band t s * band r q = band r q * band t s :=
  (band_commute hst hqr h).eq

/-- Property. For three strands `r < s < t` the three products of two of their band generators
taken in cyclic order agree: the second family of relations. -/
theorem band_relation_triangle {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    band t s * band s r = band t r * band t s ∧ band t r * band t s = band s r * band t r :=
  ⟨band_mul_band hrs hst, band_mul_band' hrs hst⟩

/-- Property. The band generators and the two families of relations present the braid group:
a family of elements of a group that satisfies the relations is the image of the band generators
under exactly one homomorphism from the braid group. -/
theorem existsUnique_hom_of_band_relations {G : Type*} [Group G] (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    ∃! φ : BraidGroup n →* G, ∀ t s : Fin n, s < t → φ (band t s) = f t s :=
  existsUnique_hom_band f hcomm h₁ h₂

/-- Value. On three strands the three products of two band generators in cyclic order are the
braid `σ 1 * σ 0`. -/
theorem band_three_triangle :
    band (2 : Fin 3) 1 * band 1 0 = σ 1 * σ 0 ∧ band (2 : Fin 3) 0 * band 2 1 = σ 1 * σ 0 ∧
      band (1 : Fin 3) 0 * band 2 0 = σ 1 * σ 0 := by
  have h1 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h0 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  rw [h1, h0, band_three_two_zero]
  refine ⟨rfl, by group, ?_⟩
  rw [← mul_assoc, ← mul_assoc, σ_braid (n := 3) (i := 0) (j := 1) rfl, mul_inv_cancel_right]

/-- Value. On four strands the band generators of the pairs `{0, 1}` and `{2, 3}` commute, as
do those of the nested pairs `{1, 2}` and `{0, 3}`. -/
theorem band_four_comm :
    band (1 : Fin 4) 0 * band 3 2 = band 3 2 * band 1 0 ∧
      band (3 : Fin 4) 0 * band 2 1 = band 2 1 * band 3 0 :=
  ⟨(band_commute (by decide) (by decide) (by decide)).eq,
    (band_commute (by decide) (by decide) (by decide)).eq⟩

/-- Non-example. A band generator of two distinct strands is not the trivial braid. -/
theorem band_not_one {t s : Fin n} (h : t ≠ s) : band t s ≠ 1 :=
  band_ne_one h

/-- Non-example. Distinct pairs of strands have distinct band generators. -/
theorem band_separates {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : band t s = band r q) : t = r ∧ s = q :=
  (band_eq_band_iff hst hqr).1 h

/-- Non-example. On three strands the band generator of the outer strands is not the mirror
conjugate `σ 0 * σ 1 * (σ 0)⁻¹`, which has the same permutation and the same exponent sum. -/
theorem band_three_two_zero_ne_mirror : band (2 : Fin 3) 0 ≠ σ 0 * σ 1 * (σ 0)⁻¹ := by
  rw [band_three_two_zero]
  exact σ_one_conj_ne_σ_zero_conj

/-- Non-example. On three strands the band generator of the outer strands is not an Artin
generator. -/
theorem band_three_two_zero_ne_σ (i : Fin (3 - 1)) : band (2 : Fin 3) 0 ≠ σ i := by
  intro h
  have h1 : Equiv.swap (2 : Fin 3) 0 =
      Equiv.swap (⟨i.val, by omega⟩ : Fin 3) ⟨i.val + 1, by omega⟩ := by
    rw [← toPerm_band, h, toPerm_σ_eq_swap]
  clear h
  revert h1
  revert i
  decide

/-- Non-example. On three strands the band generators of the pairs `{0, 1}` and `{1, 2}`, which
share a strand, do not commute. -/
theorem band_three_not_comm : band (1 : Fin 3) 0 * band 2 1 ≠ band 2 1 * band 1 0 := by
  intro h
  have h1 := congrArg (toPerm 3) h
  simp only [map_mul, toPerm_band] at h1
  revert h1
  decide

/-- Non-example. On four strands the band generators of the interlaced pairs `{0, 2}` and
`{1, 3}` do not commute, although their permutations do. -/
theorem band_four_interlaced_not_comm :
    band (2 : Fin 4) 0 * band 3 1 ≠ band 3 1 * band 2 0 := by
  rw [band_four_two_zero, band_four_three_one]
  exact σ_one_conj_mul_σ_two_conj_ne

/-- Non-example. The second family of relations fails with the factors in the other order: on
three strands `band 1 0 * band 2 1` is not `band 2 1 * band 2 0`. -/
theorem band_three_reversed_triangle :
    band (1 : Fin 3) 0 * band 2 1 ≠ band 2 1 * band 2 0 := by
  have h1 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h0 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  rw [h1, h0, band_three_two_zero]
  intro h
  apply σ_one_sq_mul_σ_zero_ne
  rw [pow_two]
  calc (σ 1 * σ 1 * σ 0 : BraidGroup 3) = σ 1 * (σ 1 * σ 0 * (σ 1)⁻¹) * σ 1 := by group
    _ = σ 0 * σ 1 * σ 1 := by rw [← h]
    _ = σ 0 * (σ 1 * σ 1) := by group

end Band

section BandGenerators

/-- Example. The band generator of two distinct strands, in either order, is a member. -/
theorem band_mem_bandGenerators {t s : Fin n} (h : t ≠ s) : band t s ∈ bandGenerators n := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨s, t, h, band_comm t s⟩
  · exact ⟨t, s, h, rfl⟩

/-- Example. Every Artin generator is a band generator. -/
theorem artin_mem_bandGenerators (i : Fin (n - 1)) : σ i ∈ bandGenerators n :=
  σ_mem_bandGenerators i

/-- Example. On three strands the conjugate of `σ 0` by `σ 1` is a band generator that is not
an Artin generator. -/
theorem conj_mem_bandGenerators_three :
    σ 1 * σ 0 * (σ 1)⁻¹ ∈ bandGenerators 3 ∧
      σ 1 * σ 0 * (σ 1)⁻¹ ∉ Set.range (σ : Fin (3 - 1) → BraidGroup 3) := by
  rw [← band_three_two_zero]
  refine ⟨⟨2, 0, by decide, rfl⟩, ?_⟩
  rintro ⟨i, hi⟩
  exact band_three_two_zero_ne_σ i hi.symm

/-- Property. With at least three strands the Artin generators form a proper subset of the set
of band generators. -/
theorem range_σ_ssubset_bandGenerators (hn : 3 ≤ n) :
    Set.range (σ : Fin (n - 1) → BraidGroup n) ⊂ bandGenerators n := by
  rw [Set.ssubset_def]
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact σ_mem_bandGenerators i
  · obtain ⟨i, hi⟩ := h ⟨⟨2, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.2 (by omega), rfl⟩
    have h1 := congrArg (fun b => (toPerm n b ⟨0, by omega⟩).val) hi
    simp only [toPerm_σ_eq_swap, toPerm_band, Equiv.swap_apply_right] at h1
    rw [Equiv.swap_apply_def] at h1
    split_ifs at h1 with h2 h3
    · have h4 := congrArg Fin.val h2
      simp only at h1 h4
      omega
    · have h4 := congrArg Fin.val h3
      simp only at h4
      omega

/-- Value. On two strands the only band generator is `σ 0`. -/
theorem bandGenerators_two : bandGenerators 2 = {σ 0} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, s, hst, rfl⟩
    have ht : t = 1 := by revert hst; revert t s; decide
    have hs : s = 0 := by revert hst; revert t s; decide
    rw [ht, hs]
    exact band_succ (n := 2) 0
  · rintro rfl
    exact σ_mem_bandGenerators (n := 2) 0

/-- Value. On three strands the band generators are `σ 0`, `σ 1` and the conjugate of `σ 0` by
`σ 1`. -/
theorem bandGenerators_three : bandGenerators 3 = {σ 0, σ 1, σ 1 * σ 0 * (σ 1)⁻¹} := by
  have h1 : band (2 : Fin 3) 1 = σ 1 := band_succ (n := 3) 1
  have h0 : band (1 : Fin 3) 0 = σ 0 := band_succ (n := 3) 0
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, s, hst, rfl⟩
    have hts : (t = 1 ∧ s = 0) ∨ (t = 2 ∧ s = 1) ∨ (t = 2 ∧ s = 0) := by
      revert hst; revert t s; decide
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr band_three_two_zero)
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by decide, h0.symm⟩
    · exact ⟨2, 1, by decide, h1.symm⟩
    · exact ⟨2, 0, by decide, band_three_two_zero.symm⟩

/-- Degenerate case. With at most one strand there is no band generator. -/
theorem bandGenerators_of_le_one (hn : n ≤ 1) : bandGenerators n = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨t, s, hst, -⟩
  have := t.isLt
  have : s.val < t.val := hst
  omega

/-- Value. The number of band generators on `n` strands is the number of pairs of strands. -/
theorem ncard_bandGenerators_eq (n : ℕ) : (bandGenerators n).ncard = n.choose 2 :=
  ncard_bandGenerators n

/-- Property. Every band generator has exponent sum one. -/
theorem exponentSum_of_mem_bandGenerators {x : BraidGroup n} (hx : x ∈ bandGenerators n) :
    exponentSum n x = Multiplicative.ofAdd 1 := by
  obtain ⟨t, s, hst, rfl⟩ := hx
  exact exponentSum_band hst.ne'

/-- Property. The permutation of a band generator is a transposition. -/
theorem isSwap_toPerm_of_mem_bandGenerators {x : BraidGroup n} (hx : x ∈ bandGenerators n) :
    (toPerm n x).IsSwap := by
  obtain ⟨t, s, hst, rfl⟩ := hx
  exact ⟨t, s, hst.ne', toPerm_band t s⟩

/-- Property. Any two band generators are conjugate. -/
theorem isConj_of_mem_bandGenerators {x y : BraidGroup n} (hx : x ∈ bandGenerators n)
    (hy : y ∈ bandGenerators n) : IsConj x y := by
  obtain ⟨t, s, hst, rfl⟩ := hx
  obtain ⟨r, q, hqr, rfl⟩ := hy
  have hi : s.val < n - 1 := by have := t.isLt; have : s.val < t.val := hst; omega
  exact (isConj_σ_band ⟨s.val, hi⟩ hst.ne').symm.trans (isConj_σ_band ⟨s.val, hi⟩ hqr.ne')

/-- Property. The band generators generate the braid group. -/
theorem closure_bandGenerators (n : ℕ) : Subgroup.closure (bandGenerators n) = ⊤ := by
  rw [eq_top_iff, ← closure_range_σ n]
  apply Subgroup.closure_mono
  rintro _ ⟨i, rfl⟩
  exact σ_mem_bandGenerators i

/-- Non-example. The trivial braid is not a band generator. -/
theorem one_not_mem_bandGenerators (n : ℕ) : (1 : BraidGroup n) ∉ bandGenerators n := by
  rintro ⟨t, s, hst, h⟩
  exact band_ne_one hst.ne' h.symm

/-- Non-example. The inverse of an Artin generator is not a band generator. -/
theorem σ_inv_not_mem_bandGenerators (i : Fin (n - 1)) : (σ i)⁻¹ ∉ bandGenerators n := by
  intro h
  have h1 := congrArg Multiplicative.toAdd (exponentSum_of_mem_bandGenerators h)
  rw [toAdd_exponentSum_σ_inv] at h1
  exact absurd h1 (by decide)

/-- Non-example. The square of an Artin generator is not a band generator. -/
theorem σ_sq_not_mem_bandGenerators (i : Fin (n - 1)) : σ i ^ 2 ∉ bandGenerators n := by
  intro h
  have h1 := congrArg Multiplicative.toAdd (exponentSum_of_mem_bandGenerators h)
  rw [toAdd_exponentSum_σ_pow] at h1
  exact absurd h1 (by decide)

/-- Non-example. On three strands the mirror conjugate `σ 0 * σ 1 * (σ 0)⁻¹` is not a band
generator. -/
theorem mirror_not_mem_bandGenerators_three : σ 0 * σ 1 * (σ 0)⁻¹ ∉ bandGenerators 3 := by
  rintro ⟨t, s, hst, h⟩
  have h1 := congrArg (toPerm 3) h
  rw [toPerm_band] at h1
  simp only [map_mul, map_inv, toPerm_σ_eq_swap] at h1
  have key : ∀ t s : Fin 3, s < t →
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ = Equiv.swap t s →
      t = 2 ∧ s = 0 := by
    decide
  have hts := key t s hst h1
  rw [hts.1, hts.2] at h
  exact band_three_two_zero_ne_mirror h.symm

end BandGenerators

section BandSubmonoid

/-- Example. Every band generator is a product of band generators. -/
theorem bandGenerators_subset_bandSubmonoid (n : ℕ) :
    bandGenerators n ⊆ (bandSubmonoid n : Set (BraidGroup n)) :=
  Submonoid.subset_closure

/-- Example. On three strands the braid `σ 0 * (σ 1 * σ 0 * (σ 1)⁻¹)`, a product of two band
generators, belongs to the submonoid. -/
theorem σ_mul_conj_mem_bandSubmonoid_three :
    σ 0 * (σ 1 * σ 0 * (σ 1)⁻¹) ∈ bandSubmonoid 3 := by
  rw [← band_three_two_zero]
  exact mul_mem (σ_mem_bandSubmonoid (n := 3) 0) (band_mem_bandSubmonoid (n := 3) 2 0)

/-- Example. The element `δ_n` is a product of band generators. -/
theorem dualGarside_mem (n : ℕ) : dualGarside n ∈ bandSubmonoid n :=
  dualGarside_mem_bandSubmonoid n

/-- Property. Every positive braid is a product of band generators. -/
theorem positiveSubmonoid_le (n : ℕ) : positiveSubmonoid n ≤ bandSubmonoid n :=
  positiveSubmonoid_le_bandSubmonoid n

/-- Property. On three strands the band generator of the outer strands is a product of band
generators that is not a positive braid. -/
theorem band_three_two_zero_not_positive :
    band (2 : Fin 3) 0 ∈ bandSubmonoid 3 ∧ band (2 : Fin 3) 0 ∉ positiveSubmonoid 3 := by
  refine ⟨band_mem_bandSubmonoid (n := 3) 2 0, fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_range_σ_of_mem_positiveSubmonoid h
    (by rw [exponentSum_band (by decide)]; rfl)
  exact band_three_two_zero_ne_σ i hi.symm

/-- Property. A product of band generators has nonnegative exponent sum. -/
theorem exponentSum_nonneg_of_mem_bandSubmonoid {x : BraidGroup n} (hx : x ∈ bandSubmonoid n) :
    0 ≤ Multiplicative.toAdd (exponentSum n x) :=
  toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hx

/-- Property. The products of band generators with exponent sum one are the band generators. -/
theorem mem_bandGenerators_iff {x : BraidGroup n} :
    x ∈ bandGenerators n ↔
      x ∈ bandSubmonoid n ∧ Multiplicative.toAdd (exponentSum n x) = 1 :=
  ⟨fun h => ⟨Submonoid.subset_closure h, by rw [exponentSum_of_mem_bandGenerators h]; rfl⟩,
    fun h => mem_bandGenerators_of_mem_bandSubmonoid h.1 h.2⟩

/-- Property. A product of band generators whose inverse is a product of band generators is the
trivial braid. -/
theorem eq_one_of_inv_mem {x : BraidGroup n} (hx : x ∈ bandSubmonoid n)
    (hx' : x⁻¹ ∈ bandSubmonoid n) : x = 1 :=
  eq_one_of_inv_mem_bandSubmonoid hx hx'

/-- Property. Every braid is a power of `δ_n`, possibly with negative exponent, times a product
of band generators. -/
theorem exists_dualGarside_zpow_mul (W : BraidGroup n) :
    ∃ p : ℤ, ∃ Q ∈ bandSubmonoid n, W = dualGarside n ^ p * Q :=
  exists_zpow_mul_mem_bandSubmonoid W

/-- Value. On two strands the products of band generators are the powers of `σ 0` with natural
exponent. -/
theorem bandSubmonoid_two : bandSubmonoid 2 = Submonoid.powers (σ 0) := by
  unfold bandSubmonoid
  rw [bandGenerators_two, Submonoid.powers_eq_closure]

/-- Degenerate case. With at most one strand every braid is a product of band generators. -/
theorem bandSubmonoid_of_le_one (hn : n ≤ 1) : bandSubmonoid n = ⊤ := by
  have := subsingleton_of_le_one hn
  exact Subsingleton.elim _ _

/-- Non-example. The inverse of an Artin generator is not a product of band generators. -/
theorem σ_inv_not_mem (i : Fin (n - 1)) : (σ i)⁻¹ ∉ bandSubmonoid n :=
  σ_inv_not_mem_bandSubmonoid i

/-- Non-example. With at least two strands the products of band generators do not exhaust the
braid group. -/
theorem bandSubmonoid_ne_top (hn : 2 ≤ n) : bandSubmonoid n ≠ ⊤ := by
  intro h
  apply σ_inv_not_mem_bandSubmonoid (⟨0, by omega⟩ : Fin (n - 1))
  rw [h]
  exact Submonoid.mem_top _

end BandSubmonoid

section DualGarside

/-- Degenerate case. With at most one strand `δ_n` is the trivial braid. -/
theorem dualGarside_of_le_one (hn : n ≤ 1) : dualGarside n = 1 := by
  have := subsingleton_of_le_one hn
  exact Subsingleton.elim _ _

/-- Value. On two strands `δ` is the generator. -/
theorem dualGarside_two : dualGarside 2 = σ 0 := by
  simp [dualGarside, descendingSegment, List.finRange_succ]

/-- Value. On three strands `δ` is `σ 1 * σ 0`. -/
theorem dualGarside_three : dualGarside 3 = σ 1 * σ 0 := by
  simp [dualGarside, descendingSegment, List.finRange_succ]

/-- Value. On four strands `δ` is `σ 2 * σ 1 * σ 0`. -/
theorem dualGarside_four : dualGarside 4 = σ 2 * σ 1 * σ 0 := by
  simp [dualGarside, descendingSegment, List.finRange_succ, mul_assoc]

/-- Value. On five strands `δ` is `σ 3 * σ 2 * σ 1 * σ 0`. -/
theorem dualGarside_five : dualGarside 5 = σ 3 * σ 2 * σ 1 * σ 0 := by
  simp [dualGarside, descendingSegment, List.finRange_succ, mul_assoc]

/-- Property. The element `δ_n` is the product of all Artin generators, the one of largest
index first. -/
theorem dualGarside_eq_prod_σ (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map σ).prod :=
  dualGarside_eq_prod n

/-- Property. The element `δ_n` is the product of the band generators of neighbouring strands,
the pair of largest strands first. -/
theorem dualGarside_eq_prod_neighbours (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map fun i : Fin (n - 1) =>
      band (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩).prod :=
  dualGarside_eq_prod_band n

/-- Value. On three strands `δ` is each of the three products of two band generators in cyclic
order. -/
theorem dualGarside_three_factorisations :
    band (2 : Fin 3) 1 * band 1 0 = dualGarside 3 ∧
      band (2 : Fin 3) 0 * band 2 1 = dualGarside 3 ∧
        band (1 : Fin 3) 0 * band 2 0 = dualGarside 3 := by
  rw [dualGarside_three]
  exact band_three_triangle

/-- Property. The element `δ_n` is the first descending run in the Garside element. -/
theorem dualGarside_eq_descendingRun (h : 0 < n - 1) :
    dualGarside n = descendingRun (⟨0, h⟩ : Fin (n - 1)) := by
  rw [dualGarside_eq_prod, descendingRun, List.filter_eq_self.2]
  intro j _
  simp [Fin.le_def]

/-- Value. On three strands the Garside element is `δ` times `σ 1`. -/
theorem garside_three : garside 3 = dualGarside 3 * σ 1 := by
  simp [garside, descendingRun, dualGarside, descendingSegment, List.finRange_succ, Fin.le_def,
    mul_assoc]

/-- Property. The element `δ_n` is a positive braid. -/
theorem dualGarside_mem_positiveSubmonoid (n : ℕ) : dualGarside n ∈ positiveSubmonoid n := by
  rw [dualGarside_eq_prod]
  exact prod_map_σ_mem_positiveSubmonoid _

/-- Property. The exponent sum of `δ_n` is `n - 1`. -/
theorem exponentSum_dualGarside (n : ℕ) :
    Multiplicative.toAdd (exponentSum n (dualGarside n)) = ((n - 1 : ℕ) : ℤ) :=
  toAdd_exponentSum_dualGarside n

/-- Property. The permutation of `δ_n` sends the point `0` to the last point. -/
theorem toPerm_dualGarside_zero (hn : 0 < n) :
    toPerm n (dualGarside n) ⟨0, hn⟩ = ⟨n - 1, by omega⟩ :=
  toPerm_dualGarside_apply_zero hn

/-- Property. The permutation of `δ_n` lowers every point other than `0` by one: it is a cycle
of length `n`. -/
theorem toPerm_dualGarside_pos (x : Fin n) (hx : 0 < x.val) :
    toPerm n (dualGarside n) x = ⟨x.val - 1, by omega⟩ :=
  toPerm_dualGarside_apply_pos x hx

/-- Value. On three strands the permutation of `δ` is the cycle `0 ↦ 2 ↦ 1 ↦ 0`. -/
theorem toPerm_dualGarside_three :
    toPerm 3 (dualGarside 3) 0 = 2 ∧ toPerm 3 (dualGarside 3) 1 = 0 ∧
      toPerm 3 (dualGarside 3) 2 = 1 := by
  rw [dualGarside_three, map_mul, toPerm_σ_eq_swap, toPerm_σ_eq_swap]
  decide

/-- Property. Conjugation by `δ_n` lowers the index of an Artin generator by one. -/
theorem dualGarside_conj_σ {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    dualGarside n * σ j * (dualGarside n)⁻¹ = σ i := by
  rw [dualGarside_mul_σ h, mul_inv_cancel_right]

/-- Property. Conjugation by `δ_n` lowers both strands of a band generator by one. -/
theorem dualGarside_conj_band_succ {t s : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    dualGarside n * band (⟨t.val + 1, ht⟩ : Fin n) ⟨s.val + 1, by omega⟩ * (dualGarside n)⁻¹ =
      band t s :=
  dualGarside_conj_band h ht

/-- Property. Every band generator is a left divisor of `δ_n` among the products of band
generators. -/
theorem band_left_divides_dualGarside {t s : Fin n} (h : t ≠ s) :
    ∃ Q ∈ bandSubmonoid n, band t s * Q = dualGarside n :=
  exists_band_mul_eq_dualGarside h

/-- Property. Conjugation by `δ_n` sends the band generator of the strands `0` and `t` to the
band generator of the strands `t - 1` and `n - 1`: the strand `0` wraps around to the last
one. -/
theorem dualGarside_conj_band_zero {t : Fin n} (ht : 0 < t.val) :
    dualGarside n * band t ⟨0, by omega⟩ * (dualGarside n)⁻¹ =
      band (⟨n - 1, by omega⟩ : Fin n) ⟨t.val - 1, by omega⟩ := by
  have hn := t.isLt
  rw [dualGarside_eq_descProd, band_eq_artinBand (Fin.mk_lt_mk.2 ht),
    band_eq_artinBand (Fin.mk_lt_mk.2 (by omega))]
  have key := (σNat_rel n).conj_band_zero (k := t.val - 1) (by omega)
  have e : t.val - 1 + 1 = t.val - 0 := by omega
  rw [e] at key
  exact key

/-- Value. On three strands conjugation by `δ` permutes the three band generators
cyclically. -/
theorem dualGarside_three_conj_band :
    dualGarside 3 * band (1 : Fin 3) 0 * (dualGarside 3)⁻¹ = band 2 0 ∧
      dualGarside 3 * band (2 : Fin 3) 0 * (dualGarside 3)⁻¹ = band 2 1 ∧
        dualGarside 3 * band (2 : Fin 3) 1 * (dualGarside 3)⁻¹ = band 1 0 :=
  ⟨dualGarside_conj_band_zero (n := 3) (t := 1) (by decide),
    dualGarside_conj_band_zero (n := 3) (t := 2) (by decide),
    dualGarside_conj_band_succ (n := 3) (t := 1) (s := 0) (by decide) (by decide)⟩

/-- Property. Conjugation by `δ_n` and by its inverse preserve the products of band
generators. -/
theorem dualGarside_conj_mem_bandSubmonoid {x : BraidGroup n} (hx : x ∈ bandSubmonoid n) :
    dualGarside n * x * (dualGarside n)⁻¹ ∈ bandSubmonoid n ∧
      (dualGarside n)⁻¹ * x * dualGarside n ∈ bandSubmonoid n :=
  ⟨DualGarside.dualGarside_conj_mem hx, DualGarside.dualGarside_inv_conj_mem hx⟩

/-- Property. Every band generator is a right divisor of `δ_n` among the products of band
generators. -/
theorem band_right_divides_dualGarside {t s : Fin n} (h : t ≠ s) :
    ∃ Q ∈ bandSubmonoid n, Q * band t s = dualGarside n := by
  obtain ⟨Q, hQ, e⟩ := band_left_divides_dualGarside h
  refine ⟨dualGarside n * Q * (dualGarside n)⁻¹, (dualGarside_conj_mem_bandSubmonoid hQ).1, ?_⟩
  rw [← e]
  group

/-- Property. Among the products of band generators the left divisors of `δ_n` are its right
divisors. -/
theorem left_divisors_dualGarside_eq_right_divisors (n : ℕ) :
    {x : BraidGroup n | x ∈ bandSubmonoid n ∧ ∃ y ∈ bandSubmonoid n, x * y = dualGarside n} =
      {x : BraidGroup n | x ∈ bandSubmonoid n ∧ ∃ y ∈ bandSubmonoid n, y * x = dualGarside n} := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, e⟩
    refine ⟨hx, dualGarside n * y * (dualGarside n)⁻¹,
      (dualGarside_conj_mem_bandSubmonoid hy).1, ?_⟩
    rw [← e]
    group
  · rintro ⟨hx, y, hy, e⟩
    refine ⟨hx, (dualGarside n)⁻¹ * y * dualGarside n,
      (dualGarside_conj_mem_bandSubmonoid hy).2, ?_⟩
    rw [← e]
    group

/-- Property. The left divisors of `δ_n` among the products of band generators generate all
products of band generators. -/
theorem closure_left_divisors_dualGarside (n : ℕ) :
    Submonoid.closure
        {x : BraidGroup n | x ∈ bandSubmonoid n ∧ ∃ y ∈ bandSubmonoid n, x * y = dualGarside n} =
      bandSubmonoid n := by
  apply le_antisymm
  · exact Submonoid.closure_le.2 fun x hx => hx.1
  · unfold bandSubmonoid
    apply Submonoid.closure_mono
    rintro x ⟨t, s, h, rfl⟩
    exact ⟨Submonoid.subset_closure ⟨t, s, h, rfl⟩, band_left_divides_dualGarside (ne_of_gt h)⟩

/-- Value. On three strands the left divisors of `δ` among the products of band generators are
the trivial braid, the three band generators and `δ` itself. -/
theorem left_divisors_dualGarside_three :
    {x : BraidGroup 3 | x ∈ bandSubmonoid 3 ∧ ∃ y ∈ bandSubmonoid 3, x * y = dualGarside 3} =
      {1, σ 0, σ 1, σ 1 * σ 0 * (σ 1)⁻¹, σ 1 * σ 0} := by
  have h20 : σ 1 * σ 0 * (σ 1)⁻¹ ∈ bandSubmonoid 3 := by
    rw [← band_three_two_zero]
    exact band_mem_bandSubmonoid (n := 3) 2 0
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    have ex := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hx
    have ey := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hy
    have e : Multiplicative.toAdd (exponentSum 3 x) + Multiplicative.toAdd (exponentSum 3 y) =
        ((3 - 1 : ℕ) : ℤ) := by
      rw [← toAdd_exponentSum_mul, hxy, toAdd_exponentSum_dualGarside]
    have e2 : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
    rcases (show Multiplicative.toAdd (exponentSum 3 x) = 0 ∨
        Multiplicative.toAdd (exponentSum 3 x) = 1 ∨
          Multiplicative.toAdd (exponentSum 3 y) = 0 by omega) with h | h | h
    · exact Or.inl (eq_one_of_mem_bandSubmonoid hx h)
    · have hmem := mem_bandGenerators_of_mem_bandSubmonoid hx h
      rw [bandGenerators_three] at hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [eq_one_of_mem_bandSubmonoid hy h, mul_one, dualGarside_three] at hxy
      exact Or.inr (Or.inr (Or.inr (Or.inr hxy)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨one_mem _, dualGarside 3, dualGarside_mem_bandSubmonoid 3, one_mul _⟩
    · refine ⟨σ_mem_bandSubmonoid (n := 3) 0, σ 1 * σ 0 * (σ 1)⁻¹, h20, ?_⟩
      rw [dualGarside_three, ← mul_assoc, ← mul_assoc, σ_braid (n := 3) (i := 0) (j := 1) rfl,
        mul_inv_cancel_right]
    · exact ⟨σ_mem_bandSubmonoid (n := 3) 1, σ 0, σ_mem_bandSubmonoid (n := 3) 0,
        dualGarside_three.symm⟩
    · refine ⟨h20, σ 1, σ_mem_bandSubmonoid (n := 3) 1, ?_⟩
      rw [dualGarside_three, inv_mul_cancel_right]
    · refine ⟨?_, 1, one_mem _, ?_⟩
      · rw [← dualGarside_three]
        exact dualGarside_mem_bandSubmonoid 3
      · rw [dualGarside_three, mul_one]

/-- Value. On three strands `δ` has five left divisors among the products of band generators:
the third Catalan number. -/
theorem ncard_left_divisors_dualGarside_three :
    {x : BraidGroup 3 |
      x ∈ bandSubmonoid 3 ∧ ∃ y ∈ bandSubmonoid 3, x * y = dualGarside 3}.ncard = 5 := by
  rw [left_divisors_dualGarside_three, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    repeat' apply And.intro
  all_goals
    intro h
    have h1 := congrArg (toPerm 3) h
    simp only [map_one, map_mul, map_inv, toPerm_σ_eq_swap] at h1
    revert h1
    decide

/-- Non-example. On three strands `δ` is not the product of the generators in increasing
order. -/
theorem dualGarside_three_ne_ascending : dualGarside 3 ≠ σ 0 * σ 1 := by
  rw [dualGarside_three]
  intro h
  have h1 := congrArg (toPerm 3) h
  simp only [map_mul, toPerm_σ_eq_swap] at h1
  revert h1
  decide

/-- Non-example. With at least two strands `δ_n` is not the trivial braid. -/
theorem dualGarside_ne_one (hn : 2 ≤ n) : dualGarside n ≠ 1 := by
  intro h
  have h1 := toAdd_exponentSum_dualGarside n
  rw [h, map_one] at h1
  have h2 : (0 : ℤ) = ((n - 1 : ℕ) : ℤ) := h1
  omega

/-- Property. The `n`-th power of `δ_n` is the full twist on `n` strands: the square of the
Garside element. -/
theorem dualGarside_pow_eq_garside_sq (n : ℕ) : dualGarside n ^ n = garside n ^ 2 := by
  have h := garside_mul_torusBraid n n
  rw [torusBraid_self, ← pow_succ', pow_succ] at h
  exact (mul_right_cancel h).symm

/-- Non-example. On three strands `δ` is not the Garside element. -/
theorem dualGarside_three_ne_garside : dualGarside 3 ≠ garside 3 := by
  rw [garside_three]
  intro h
  have h1 := congrArg (fun b => Multiplicative.toAdd (exponentSum 3 b)) h
  simp only [toAdd_exponentSum_mul, toAdd_exponentSum_σ] at h1
  omega

/-- Non-example. On three strands `δ` does not commute with `σ 0`. -/
theorem dualGarside_three_not_central : dualGarside 3 * σ 0 ≠ σ 0 * dualGarside 3 := by
  rw [dualGarside_three]
  intro h
  have h1 := congrArg (toPerm 3) h
  simp only [map_mul, toPerm_σ_eq_swap] at h1
  revert h1
  decide

end DualGarside

section BandMonoid

/-- Property. The generator does not depend on the order of the two strands. -/
theorem a_symm (t s : Fin n) : BandMonoid.a t s = BandMonoid.a s t :=
  BandMonoid.a_comm t s

/-- Degenerate case. The generator of a strand paired with itself is the identity. -/
theorem a_diag (t : Fin n) : BandMonoid.a t t = 1 :=
  BandMonoid.a_self t

/-- Property. Generators of two pairs of strands that are disjoint and do not interlace commute:
the first family of relations. -/
theorem a_relation_comm {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    BandMonoid.a t s * BandMonoid.a r q = BandMonoid.a r q * BandMonoid.a t s :=
  BandMonoid.a_mul_a_comm hst hqr h

/-- Property. For three strands `r < s < t` the three products of two of their generators taken
in cyclic order agree: the second family of relations. -/
theorem a_relation_triangle {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    BandMonoid.a t s * BandMonoid.a s r = BandMonoid.a t r * BandMonoid.a t s ∧
      BandMonoid.a t r * BandMonoid.a t s = BandMonoid.a s r * BandMonoid.a t r :=
  ⟨BandMonoid.a_mul_a hrs hst, BandMonoid.a_mul_a' hrs hst⟩

/-- Example. On three strands the three products of two generators in cyclic order agree. -/
theorem a_three_triangle :
    BandMonoid.a (2 : Fin 3) 1 * BandMonoid.a 1 0 = BandMonoid.a 2 0 * BandMonoid.a 2 1 ∧
      BandMonoid.a (2 : Fin 3) 0 * BandMonoid.a 2 1 = BandMonoid.a 1 0 * BandMonoid.a 2 0 :=
  ⟨BandMonoid.a_mul_a (by decide) (by decide), BandMonoid.a_mul_a' (by decide) (by decide)⟩

/-- Example. On four strands the generators of the pairs `{0, 1}` and `{2, 3}` commute, as do
those of the nested pairs `{1, 2}` and `{0, 3}`. -/
theorem a_four_comm :
    BandMonoid.a (1 : Fin 4) 0 * BandMonoid.a 3 2 = BandMonoid.a 3 2 * BandMonoid.a 1 0 ∧
      BandMonoid.a (3 : Fin 4) 0 * BandMonoid.a 2 1 = BandMonoid.a 2 1 * BandMonoid.a 3 0 :=
  ⟨BandMonoid.a_mul_a_comm (by decide) (by decide) (by decide),
    BandMonoid.a_mul_a_comm (by decide) (by decide) (by decide)⟩

/-- Property. The universal property of the presentation: a family of elements of a monoid that
satisfies the two families of relations is the image of the generators under exactly one
homomorphism. -/
theorem existsUnique_hom {M : Type*} [Monoid M] (f : Fin n → Fin n → M)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    ∃! φ : BandMonoid n →* M, ∀ t s : Fin n, s < t → φ (BandMonoid.a t s) = f t s :=
  ⟨BandMonoid.lift f hcomm h₁ h₂, fun _ _ h => BandMonoid.lift_a f hcomm h₁ h₂ h,
    fun φ hφ => BandMonoid.hom_ext fun t s h => by
      rw [hφ t s h, BandMonoid.lift_a f hcomm h₁ h₂ h]⟩

/-- Property. The generators generate the monoid. -/
theorem closure_generators (n : ℕ) :
    Submonoid.closure {x : BandMonoid n | ∃ t s : Fin n, s < t ∧ x = BandMonoid.a t s} = ⊤ :=
  BandMonoid.closure_a n

/-- Property. There is a homomorphism to the braid group that sends generators to band
generators; its image is the submonoid generated by the band generators. -/
theorem exists_hom_braidGroup (n : ℕ) :
    ∃ φ : BandMonoid n →* BraidGroup n,
      (∀ t s : Fin n, φ (BandMonoid.a t s) = band t s) ∧
        MonoidHom.mrange φ = bandSubmonoid n :=
  ⟨BandMonoid.toBraidGroup n, BandMonoid.toBraidGroup_a, BandMonoid.mrange_toBraidGroup n⟩

/-- Property. The monoid is left cancellative. -/
theorem mul_left_cancel_bandMonoid {X Y Z : BandMonoid n} (h : X * Y = X * Z) : Y = Z :=
  BandMonoid.mul_left_cancel' h

/-- Property. The monoid is right cancellative. -/
theorem mul_right_cancel_bandMonoid {X Y Z : BandMonoid n} (h : X * Z = Y * Z) : X = Y :=
  BandMonoid.mul_right_cancel' h

/-- Property. A homomorphism to the braid group that sends generators to band generators is
injective: the monoid embeds in the braid group. -/
theorem hom_braidGroup_injective (φ : BandMonoid n →* BraidGroup n)
    (hφ : ∀ t s : Fin n, φ (BandMonoid.a t s) = band t s) : Function.Injective φ := by
  have h : φ = BandMonoid.toBraidGroup n :=
    BandMonoid.hom_ext fun t s _ => by rw [hφ, BandMonoid.toBraidGroup_a]
  rw [h]
  exact BandMonoid.toBraidGroup_injective_of_cancel
    (fun _ _ _ h => BandMonoid.mul_left_cancel' h) (fun _ _ _ h => BandMonoid.mul_right_cancel' h)

/-- Property. The monoid is isomorphic to the submonoid of the braid group generated by the
band generators, by an isomorphism that sends generators to band generators. -/
theorem exists_mulEquiv_bandSubmonoid (n : ℕ) :
    ∃ e : BandMonoid n ≃* bandSubmonoid n,
      ∀ t s : Fin n, (e (BandMonoid.a t s) : BraidGroup n) = band t s := by
  have hmem : ∀ x : BandMonoid n, BandMonoid.toBraidGroup n x ∈ bandSubmonoid n := fun x => by
    rw [← BandMonoid.mrange_toBraidGroup]
    exact ⟨x, rfl⟩
  have hbij : Function.Bijective
      ((BandMonoid.toBraidGroup n).codRestrict (bandSubmonoid n) hmem) := by
    constructor
    · intro x y h
      exact hom_braidGroup_injective (BandMonoid.toBraidGroup n) BandMonoid.toBraidGroup_a
        (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ : (y : BraidGroup n) ∈ MonoidHom.mrange (BandMonoid.toBraidGroup n) := by
        rw [BandMonoid.mrange_toBraidGroup]
        exact y.2
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨MulEquiv.ofBijective _ hbij, fun t s => BandMonoid.toBraidGroup_a t s⟩

/-- Value. A homomorphism to the braid group that sends generators to band generators sends the
product of the generators of neighbouring strands, in decreasing order, to `δ_n`. -/
theorem hom_prod_a_eq_dualGarside (φ : BandMonoid n →* BraidGroup n)
    (hφ : ∀ t s : Fin n, φ (BandMonoid.a t s) = band t s) :
    φ ((List.finRange (n - 1)).reverse.map fun i : Fin (n - 1) =>
      BandMonoid.a (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩).prod = dualGarside n := by
  rw [map_list_prod, List.map_map, dualGarside_eq_prod_neighbours]
  exact congrArg List.prod (List.map_congr_left fun i _ => hφ _ _)

/-- Value. In the monoid on three strands the element `a 2 1 * a 1 0`, which the comparison with
the braid group sends to `δ`, has five left divisors: the third Catalan number. -/
theorem ncard_left_divisors_a_three :
    {x : BandMonoid 3 | ∃ y, x * y = BandMonoid.a 2 1 * BandMonoid.a 1 0}.ncard = 5 := by
  obtain ⟨e, he⟩ := exists_mulEquiv_bandSubmonoid 3
  rw [← ncard_left_divisors_dualGarside_three]
  have hinj : Function.Injective fun x : BandMonoid 3 => (e x : BraidGroup 3) :=
    Subtype.val_injective.comp e.injective
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨y, hxy⟩, rfl⟩
    refine ⟨(e x).2, (e y : BraidGroup 3), (e y).2, ?_⟩
    have h1 := congrArg (fun w => (e w : BraidGroup 3)) hxy
    simp only [map_mul, Submonoid.coe_mul, he] at h1
    rw [h1]
    exact dualGarside_three_factorisations.1
  · rintro ⟨hz, w, hw, hzw⟩
    refine ⟨e.symm ⟨z, hz⟩, ⟨e.symm ⟨w, hw⟩, ?_⟩, by simp⟩
    apply e.injective
    apply Subtype.ext
    simp only [map_mul, Submonoid.coe_mul, MulEquiv.apply_symm_apply, he]
    rw [hzw]
    exact dualGarside_three_factorisations.1.symm

/-- Property. The number of letters of a positive band word is well defined: there is a
homomorphism to the natural numbers that is `1` on every generator of two distinct strands. -/
theorem exists_length (n : ℕ) :
    ∃ l : BandMonoid n →* Multiplicative ℕ,
      ∀ t s : Fin n, t ≠ s → l (BandMonoid.a t s) = Multiplicative.ofAdd 1 :=
  ⟨BandMonoid.length n, fun _ _ h => BandMonoid.length_a h⟩

/-- Non-example. A generator of two distinct strands is not the identity. -/
theorem a_ne_one {t s : Fin n} (h : t ≠ s) : BandMonoid.a t s ≠ 1 := by
  intro h1
  have h2 := BandMonoid.length_a h
  rw [h1, map_one] at h2
  exact absurd h2 (by decide)

/-- Non-example. A generator of two distinct strands has no inverse. -/
theorem a_not_isUnit {t s : Fin n} (h : t ≠ s) : ¬ IsUnit (BandMonoid.a t s) := by
  intro hu
  have h1 := hu.map (BandMonoid.length n)
  rw [BandMonoid.length_a h] at h1
  have h2 : Multiplicative.ofAdd 1 = (1 : Multiplicative ℕ) := by
    obtain ⟨u, hu⟩ := h1
    have h3 : Multiplicative.toAdd (u : Multiplicative ℕ) +
        Multiplicative.toAdd ((u⁻¹ : (Multiplicative ℕ)ˣ) : Multiplicative ℕ) = 0 :=
      congrArg Multiplicative.toAdd u.mul_inv
    rw [← hu]
    exact congrArg Multiplicative.ofAdd (show Multiplicative.toAdd (u : Multiplicative ℕ) = 0
      by omega)
  exact absurd h2 (by decide)

/-- Non-example. Distinct pairs of strands have distinct generators. -/
theorem a_separates {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : BandMonoid.a t s = BandMonoid.a r q) : t = r ∧ s = q := by
  have h1 := congrArg (BandMonoid.toBraidGroup n) h
  rw [BandMonoid.toBraidGroup_a, BandMonoid.toBraidGroup_a] at h1
  exact (band_eq_band_iff hst hqr).1 h1

/-- Non-example. On three strands the generators of the pairs `{0, 1}` and `{1, 2}`, which
share a strand, do not commute. -/
theorem a_three_not_comm :
    BandMonoid.a (1 : Fin 3) 0 * BandMonoid.a 2 1 ≠ BandMonoid.a 2 1 * BandMonoid.a 1 0 := by
  intro h
  have h1 := congrArg (BandMonoid.toBraidGroup 3) h
  simp only [map_mul, BandMonoid.toBraidGroup_a] at h1
  exact band_three_not_comm h1

/-- Non-example. On four strands the generators of the interlaced pairs `{0, 2}` and `{1, 3}`
do not commute. -/
theorem a_four_interlaced_not_comm :
    BandMonoid.a (2 : Fin 4) 0 * BandMonoid.a 3 1 ≠ BandMonoid.a 3 1 * BandMonoid.a 2 0 := by
  intro h
  have h1 := congrArg (BandMonoid.toBraidGroup 4) h
  simp only [map_mul, BandMonoid.toBraidGroup_a] at h1
  exact band_four_interlaced_not_comm h1

/-- Non-example. The second family of relations fails with the factors in the other order: on
three strands `a 1 0 * a 2 1` is not `a 2 1 * a 2 0`. -/
theorem a_three_reversed_triangle :
    BandMonoid.a (1 : Fin 3) 0 * BandMonoid.a 2 1 ≠ BandMonoid.a 2 1 * BandMonoid.a 2 0 := by
  intro h
  have h1 := congrArg (BandMonoid.toBraidGroup 3) h
  simp only [map_mul, BandMonoid.toBraidGroup_a] at h1
  exact band_three_reversed_triangle h1

/-- Degenerate case. With at most one strand the monoid is trivial. -/
theorem subsingleton_bandMonoid (hn : n ≤ 1) : Subsingleton (BandMonoid n) := by
  have key : ∀ x : BandMonoid n, x = 1 := by
    intro x
    have hx : x ∈ Submonoid.closure
        {x : BandMonoid n | ∃ t s : Fin n, s < t ∧ x = BandMonoid.a t s} := by
      rw [BandMonoid.closure_a]
      exact Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨t, s, hst, -⟩ := hy
      have := t.isLt
      have : s.val < t.val := hst
      omega
    | one => rfl
    | mul y z _ _ hy hz => rw [hy, hz, mul_one]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- Value. On two strands the monoid is the free monoid on its single generator: it is
isomorphic to the natural numbers, the generator corresponding to `1`. -/
theorem two_equiv_nat :
    ∃ e : BandMonoid 2 ≃* Multiplicative ℕ, e (BandMonoid.a 1 0) = Multiplicative.ofAdd 1 := by
  have hpow : ∀ x : BandMonoid 2, ∃ k : ℕ, x = BandMonoid.a (1 : Fin 2) 0 ^ k := by
    intro x
    have hx : x ∈ Submonoid.closure
        {x : BandMonoid 2 | ∃ t s : Fin 2, s < t ∧ x = BandMonoid.a t s} := by
      rw [BandMonoid.closure_a]
      exact Submonoid.mem_top x
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨t, s, hst, rfl⟩ := hy
      have ht : t = 1 := by revert hst; revert t s; decide
      have hs : s = 0 := by revert hst; revert t s; decide
      exact ⟨1, by rw [ht, hs, pow_one]⟩
    | one => exact ⟨0, (pow_zero _).symm⟩
    | mul y z _ _ hy hz =>
      obtain ⟨j, rfl⟩ := hy
      obtain ⟨k, rfl⟩ := hz
      exact ⟨j + k, (pow_add _ _ _).symm⟩
  have hlen : BandMonoid.length 2 (BandMonoid.a (1 : Fin 2) 0) = Multiplicative.ofAdd 1 :=
    BandMonoid.length_a (by decide)
  have hbij : Function.Bijective (BandMonoid.length 2) := by
    constructor
    · intro x y hxy
      obtain ⟨j, rfl⟩ := hpow x
      obtain ⟨k, rfl⟩ := hpow y
      rw [map_pow, map_pow, hlen] at hxy
      have hjk : j = k := by
        have := congrArg Multiplicative.toAdd hxy
        simpa using this
      rw [hjk]
    · intro m
      refine ⟨BandMonoid.a (1 : Fin 2) 0 ^ Multiplicative.toAdd m, ?_⟩
      rw [map_pow, hlen]
      apply Multiplicative.toAdd.injective
      simp
  exact ⟨MulEquiv.ofBijective (BandMonoid.length 2) hbij, hlen⟩

/-- Value. In the monoid on two strands the generator `a 1 0`, which the comparison with the
braid group sends to `δ`, has two left divisors, the identity and itself: the second Catalan
number. -/
theorem ncard_left_divisors_a_two :
    {x : BandMonoid 2 | ∃ y, x * y = BandMonoid.a 1 0}.ncard = 2 := by
  obtain ⟨e, he⟩ := two_equiv_nat
  have hset : {x : BandMonoid 2 | ∃ y, x * y = BandMonoid.a 1 0} = {1, BandMonoid.a 1 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hxy⟩
      have h1 := congrArg (fun z => Multiplicative.toAdd (e z)) hxy
      simp only [map_mul, toAdd_mul, he, toAdd_ofAdd] at h1
      rcases Nat.eq_zero_or_pos (Multiplicative.toAdd (e x)) with h0 | h0
      · left
        apply e.injective
        rw [map_one]
        exact Multiplicative.toAdd.injective h0
      · right
        apply e.injective
        rw [he]
        exact Multiplicative.toAdd.injective (show Multiplicative.toAdd (e x) = 1 by omega)
    · rintro (rfl | rfl)
      · exact ⟨BandMonoid.a 1 0, one_mul _⟩
      · exact ⟨1, mul_one _⟩
  rw [hset]
  exact Set.ncard_pair (a_ne_one (by decide)).symm

end BandMonoid

end BandSanity

end Braid

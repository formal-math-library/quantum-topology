import Canon.Braid.Band
import Canon.Lemmas.Braid.NatFamily
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Band generators: relations and the comparison with positive band words

This file connects the band generators `Braid.band`, the element `Braid.dualGarside` and the
monoid `Braid.BandMonoid` with the general results on families satisfying the braid relations
(`Canon.Lemmas.Braid.ArtinFamily`), applied to the family `Braid.BraidGroup.σNat`.

## Main results

* `Braid.band_eq_artinBand`, `Braid.dualGarside_eq_descProd`, `Braid.bandGenerators_eq_bands`:
  the bridge to families indexed by natural numbers.
* `Braid.band_succ`: the band generator of two neighbouring strands is an Artin generator.
* `Braid.band_commute`, `Braid.band_mul_band`, `Braid.band_mul_band'`: the band generators
  satisfy relations (7) and (8) of Birman, Ko and Lee in the braid group.
* `Braid.BandMonoid.lift`: the universal property of the monoid of positive band words.
* `Braid.BandMonoid.toBraidGroup`: the comparison homomorphism to the braid group, whose image
  is `Braid.bandSubmonoid n`.
* `Braid.exists_zpow_mul_mem_bandSubmonoid`: every braid is a power of `δ` times a product of
  band generators.
* `Braid.bandLift`, `Braid.bandLift_band`, `Braid.existsUnique_hom_band`: the band generators
  and their relations present the braid group.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-! ### Descending segments -/

/-- The indices of the generators in a descending segment, as natural numbers, are the numbers
from `a` to `b - 1`. -/
theorem map_val_filter_finRange (m a b : ℕ) (hb : b ≤ m) :
    ((List.finRange m).filter fun k => a ≤ k.val ∧ k.val < b).map Fin.val =
      List.range' a (b - a) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (((List.sortedLT_finRange m).pairwise).filter _).map Fin.val (fun _ _ h => h)
  · exact List.pairwise_lt_range'
  · intro x
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      List.mem_range'_1]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x, by omega⟩, ⟨h1, ?_⟩, rfl⟩
      show x < b
      omega

/-- A descending segment as a product over a range of natural numbers, in terms of the extended
family of generators. -/
theorem descendingSegment_eq_prod_range' {a b : ℕ} (hb : b ≤ n - 1) :
    descendingSegment n a b = ((List.range' a (b - a)).reverse.map (σNat n)).prod := by
  unfold descendingSegment
  rw [← map_val_filter_finRange (n - 1) a b hb, ← List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp

/-- A descending segment is a descending product of the shifted extended family. -/
theorem descendingSegment_eq_descProd {a b : ℕ} (hb : b ≤ n - 1) :
    descendingSegment n a b =
      ArtinFamily.descProd (ArtinFamily.shift a (σNat n)) (b - a) := by
  rw [descendingSegment_eq_prod_range' hb, ArtinFamily.descProd_shift_eq_prod]

/-- A descending segment over an empty range of indices is trivial. -/
theorem descendingSegment_of_le {a b : ℕ} (h : b ≤ a) : descendingSegment n a b = 1 := by
  unfold descendingSegment
  have : ((List.finRange (n - 1)).filter fun k => a ≤ k.val ∧ k.val < b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k _
    simp only [decide_eq_true_eq]
    omega
  rw [this]
  rfl

/-- A descending segment that starts at `0` and runs through all generators is the product of
all generators in decreasing order. -/
theorem descendingSegment_zero_eq_prod (n : ℕ) :
    descendingSegment n 0 (n - 1) = ((List.finRange (n - 1)).reverse.map σ).prod := by
  unfold descendingSegment
  rw [List.filter_eq_self.2]
  intro k _
  simp

/-! ### Band generators in the braid group -/

/-- The band generator does not depend on the order of the two strands. -/
theorem band_comm (t s : Fin n) : band t s = band s t := by
  unfold band
  rw [min_comm, max_comm]

/-- The band generator of a strand paired with itself is trivial. -/
@[simp]
theorem band_self (t : Fin n) : band t t = 1 := by
  unfold band
  rw [descendingSegment_of_le (by simp), descendingSegment_of_le (by simp)]
  simp

/-- The bridge to families indexed by natural numbers: for `s < t` the band generator is the
band of the extended family of generators that starts at `s` and has length `t - s`. -/
theorem band_eq_artinBand {t s : Fin n} (h : s < t) :
    band t s = ArtinFamily.band (σNat n) s.val (t.val - s.val) := by
  have hlt : s.val < t.val := h
  have hmin : min s.val t.val = s.val := min_eq_left hlt.le
  have hmax : max s.val t.val = t.val := max_eq_right hlt.le
  unfold band
  rw [hmin, hmax, descendingSegment_eq_descProd (by omega),
    descendingSegment_eq_descProd (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, t.val - s.val = k + 1 := ⟨t.val - s.val - 1, by omega⟩
  have hk' : t.val - (s.val + 1) = k := by omega
  rw [hk, hk', ArtinFamily.band_succ_eq, ArtinFamily.descProd_succ_eq, ArtinFamily.shift_shift]
  simp [mul_assoc]

/-- The band of the extended family of generators that starts at `r` and has length `k` is the
band generator of the strands `r + k` and `r`. -/
theorem artinBand_eq_band {r k : ℕ} (hk : 0 < k) (h : r + k ≤ n - 1) :
    ArtinFamily.band (σNat n) r k = band (⟨r + k, by omega⟩ : Fin n) ⟨r, by omega⟩ := by
  rw [band_eq_artinBand (Fin.mk_lt_mk.2 (by omega))]
  congr 1
  simp

/-- The band generator of two neighbouring strands is an Artin generator. -/
theorem band_succ (i : Fin (n - 1)) :
    band (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩ = σ i := by
  rw [band_eq_artinBand (Fin.mk_lt_mk.2 (by omega))]
  simp

/-- Raising the larger strand: `a_{t+1,s} = σ_t * a_{t,s} * σ_t⁻¹` for `s < t`. -/
theorem band_succ_left {t s : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    band (⟨t.val + 1, ht⟩ : Fin n) s = σ ⟨t.val, by omega⟩ * band t s * (σ ⟨t.val, by omega⟩)⁻¹ := by
  have hlt : s.val < t.val := h
  rw [band_eq_artinBand h, band_eq_artinBand (Fin.mk_lt_mk.2 (by omega))]
  have e : t.val + 1 - s.val = (t.val - s.val) + 1 := by omega
  have e' : s.val + (t.val - s.val) = t.val := by omega
  simp only [e, ArtinFamily.band_succ, e']
  rw [σNat_of_lt (by omega)]

/-- Relation (7) of Birman, Ko and Lee: the band generators of two pairs of strands commute
when `(t - r) * (t - q) * (s - r) * (s - q)` is positive, that is, when the pairs are disjoint
and do not interlace. -/
theorem band_commute {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    Commute (band t s) (band r q) := by
  have hst' : s.val < t.val := hst
  have hqr' : q.val < r.val := hqr
  have ht := t.isLt
  have hr := r.isLt
  have hR := σNat_rel n
  rw [band_eq_artinBand hst, band_eq_artinBand hqr]
  by_cases h1 : r.val < s.val
  · exact (hR.band_comm_of_lt (by omega) (by omega) (by omega) (by omega)).symm
  by_cases h2 : t.val < q.val
  · exact hR.band_comm_of_lt (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : s.val < q.val ∧ r.val < t.val
  · exact (hR.band_comm_nested (by omega) h3.1 (by omega) (by omega)).symm
  by_cases h4 : q.val < s.val ∧ t.val < r.val
  · exact hR.band_comm_nested (by omega) h4.1 (by omega) (by omega)
  exfalso
  rcases lt_trichotomy s.val q.val with h5 | h5 | h5
  · have e1 : ((t : ℤ) - r) * ((t : ℤ) - q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have e2 : 0 ≤ ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) :=
      mul_nonneg_of_nonpos_of_nonpos e1 (by omega)
    have e3 : ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos e2 (by omega)
    omega
  · have e : ((s : ℤ) - q) = 0 := by omega
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  · have e1 : 0 ≤ ((t : ℤ) - r) * ((t : ℤ) - q) := mul_nonneg (by omega) (by omega)
    have e2 : ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos e1 (by omega)
    have e3 : ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg e2 (by omega)
    omega

/-- Relation (8) of Birman, Ko and Lee, first half: `a_ts * a_sr = a_tr * a_ts` for
`r < s < t`. -/
theorem band_mul_band {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    band t s * band s r = band t r * band t s := by
  have hrs' : r.val < s.val := hrs
  have hst' : s.val < t.val := hst
  have ht := t.isLt
  have key := (σNat_rel n).band_add (r := r.val) (k := s.val - r.val) (l := t.val - s.val)
    (by omega) (by omega) (by omega)
  rw [band_eq_artinBand hst, band_eq_artinBand hrs, band_eq_artinBand (hrs.trans hst)]
  have e1 : s.val - r.val + (t.val - s.val) = t.val - r.val := by omega
  have e2 : r.val + (s.val - r.val) = s.val := by omega
  rw [e1, e2] at key
  rw [key]
  group

/-- Relation (8) of Birman, Ko and Lee, second half: `a_tr * a_ts = a_sr * a_tr` for
`r < s < t`. -/
theorem band_mul_band' {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    band t r * band t s = band s r * band t r := by
  have hrs' : r.val < s.val := hrs
  have hst' : s.val < t.val := hst
  have ht := t.isLt
  have key := (σNat_rel n).band_add' (r := r.val) (k := s.val - r.val) (l := t.val - s.val)
    (by omega) (by omega) (by omega)
  rw [← band_mul_band hrs hst]
  rw [band_eq_artinBand hst, band_eq_artinBand hrs, band_eq_artinBand (hrs.trans hst)]
  have e1 : s.val - r.val + (t.val - s.val) = t.val - r.val := by omega
  have e2 : r.val + (s.val - r.val) = s.val := by omega
  rw [e1, e2] at key
  rw [key]
  group

/-- The set of band generators is the set of bands of the extended family of generators. -/
theorem bandGenerators_eq_bands (n : ℕ) :
    bandGenerators n = ArtinFamily.bands (σNat n) (n - 1) := by
  ext x
  constructor
  · rintro ⟨t, s, hst, rfl⟩
    have hlt : s.val < t.val := hst
    have ht := t.isLt
    exact ⟨s.val, t.val - s.val, by omega, by omega, band_eq_artinBand hst⟩
  · rintro ⟨r, k, hk, hrk, rfl⟩
    exact ⟨⟨r + k, by omega⟩, ⟨r, by omega⟩, Fin.mk_lt_mk.2 (by omega), artinBand_eq_band hk hrk⟩

/-- Every band generator lies in the submonoid generated by the band generators. -/
theorem band_mem_bandSubmonoid (t s : Fin n) : band t s ∈ bandSubmonoid n := by
  rcases lt_trichotomy s t with h | h | h
  · exact Submonoid.subset_closure ⟨t, s, h, rfl⟩
  · subst h
    rw [band_self]
    exact Submonoid.one_mem _
  · rw [band_comm]
    exact Submonoid.subset_closure ⟨s, t, h, rfl⟩

/-- Every Artin generator is a band generator. -/
theorem σ_mem_bandGenerators (i : Fin (n - 1)) : σ i ∈ bandGenerators n :=
  ⟨⟨i.val + 1, by omega⟩, ⟨i.val, by omega⟩, Fin.mk_lt_mk.2 (by omega), (band_succ i).symm⟩

/-- Every Artin generator lies in the submonoid generated by the band generators. -/
theorem σ_mem_bandSubmonoid (i : Fin (n - 1)) : σ i ∈ bandSubmonoid n :=
  Submonoid.subset_closure (σ_mem_bandGenerators i)

/-! ### The element `δ` -/

/-- The element `δ_n` is the descending product of the first `n - 1` members of the extended
family of generators. -/
theorem dualGarside_eq_descProd (n : ℕ) :
    dualGarside n = ArtinFamily.descProd (σNat n) (n - 1) := by
  unfold dualGarside
  rw [descendingSegment_eq_descProd le_rfl]
  simp

/-- The element `δ_n` is the product of all Artin generators in decreasing order. -/
theorem dualGarside_eq_prod (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map σ).prod :=
  descendingSegment_zero_eq_prod n

/-- The element `δ_n` is the product of the band generators of neighbouring strands, in
decreasing order: `δ = a_{n-1,n-2} ⋯ a_{2,1} a_{1,0}`. -/
theorem dualGarside_eq_prod_band (n : ℕ) :
    dualGarside n = ((List.finRange (n - 1)).reverse.map fun i : Fin (n - 1) =>
      band (⟨i.val + 1, by omega⟩ : Fin n) ⟨i.val, by omega⟩).prod := by
  rw [dualGarside_eq_prod]
  congr 1
  apply List.map_congr_left
  intro i _
  exact (band_succ i).symm

/-- The element `δ_n` is a product of band generators. -/
theorem dualGarside_mem_bandSubmonoid (n : ℕ) : dualGarside n ∈ bandSubmonoid n := by
  rw [dualGarside_eq_prod]
  apply list_prod_mem
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact σ_mem_bandSubmonoid i

/-- Conjugation by `δ` lowers the index of an Artin generator: `δ * σ_{i+1} = σ_i * δ`. -/
theorem dualGarside_mul_σ {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    dualGarside n * σ j = σ i * dualGarside n := by
  have key := (σNat_rel n).descProd_mul_succ (k := n - 1) (i := i.val) (by omega) le_rfl
  rw [dualGarside_eq_descProd]
  rw [σNat_of_lt (by omega), σNat_of_lt i.isLt] at key
  convert key using 3
  exact Fin.ext h.symm

/-- Conjugation by `δ` lowers both strands of a band generator:
`δ * a_{t+1,s+1} * δ⁻¹ = a_{t,s}`. -/
theorem dualGarside_conj_band {t s : Fin n} (h : s < t) (ht : t.val + 1 < n) :
    dualGarside n * band (⟨t.val + 1, ht⟩ : Fin n) ⟨s.val + 1, by omega⟩ * (dualGarside n)⁻¹ =
      band t s := by
  have hlt : s.val < t.val := h
  rw [dualGarside_eq_descProd, band_eq_artinBand h,
    band_eq_artinBand (Fin.mk_lt_mk.2 (by omega))]
  have e : t.val + 1 - (s.val + 1) = t.val - s.val := by omega
  simp only [e]
  exact (σNat_rel n).conj_band_succ (by omega) (by omega)

/-- Every braid is a power of `δ`, possibly negative, times a product of band generators
(Lemma 3.1 of Birman, Ko and Lee). -/
theorem exists_zpow_mul_mem_bandSubmonoid (W : BraidGroup n) :
    ∃ p : ℤ, ∃ Q ∈ bandSubmonoid n, W = dualGarside n ^ p * Q := by
  have hW : W ∈ Subgroup.closure {x : BraidGroup n | ∃ i, i < n - 1 ∧ x = σNat n i} := by
    rw [closure_σNat]
    exact Subgroup.mem_top W
  obtain ⟨p, Q, hQ, rfl⟩ := (σNat_rel n).exists_zpow_mul_of_mem_closure hW
  refine ⟨p, Q, ?_, ?_⟩
  · unfold bandSubmonoid
    rwa [bandGenerators_eq_bands]
  · rw [dualGarside_eq_descProd]

/-! ### The monoid of positive band words -/

/-- The one-letter word of two strands `s < t` is the letter `(t, s)`. -/
theorem bandLetter_of_lt {t s : Fin n} (h : s < t) :
    bandLetter t s = FreeMonoid.of (⟨(t, s), h⟩ : BandIndex n) :=
  dif_pos h

/-- The one-letter word of a pair of strands does not depend on their order. -/
theorem bandLetter_comm (t s : Fin n) : bandLetter t s = bandLetter s t := by
  unfold bandLetter
  rcases lt_trichotomy s t with h | h | h
  · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h]
  · subst h; rfl
  · rw [dif_neg (lt_asymm h), dif_pos h, dif_pos h]

/-- The word of a strand paired with itself is empty. -/
@[simp]
theorem bandLetter_self (t : Fin n) : bandLetter t t = 1 := by
  unfold bandLetter
  rw [dif_neg (lt_irrefl t), dif_neg (lt_irrefl t)]

namespace BandMonoid

/-- The generator of two strands `s < t` is the class of the letter `(t, s)`. -/
theorem a_of_lt {t s : Fin n} (h : s < t) :
    a t s = PresentedMonoid.of (bandRel n) (⟨(t, s), h⟩ : BandIndex n) := by
  unfold a
  rw [bandLetter_of_lt h]
  rfl

/-- The generators are symmetric in the two strands. -/
theorem a_comm (t s : Fin n) : a t s = a s t := by
  unfold a
  rw [bandLetter_comm]

/-- The generator of a strand paired with itself is trivial. -/
@[simp]
theorem a_self (t : Fin n) : a t t = 1 := by
  unfold a
  rw [bandLetter_self]
  rfl

/-- Relation (7) in the monoid of positive band words. -/
theorem a_mul_a_comm {t s r q : Fin n} (hst : s < t) (hqr : q < r)
    (h : 0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q)) :
    a t s * a r q = a r q * a t s :=
  PresentedMonoid.mk_eq_mk_of_rel (rels := bandRel n)
    (Or.inl ⟨t, s, r, q, h, hst, hqr, rfl, rfl⟩)

/-- Relation (8), first half, in the monoid of positive band words. -/
theorem a_mul_a {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    a t s * a s r = a t r * a t s :=
  PresentedMonoid.mk_eq_mk_of_rel (rels := bandRel n)
    (Or.inr ⟨t, s, r, hrs, hst, Or.inl ⟨rfl, rfl⟩⟩)

/-- Relation (8), second half, in the monoid of positive band words. -/
theorem a_mul_a' {t s r : Fin n} (hrs : r < s) (hst : s < t) :
    a t r * a t s = a s r * a t r :=
  PresentedMonoid.mk_eq_mk_of_rel (rels := bandRel n)
    (Or.inr ⟨t, s, r, hrs, hst, Or.inr ⟨rfl, rfl⟩⟩)

/-- The universal property of the monoid of positive band words: a family of elements of a
monoid, indexed by pairs of strands, that satisfies relations (7) and (8) for `s < t` defines a
homomorphism. -/
def lift {M : Type*} [Monoid M] (f : Fin n → Fin n → M)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    BandMonoid n →* M :=
  PresentedMonoid.lift (fun p : BandIndex n => f p.1.1 p.1.2) (by
    rintro u v (⟨t, s, r, q, h, hst, hqr, rfl, rfl⟩ | ⟨t, s, r, hrs, hst, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · simp only [bandLetter_of_lt hst, bandLetter_of_lt hqr, map_mul, FreeMonoid.lift_eval_of]
      exact hcomm t s r q hst hqr h
    · simp only [bandLetter_of_lt hst, bandLetter_of_lt hrs, bandLetter_of_lt (hrs.trans hst),
        map_mul, FreeMonoid.lift_eval_of]
      exact h₁ t s r hrs hst
    · simp only [bandLetter_of_lt hst, bandLetter_of_lt hrs, bandLetter_of_lt (hrs.trans hst),
        map_mul, FreeMonoid.lift_eval_of]
      exact h₂ t s r hrs hst)

/-- The lift of a family sends the generator of two strands `s < t` to the member `f t s`. -/
theorem lift_a {M : Type*} [Monoid M] (f : Fin n → Fin n → M)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r)
    {t s : Fin n} (h : s < t) : lift f hcomm h₁ h₂ (a t s) = f t s := by
  rw [a_of_lt h]
  rfl

/-- Two homomorphisms from the monoid of positive band words that agree on the generators of
all pairs `s < t` are equal. -/
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : BandMonoid n →* M}
    (h : ∀ t s : Fin n, s < t → φ (a t s) = ψ (a t s)) : φ = ψ := by
  apply PresentedMonoid.ext (bandRel n)
  rintro ⟨⟨t, s⟩, hst⟩
  have := h t s hst
  rwa [a_of_lt hst] at this

/-- The generators of all pairs `s < t` generate the monoid of positive band words. -/
theorem closure_a (n : ℕ) :
    Submonoid.closure {x : BandMonoid n | ∃ t s : Fin n, s < t ∧ x = a t s} = ⊤ := by
  refine top_unique (le_trans (le_of_eq (PresentedMonoid.closure_range_of (bandRel n)).symm) ?_)
  apply Submonoid.closure_mono
  rintro _ ⟨⟨⟨t, s⟩, hst⟩, rfl⟩
  exact ⟨t, s, hst, (a_of_lt hst).symm⟩

/-- The comparison homomorphism from the monoid of positive band words to the braid group: it
sends each generator to the band generator of the same pair of strands. -/
def toBraidGroup (n : ℕ) : BandMonoid n →* BraidGroup n :=
  lift band (fun _ _ _ _ hst hqr h => (band_commute hst hqr h).eq)
    (fun _ _ _ hrs hst => band_mul_band hrs hst) (fun _ _ _ hrs hst => band_mul_band' hrs hst)

/-- The comparison homomorphism sends generators to band generators, for every pair of
strands. -/
@[simp]
theorem toBraidGroup_a (t s : Fin n) : toBraidGroup n (a t s) = band t s := by
  rcases lt_trichotomy s t with h | h | h
  · exact lift_a _ _ _ _ h
  · subst h; simp
  · rw [a_comm, band_comm]
    exact lift_a _ _ _ _ h

/-- The image of the comparison homomorphism is the submonoid generated by the band
generators. -/
theorem mrange_toBraidGroup (n : ℕ) :
    MonoidHom.mrange (toBraidGroup n) = bandSubmonoid n := by
  rw [MonoidHom.mrange_eq_map, ← closure_a n, MonoidHom.map_mclosure]
  unfold bandSubmonoid bandGenerators
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨t, s, hst, rfl⟩, rfl⟩
    exact ⟨t, s, hst, toBraidGroup_a t s⟩
  · rintro ⟨t, s, hst, rfl⟩
    exact ⟨a t s, ⟨t, s, hst, rfl⟩, toBraidGroup_a t s⟩

/-- The length of a positive band word: the homomorphism to the natural numbers that sends
every generator of a pair `s < t` to `1`. It is well defined because the relations equate words
of the same length. -/
def length (n : ℕ) : BandMonoid n →* Multiplicative ℕ :=
  lift (fun _ _ => Multiplicative.ofAdd 1) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)

/-- A generator of two distinct strands has length one. -/
theorem length_a {t s : Fin n} (h : t ≠ s) : length n (a t s) = Multiplicative.ofAdd 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [a_comm]; exact lift_a _ _ _ _ h
  · exact lift_a _ _ _ _ h

end BandMonoid

end Braid

/-! ### The band generators and their relations present the braid group

A family of elements of a group, indexed by the pairs of strands, that satisfies the two
families of relations of Birman, Ko and Lee is the image of the band generators under exactly
one homomorphism from the braid group. Hence the group presented by the band generators and
these relations is the braid group: the classical presentation and the presentation by band
generators define the same group. -/

namespace Braid

open BraidGroup

variable {n : ℕ} {G : Type*} [Group G]

/-- The homomorphism from the braid group defined by a family of elements of a group, indexed by
pairs of strands, that satisfies the two families of relations between band generators: the
generator `σ i` goes to the member of the strands `i` and `i + 1`. -/
def bandLift (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    BraidGroup n →* G :=
  lift (fun i : Fin (n - 1) => f ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
    (fun i j h => hcomm _ _ _ _ (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega)) (by
      have h1 : ((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) < 0 := by omega
      have h2 : ((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ) < 0 := by omega
      have h3 : (i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ) < 0 := by omega
      have h4 : (i.val : ℤ) - (j.val : ℤ) < 0 := by omega
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h1 h2) h3) h4))
    (fun i j h => by
      obtain ⟨j, hj⟩ := j
      simp only at h
      subst h
      have hi := i.isLt
      have e1 := h₁ ⟨i.val + 1 + 1, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
        (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
      have e2 := h₂ ⟨i.val + 1 + 1, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩
        (Fin.mk_lt_mk.2 (by omega)) (Fin.mk_lt_mk.2 (by omega))
      simp only
      rw [mul_assoc, e1, ← mul_assoc, ← e2])

/-- The homomorphism defined by a family satisfying the band relations sends the band generator
of two strands `s < t` to the member `f t s` of the family. -/
theorem bandLift_band (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r)
    {t s : Fin n} (h : s < t) : bandLift f hcomm h₁ h₂ (band t s) = f t s := by
  have key : ∀ (d : ℕ) (t s : Fin n), t.val = s.val + d + 1 →
      bandLift f hcomm h₁ h₂ (band t s) = f t s := by
    intro d
    induction d with
    | zero =>
      intro t s h
      have ht := t.isLt
      have e : band t s = σ ⟨s.val, by omega⟩ := by
        rw [← band_succ ⟨s.val, by omega⟩]
        congr 1
        exact Fin.ext (by simpa using h)
      rw [e, bandLift, lift_σ]
      congr 1
      exact Fin.ext (by simpa using h.symm)
    | succ d ih =>
      intro t s h
      have ht := t.isLt
      have ht' : t.val - 1 < n := by omega
      have hlt : s < (⟨t.val - 1, ht'⟩ : Fin n) := Fin.mk_lt_mk.2 (by omega)
      have e := band_succ_left (t := ⟨t.val - 1, ht'⟩) (s := s) hlt (by simp only; omega)
      have htt : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by simp only; omega)
      simp only [htt] at e
      have e1 := h₁ t ⟨t.val - 1, ht'⟩ s hlt (Fin.mk_lt_mk.2 (by omega))
      rw [e, map_mul, map_mul, map_inv, ih ⟨t.val - 1, ht'⟩ s (by simp only; omega)]
      have e2 : bandLift f hcomm h₁ h₂ (σ ⟨t.val - 1, by omega⟩) = f t ⟨t.val - 1, ht'⟩ := by
        rw [bandLift, lift_σ]
        congr 1
      rw [e2, e1, mul_inv_cancel_right]
  exact key (t.val - s.val - 1) t s (by have : s.val < t.val := h; omega)

/-- The universal property of the presentation of the braid group by band generators: a family
of elements of a group that satisfies the two families of relations between band generators is
the image of the band generators under exactly one homomorphism from the braid group. -/
theorem existsUnique_hom_band (f : Fin n → Fin n → G)
    (hcomm : ∀ t s r q : Fin n, s < t → q < r →
      0 < ((t : ℤ) - r) * ((t : ℤ) - q) * ((s : ℤ) - r) * ((s : ℤ) - q) →
      f t s * f r q = f r q * f t s)
    (h₁ : ∀ t s r : Fin n, r < s → s < t → f t s * f s r = f t r * f t s)
    (h₂ : ∀ t s r : Fin n, r < s → s < t → f t r * f t s = f s r * f t r) :
    ∃! φ : BraidGroup n →* G, ∀ t s : Fin n, s < t → φ (band t s) = f t s := by
  refine ⟨bandLift f hcomm h₁ h₂, fun t s h => bandLift_band f hcomm h₁ h₂ h, fun φ hφ => ?_⟩
  apply hom_ext
  intro i
  rw [← band_succ i, hφ _ _ (Fin.mk_lt_mk.2 (by omega)),
    bandLift_band f hcomm h₁ h₂ (Fin.mk_lt_mk.2 (by omega))]

end Braid

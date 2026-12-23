import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Positive
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

/-!
# Band generators: permutations, exponent sums and positive braids

The permutation of a band generator is the transposition of its two strands and its exponent sum
is one, so distinct pairs of strands have distinct band generators and no band generator is
trivial. The exponent sum is nonnegative on products of band generators, which therefore do not
exhaust the braid group; they include all positive braids.

## Main results

* `Braid.toPerm_band`, `Braid.exponentSum_band`, `Braid.isConj_σ_band`: invariants of the band
  generators.
* `Braid.band_eq_band_iff`: the band generators of two pairs of strands agree only if the pairs
  agree.
* `Braid.ncard_bandGenerators`: there are `n.choose 2` band generators on `n` strands.
* `Braid.toAdd_exponentSum_nonneg_of_mem_bandSubmonoid`: products of band generators have
  nonnegative exponent sum.
* `Braid.positiveSubmonoid_le_bandSubmonoid`: positive braids are products of band generators.
* `Braid.mem_bandGenerators_of_mem_bandSubmonoid`, `Braid.eq_one_of_inv_mem_bandSubmonoid`: the
  band generators are the products of band generators with exponent sum one, and no product of
  band generators other than the trivial braid has an inverse of the same kind.
* `Braid.toPerm_dualGarside_apply_zero`, `Braid.toPerm_dualGarside_apply_pos`: the permutation
  of `δ_n` is the cycle that sends `0` to the last point and lowers every other point by one.
* `Braid.exists_band_mul_eq_dualGarside`: every band generator is a left divisor of `δ_n` among
  the products of band generators.
-/

namespace Braid

open BraidGroup

variable {n : ℕ}

/-! ### Band generators -/

/-- A band generator of two distinct strands `s < t` is the conjugate of the Artin generator
`σ s` by the descending product `σ (t - 1) ⋯ σ (s + 1)`. -/
theorem band_eq_conj {t s : Fin n} (h : s < t) :
    band t s = descendingSegment n (s.val + 1) t.val * σ ⟨s.val, by omega⟩ *
      (descendingSegment n (s.val + 1) t.val)⁻¹ := by
  have hlt : s.val < t.val := h
  have ht := t.isLt
  obtain ⟨k, hk⟩ : ∃ k, t.val - s.val = k + 1 := ⟨t.val - s.val - 1, by omega⟩
  rw [band_eq_artinBand h, hk, ArtinFamily.band_succ_eq, σNat_of_lt (by omega),
    descendingSegment_eq_descProd (by omega)]
  have e : t.val - (s.val + 1) = k := by omega
  rw [e]

/-- The permutation of a band generator is the transposition of its two strands. -/
theorem toPerm_band (t s : Fin n) : toPerm n (band t s) = Equiv.swap t s := by
  have key : ∀ (d : ℕ) (t s : Fin n), t.val = s.val + d + 1 →
      toPerm n (band t s) = Equiv.swap t s := by
    intro d
    induction d with
    | zero =>
      intro t s h
      have ht := t.isLt
      have e : band t s = σ ⟨s.val, by omega⟩ := by
        rw [← band_succ ⟨s.val, by omega⟩]
        congr 1
        exact Fin.ext (by simpa using h)
      rw [e, toPerm_σ_eq_swap, Equiv.swap_comm]
      congr 1
      exact Fin.ext (by simpa using h.symm)
    | succ d ih =>
      intro t s h
      have ht := t.isLt
      have ht' : t.val - 1 < n := by omega
      have e := band_succ_left (t := ⟨t.val - 1, ht'⟩) (s := s) (Fin.mk_lt_mk.2 (by omega))
        (by simp only; omega)
      have htt : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by simp only; omega)
      simp only [htt] at e
      rw [e, map_mul, map_mul, map_inv, ih ⟨t.val - 1, ht'⟩ s (by simp only; omega),
        toPerm_σ_eq_swap, ← Equiv.swap_apply_apply]
      simp only [htt, Equiv.swap_apply_left]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · rw [Ne, Fin.ext_iff]; simp only; omega
      · rw [Ne, Fin.ext_iff]; omega
  rcases lt_trichotomy s t with h | h | h
  · exact key (t.val - s.val - 1) t s (by have : s.val < t.val := h; omega)
  · subst h
    rw [band_self, map_one, Equiv.swap_self]
    rfl
  · rw [band_comm, Equiv.swap_comm]
    exact key (s.val - t.val - 1) s t (by have : t.val < s.val := h; omega)

/-- A band generator of two distinct strands has exponent sum one. -/
theorem exponentSum_band {t s : Fin n} (h : t ≠ s) :
    exponentSum n (band t s) = Multiplicative.ofAdd 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [band_comm, band_eq_conj h, exponentSum_conj, exponentSum_σ]
  · rw [band_eq_conj h, exponentSum_conj, exponentSum_σ]

/-- Every Artin generator is conjugate to every band generator of two distinct strands. -/
theorem isConj_σ_band (i : Fin (n - 1)) {t s : Fin n} (h : t ≠ s) :
    IsConj (σ i) (band t s) := by
  have key : ∀ t s : Fin n, s < t → IsConj (σ i) (band t s) := by
    intro t s h
    have ht := t.isLt
    have hlt : s.val < t.val := h
    refine (isConj_σ i ⟨s.val, by omega⟩).trans ?_
    rw [isConj_iff]
    exact ⟨_, (band_eq_conj h).symm⟩
  rcases lt_or_gt_of_ne h with h | h
  · rw [band_comm]
    exact key s t h
  · exact key t s h

/-- A band generator of two distinct strands is not the trivial braid. -/
theorem band_ne_one {t s : Fin n} (h : t ≠ s) : band t s ≠ 1 := by
  intro h1
  have h2 := exponentSum_band h
  rw [h1, map_one] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- The band generators of two pairs of strands, each written with the larger strand first, are
equal only if the pairs are equal. -/
theorem band_eq_band_iff {t s r q : Fin n} (hst : s < t) (hqr : q < r) :
    band t s = band r q ↔ t = r ∧ s = q := by
  constructor
  · intro h
    have h1 := congrArg (toPerm n) h
    rw [toPerm_band, toPerm_band] at h1
    have h2 : Equiv.swap r q t = s := by rw [← h1, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_def] at h2
    split_ifs at h2 with htr htq
    · exact ⟨htr, h2.symm⟩
    · subst htq
      subst h2
      exact absurd hst (lt_asymm hqr)
    · exact absurd h2 hst.ne'
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The number of pairs of strands `s < t` among `n` strands is the binomial coefficient
`n.choose 2`. -/
theorem card_bandIndex (n : ℕ) : Fintype.card (BandIndex n) = n.choose 2 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (t s : Fin n) => s < t),
    Fintype.card_sigma]
  have h : ∀ t : Fin n, Fintype.card {s : Fin n // s < t} = t.val := fun t => by
    rw [Fintype.card_subtype, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

/-- The number of band generators of the braid group on `n` strands is the binomial coefficient
`n.choose 2`. -/
theorem ncard_bandGenerators (n : ℕ) : (bandGenerators n).ncard = n.choose 2 := by
  have h : bandGenerators n = Set.range fun p : BandIndex n => band p.1.1 p.1.2 := by
    ext x
    constructor
    · rintro ⟨t, s, hst, rfl⟩
      exact ⟨⟨(t, s), hst⟩, rfl⟩
    · rintro ⟨⟨⟨t, s⟩, hst⟩, rfl⟩
      exact ⟨t, s, hst, rfl⟩
  have hinj : Function.Injective fun p : BandIndex n => band p.1.1 p.1.2 := by
    rintro ⟨⟨t, s⟩, hst⟩ ⟨⟨r, q⟩, hqr⟩ h
    obtain ⟨rfl, rfl⟩ := (band_eq_band_iff hst hqr).1 h
    rfl
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_bandIndex]

/-! ### Products of band generators -/

/-- A product of band generators has nonnegative exponent sum. -/
theorem toAdd_exponentSum_nonneg_of_mem_bandSubmonoid {x : BraidGroup n}
    (hx : x ∈ bandSubmonoid n) : 0 ≤ Multiplicative.toAdd (exponentSum n x) := by
  unfold bandSubmonoid at hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨t, s, hst, rfl⟩ := hx
    rw [exponentSum_band hst.ne']
    decide
  | one => simp
  | mul x y _ _ hx hy =>
    rw [toAdd_exponentSum_mul]
    omega

/-- The inverse of an Artin generator is not a product of band generators. -/
theorem σ_inv_not_mem_bandSubmonoid (i : Fin (n - 1)) : (σ i)⁻¹ ∉ bandSubmonoid n := by
  intro h
  have h1 := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid h
  rw [toAdd_exponentSum_σ_inv] at h1
  omega

/-- Every positive braid is a product of band generators. -/
theorem positiveSubmonoid_le_bandSubmonoid (n : ℕ) : positiveSubmonoid n ≤ bandSubmonoid n := by
  unfold positiveSubmonoid
  rw [Submonoid.closure_le]
  rintro _ ⟨i, rfl⟩
  exact σ_mem_bandSubmonoid i

/-- A product of band generators with exponent sum zero is trivial, and one with exponent sum
one is a band generator. -/
theorem eq_one_and_mem_bandGenerators_of_mem_bandSubmonoid {x : BraidGroup n}
    (hx : x ∈ bandSubmonoid n) :
    (Multiplicative.toAdd (exponentSum n x) = 0 → x = 1) ∧
      (Multiplicative.toAdd (exponentSum n x) = 1 → x ∈ bandGenerators n) := by
  unfold bandSubmonoid at hx
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    refine ⟨fun h0 => ?_, fun _ => hy⟩
    obtain ⟨t, s, hst, rfl⟩ := hy
    rw [exponentSum_band hst.ne'] at h0
    exact absurd h0 (by decide)
  | one => exact ⟨fun _ => rfl, fun h1 => by simp at h1⟩
  | mul y z hy hz ihy ihz =>
    have hy0 := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hy
    have hz0 := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hz
    rw [toAdd_exponentSum_mul]
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rw [ihy.1 (by omega), ihz.1 (by omega), mul_one]
    · rcases (show Multiplicative.toAdd (exponentSum n y) = 0 ∨
          Multiplicative.toAdd (exponentSum n z) = 0 by omega) with h0 | h0
      · rw [ihy.1 h0, one_mul]
        exact ihz.2 (by omega)
      · rw [ihz.1 h0, mul_one]
        exact ihy.2 (by omega)

/-- A product of band generators with exponent sum zero is the trivial braid. -/
theorem eq_one_of_mem_bandSubmonoid {x : BraidGroup n} (hx : x ∈ bandSubmonoid n)
    (h : Multiplicative.toAdd (exponentSum n x) = 0) : x = 1 :=
  (eq_one_and_mem_bandGenerators_of_mem_bandSubmonoid hx).1 h

/-- A product of band generators with exponent sum one is a band generator. -/
theorem mem_bandGenerators_of_mem_bandSubmonoid {x : BraidGroup n} (hx : x ∈ bandSubmonoid n)
    (h : Multiplicative.toAdd (exponentSum n x) = 1) : x ∈ bandGenerators n :=
  (eq_one_and_mem_bandGenerators_of_mem_bandSubmonoid hx).2 h

/-- A product of band generators whose inverse is also a product of band generators is the
trivial braid. -/
theorem eq_one_of_inv_mem_bandSubmonoid {x : BraidGroup n} (hx : x ∈ bandSubmonoid n)
    (hx' : x⁻¹ ∈ bandSubmonoid n) : x = 1 := by
  have h1 := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hx
  have h2 := toAdd_exponentSum_nonneg_of_mem_bandSubmonoid hx'
  rw [toAdd_exponentSum_inv] at h2
  exact eq_one_of_mem_bandSubmonoid hx (by omega)

/-- A positive braid with exponent sum one is an Artin generator. -/
theorem mem_range_σ_of_mem_positiveSubmonoid {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n)
    (h : Multiplicative.toAdd (exponentSum n x) = 1) :
    x ∈ Set.range (σ : Fin (n - 1) → BraidGroup n) := by
  have key : 0 ≤ Multiplicative.toAdd (exponentSum n x) ∧
      (Multiplicative.toAdd (exponentSum n x) = 0 → x = 1) ∧
        (Multiplicative.toAdd (exponentSum n x) = 1 →
          x ∈ Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    clear h
    unfold positiveSubmonoid at hx
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [toAdd_exponentSum_σ]
      exact ⟨by decide, fun h0 => absurd h0 (by decide), fun _ => ⟨i, rfl⟩⟩
    | one => exact ⟨by simp, fun _ => rfl, fun h1 => by simp at h1⟩
    | mul y z _ _ ihy ihz =>
      rw [toAdd_exponentSum_mul]
      refine ⟨by omega, fun h0 => ?_, fun h1 => ?_⟩
      · rw [ihy.2.1 (by omega), ihz.2.1 (by omega), mul_one]
      · rcases (show Multiplicative.toAdd (exponentSum n y) = 0 ∨
            Multiplicative.toAdd (exponentSum n z) = 0 by omega) with h0 | h0
        · rw [ihy.2.1 h0, one_mul]
          exact ihz.2.2 (by omega)
        · rw [ihz.2.1 h0, mul_one]
          exact ihy.2.2 (by omega)
  exact key.2.2 h

/-! ### The element `δ` -/

/-- The exponent sum of `δ_n` is `n - 1`. -/
theorem toAdd_exponentSum_dualGarside (n : ℕ) :
    Multiplicative.toAdd (exponentSum n (dualGarside n)) = ((n - 1 : ℕ) : ℤ) := by
  rw [dualGarside_eq_prod, map_list_prod, List.map_map]
  have h : ∀ l : List (Fin (n - 1)),
      Multiplicative.toAdd ((l.map (exponentSum n ∘ σ)).prod) = (l.length : ℤ) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, toAdd_mul, ih, Function.comp_apply, exponentSum_σ]
      simp [add_comm]
  rw [h, List.length_reverse, List.length_finRange]

/-- Every band generator is a left divisor of `δ_n` among the products of band generators. -/
theorem exists_band_mul_eq_dualGarside {t s : Fin n} (h : t ≠ s) :
    ∃ Q ∈ bandSubmonoid n, band t s * Q = dualGarside n := by
  have hmem : band t s ∈ bandGenerators n := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨s, t, h, band_comm t s⟩
    · exact ⟨t, s, h, rfl⟩
  rw [bandGenerators_eq_bands] at hmem
  obtain ⟨R, hR, e⟩ := (σNat_rel n).exists_descProd_eq_band_mul hmem
  refine ⟨R, ?_, ?_⟩
  · unfold bandSubmonoid
    rwa [bandGenerators_eq_bands]
  · rw [dualGarside_eq_descProd, e]

/-- The permutation of the descending product `σ (k - 1) ⋯ σ 0` sends the point `0` to `k`,
lowers each of the points `1, …, k` by one and fixes the other points. -/
theorem toPerm_descProd_apply {k : ℕ} (hk : k ≤ n - 1) (x : Fin n) :
    (toPerm n (ArtinFamily.descProd (σNat n) k) x).val =
      if x.val = 0 then k else if x.val ≤ k then x.val - 1 else x.val := by
  induction k with
  | zero =>
    rw [ArtinFamily.descProd, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    have hval : ∀ y : Fin n, (Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ y).val =
        if y.val = k then k + 1 else if y.val = k + 1 then k else y.val := by
      intro y
      rw [Equiv.swap_apply_def]
      simp only [Fin.ext_iff]
      split_ifs <;> rfl
    rw [ArtinFamily.descProd_succ, map_mul, Equiv.Perm.mul_apply, σNat_of_lt (by omega),
      toPerm_σ_eq_swap, hval, ih (by omega)]
    split_ifs <;> omega

/-- The permutation of `δ_n` sends the point `0` to the last point. -/
theorem toPerm_dualGarside_apply_zero (hn : 0 < n) :
    toPerm n (dualGarside n) ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
  apply Fin.ext
  rw [dualGarside_eq_descProd, toPerm_descProd_apply le_rfl]
  simp

/-- The permutation of `δ_n` lowers every point other than `0` by one. -/
theorem toPerm_dualGarside_apply_pos (x : Fin n) (hx : 0 < x.val) :
    toPerm n (dualGarside n) x = ⟨x.val - 1, by omega⟩ := by
  apply Fin.ext
  rw [dualGarside_eq_descProd, toPerm_descProd_apply le_rfl]
  have := x.isLt
  simp only
  split_ifs <;> omega

end Braid

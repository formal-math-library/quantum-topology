/-
The generators of the bimodules of maxima and minima and the transfer of state weights.
-/
import Canon.BorderedKnot.Minimum
import Canon.Lemmas.BorderedKnot.StateSum.Pieces

/-!
# Extrema and the transfer

The local states of a maximum or minimum of a row diagram are the generators of its bimodule:
the allowed states below a maximum and the preferred states above a minimum.

## Main results

* `BorderedKnot.StateSum.maxStep_eq`: maxima.
* `BorderedKnot.StateSum.minStep_eq`: minima.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Forgetting a turn undoes making room for it. -/
theorem mergeInterval_skip (a : ℕ) : mergeInterval (p + 1) (skip p a) = a := by
  unfold mergeInterval skip
  split_ifs <;> omega

/-- Away from the three intervals of a turn, making room is the inverse of forgetting. -/
theorem skip_mergeInterval {t : ℕ} (h : t ≠ p ∧ t ≠ p + 1 ∧ t ≠ p + 2) :
    skip p (mergeInterval (p + 1) t) = t := by
  unfold mergeInterval skip
  split_ifs <;> omega

/-- **The local states of a maximum** are the allowed states below it. -/
theorem maxStep_eq {m : ℕ} (hp : p ≤ m) (y x : Finset ℕ) :
    maxStep (R := R) p y x =
      open Classical in
      if IsAllowedBelowMax m (p + 1) x ∧ (x.erase (p + 1)).image (mergeInterval (p + 1)) = y
        then 1 else 0 := by
  classical
  have him : (x.erase (p + 1)).image (drop p) = (x.erase (p + 1)).image (mergeInterval (p + 1)) :=
    image_congr fun t ht => by
      have := (mem_erase.1 (mem_coe.1 ht)).1
      unfold drop mergeInterval
      split_ifs <;> omega
  rw [maxStep, him]
  refine if_congr ?_ rfl rfl
  simp only [IsAllowedBelowMax, Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨⟨by omega, by omega⟩, h₁, h₂⟩, rfl⟩
  · rintro ⟨⟨-, h₁, h₂⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, rfl⟩

/-- **The local states of a minimum** are the preferred states above it. -/
theorem minStep_eq {m : ℕ} (hp : p + 2 ≤ m) (y x : Finset ℕ) :
    minStep (R := R) p y x =
      open Classical in
      if IsPreferred m (p + 1) y ∧
          (y.erase (if p + 1 + 1 ∈ y then p + 1 + 1 else p + 1 - 1)).image
            (mergeInterval (p + 1)) = x
        then 1 else 0 := by
  classical
  rw [minStep]
  refine if_congr ?_ rfl rfl
  simp only [IsPreferred, Nat.add_sub_cancel, show p + 1 + 1 = p + 2 from rfl]
  have hskip : ∀ (z : Finset ℕ) {t : ℕ}, p ≤ t → t ≤ p + 1 → t ∉ z.image (skip p) := by
    intro z t h₁ h₂ hm
    obtain ⟨i, -, hi⟩ := mem_image.1 hm
    unfold skip at hi
    split_ifs at hi <;> omega
  have hskip₂ : ∀ (z : Finset ℕ), p ∉ z → p + 2 ∉ z.image (skip p) := by
    intro z hz hm
    obtain ⟨i, hi, he⟩ := mem_image.1 hm
    unfold skip at he
    split_ifs at he
    · omega
    · exact hz (show i = p by omega ▸ hi)
  have hback : ∀ z : Finset ℕ, (z.image (skip p)).image (mergeInterval (p + 1)) = z := by
    intro z
    rw [image_image]
    exact (image_congr fun a _ => mergeInterval_skip a).trans image_id'
  have hmp : mergeInterval (p + 1) p = p := by unfold mergeInterval; split_ifs <;> omega
  have hm1 : p + 1 ≠ p ∧ p + 1 ≠ p + 2 := ⟨by omega, by omega⟩
  constructor
  · rintro (⟨hx, rfl⟩ | ⟨hx, rfl | rfl⟩)
    · refine ⟨⟨⟨by omega, by omega⟩, ?_, Or.inl (mem_insert_self _ _)⟩, ?_⟩
      · simp only [mem_insert, hm1.1, hm1.2, false_or]
        exact hskip _ (by omega) le_rfl
      · have h₂ : p + 2 ∉ (x.erase p).image (skip p) := hskip₂ _ (notMem_erase p x)
        rw [if_pos (by simp), erase_insert_of_ne (by omega), erase_insert h₂, image_insert,
          hback _, hmp, insert_erase hx]
    · refine ⟨⟨⟨by omega, by omega⟩, ?_, Or.inl (mem_insert_self _ _)⟩, ?_⟩
      · simp only [mem_insert, hm1.1, false_or]
        exact hskip _ (by omega) le_rfl
      · rw [if_neg (by simp only [mem_insert, not_or]; exact ⟨by omega, hskip₂ _ hx⟩),
          erase_insert (hskip _ le_rfl (by omega)), hback _]
    · refine ⟨⟨⟨by omega, by omega⟩, ?_, Or.inr (mem_insert_self _ _)⟩, ?_⟩
      · simp only [mem_insert, hm1.2, false_or]
        exact hskip _ (by omega) le_rfl
      · rw [if_pos (mem_insert_self _ _), erase_insert (hskip₂ _ hx), hback _]
  · rintro ⟨⟨-, h₁, h₂⟩, rfl⟩
    by_cases hr : p + 2 ∈ y
    · rw [if_pos hr]
      by_cases hl : p ∈ y
      · have hz : ((y.erase (p + 2)).erase p).image (mergeInterval (p + 1)) =
            ((y.erase (p + 2)).image (mergeInterval (p + 1))).erase p := by
          conv_rhs => rw [← insert_erase (show p ∈ y.erase (p + 2) by simp [hl]), image_insert,
            hmp]
          rw [erase_insert]
          intro hm
          obtain ⟨t, ht, he⟩ := mem_image.1 hm
          simp only [mem_erase] at ht
          have : t ≠ p + 1 := fun e => h₁ (e ▸ ht.2.2)
          unfold mergeInterval at he
          split_ifs at he <;> omega
        refine Or.inl ⟨mem_image.2 ⟨p, by simp [hl], hmp⟩, ?_⟩
        rw [← hz, image_image]
        have : ((y.erase (p + 2)).erase p).image (skip p ∘ mergeInterval (p + 1)) =
            (y.erase (p + 2)).erase p :=
          (image_congr fun t ht => skip_mergeInterval (by
            simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ht
            exact ⟨ht.2, fun e => h₁ (e ▸ ht.1.1), ht.1.2⟩)).trans image_id'
        rw [this, erase_right_comm, insert_erase (show p + 2 ∈ y.erase p by simp [hr]),
          insert_erase hl]
      · have hp' : p ∉ (y.erase (p + 2)).image (mergeInterval (p + 1)) := fun hm => by
          obtain ⟨t, ht, he⟩ := mem_image.1 hm
          simp only [mem_erase] at ht
          have : t ≠ p + 1 := fun e => h₁ (e ▸ ht.2)
          have : t ≠ p := fun e => hl (e ▸ ht.2)
          unfold mergeInterval at he
          split_ifs at he <;> omega
        refine Or.inr ⟨hp', Or.inr ?_⟩
        rw [image_image]
        have : (y.erase (p + 2)).image (skip p ∘ mergeInterval (p + 1)) = y.erase (p + 2) :=
          (image_congr fun t ht => skip_mergeInterval (by
            simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ht
            exact ⟨fun e => hl (e ▸ ht.1), fun e => h₁ (e ▸ ht.1), ht.2⟩)).trans image_id'
        rw [this, insert_erase hr]
    · rw [if_neg hr]
      have hl : p ∈ y := h₂.resolve_right hr
      have hp' : p ∉ (y.erase p).image (mergeInterval (p + 1)) := fun hm => by
        obtain ⟨t, ht, he⟩ := mem_image.1 hm
        simp only [mem_erase] at ht
        have : t ≠ p + 1 := fun e => h₁ (e ▸ ht.2)
        have : t ≠ p + 2 := fun e => hr (e ▸ ht.2)
        unfold mergeInterval at he
        split_ifs at he <;> omega
      refine Or.inr ⟨hp', Or.inl ?_⟩
      rw [image_image]
      have : (y.erase p).image (skip p ∘ mergeInterval (p + 1)) = y.erase p :=
        (image_congr fun t ht => skip_mergeInterval (by
          simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ht
          exact ⟨ht.2, fun e => h₁ (e ▸ ht.1), fun e => hr (e ▸ ht.1)⟩)).trans image_id'
      rw [this, insert_erase hl]

end BorderedKnot.StateSum

/-
The partial Kauffman states of extrema from the loads of their slab regions.
-/
import Canon.Lemmas.BorderedKnot.Regions.Pieces

/-!
# Extrema from loads

If every slab region at a maximum receives one, the state below it is allowed and the one above
is the one it determines; likewise at a minimum.

## Main results

* `BorderedKnot.Regions.maximum_of_load`, `BorderedKnot.Regions.minimum_of_load`.

This file contains auxiliary lemmas only.
-/

namespace BorderedKnot.Regions

open Finset

/-- **A maximum from its loads.** -/
theorem maximum_of_load {m p : ℕ} (hp : p ≤ m) {y x : Finset ℕ} (hy : y ⊆ range (m + 1))
    (hx : x ⊆ range (m + 2 + 1))
    (h : ∀ n ≤ m + 1, load Diagram.Elementary.max p m (m + 2) y x n = 1) :
    IsAllowedBelowMax m (p + 1) x ∧ (x.erase (p + 1)).image (mergeInterval (p + 1)) = y := by
  have hfib : ∀ a ≤ m, ∀ (z : Finset ℕ),
      load Diagram.Elementary.max p m (m + 2) z x (plainNode p a) =
        (if a ∉ z then 1 else 0) + ((range (m + 2 + 1)).filter fun b =>
          turnNode p b = plainNode p a ∧ b ∈ x).card := fun a ha z => by
    rw [load_eq (f := plainNode p) (g := turnNode p) (fun _ => rfl) (fun _ => rfl),
      card_filter_eq_one (k := a) ha fun b => ⟨fun e => by
        unfold plainNode at e; split_ifs at e <;> omega, fun e => e ▸ rfl⟩]
  have hlt : ∀ a ≤ m, plainNode p a ≤ m + 1 := fun a ha => by
    unfold plainNode; split_ifs <;> omega
  have hallow : IsAllowedBelowMax m (p + 1) x := by
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have h₁ := h (p + 1) (by omega)
      obtain ⟨f₁, f₂⟩ := (fibre_turn (p := p) (n := p + 1) (by omega)).1 rfl
      rw [load_eq (f := plainNode p) (g := turnNode p) (fun _ => rfl) (fun _ => rfl),
        card_filter_eq_zero f₁, card_filter_eq_one (k := p + 1) (by omega) f₂] at h₁
      by_contra hc
      simp [hc] at h₁
    · have h₁ := h (plainNode p p) (hlt p hp)
      rw [hfib p hp, plainNode_eq_self.2 rfl, card_filter_turn (by omega)] at h₁
      rintro ⟨h₂, h₃⟩
      rw [Nat.add_sub_cancel] at h₂
      simp [h₂, show p + 2 ∈ x from h₃] at h₁
  refine ⟨hallow, ext fun a => ?_⟩
  by_cases ha : a ≤ m
  · have h₁ := maximum_load hp hallow _ (hlt a ha)
    rw [hfib a ha] at h₁
    have h₂ := h _ (hlt a ha)
    rw [hfib a ha] at h₂
    by_cases h₃ : a ∈ (x.erase (p + 1)).image (mergeInterval (p + 1)) <;>
      by_cases h₄ : a ∈ y <;>
        simp only [h₃, h₄, not_true, not_false_iff, if_true, if_false] at h₁ h₂ ⊢ <;> omega
  · refine iff_of_false (fun hm => ?_) fun hm => ha (Nat.lt_succ_iff.1 (mem_range.1 (hy hm)))
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
    have := mem_range.1 (hx (mem_of_mem_erase ht))
    exact ha (mergeInterval_le (by omega) (by omega))

/-- **A minimum from its loads.** -/
theorem minimum_of_load {m p : ℕ} (hp : p + 2 ≤ m) {y x : Finset ℕ} (hy : y ⊆ range (m + 1))
    (hx : x ⊆ range (m - 2 + 1))
    (h : ∀ n, n + 1 ≤ m → load Diagram.Elementary.min p m (m - 2) y x n = 1) :
    IsPreferred m (p + 1) y ∧
      (y.erase (if p + 1 + 1 ∈ y then p + 1 + 1 else p + 1 - 1)).image
        (mergeInterval (p + 1)) = x := by
  have hfib : ∀ a ≤ m - 2, ∀ (z : Finset ℕ),
      load Diagram.Elementary.min p m (m - 2) y z (plainNode p a) =
        ((range (m + 1)).filter fun b => turnNode p b = plainNode p a ∧ b ∉ y).card +
          (if a ∈ z then 1 else 0) := fun a ha z => by
    rw [load_eq (f := turnNode p) (g := plainNode p) (fun _ => rfl) (fun _ => rfl),
      card_filter_eq_one (k := a) ha (fun b => ⟨fun e => by
        unfold plainNode at e; split_ifs at e <;> omega, fun e => e ▸ rfl⟩) (· ∈ z)]
  have hlt : ∀ a ≤ m - 2, plainNode p a + 1 ≤ m := fun a ha => by
    unfold plainNode; split_ifs <;> omega
  have hpref : IsPreferred m (p + 1) y := by
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · have h₁ := h (p + 1) (by omega)
      obtain ⟨f₁, f₂⟩ := (fibre_turn (p := p) (n := p + 1) (by omega)).1 rfl
      rw [load_eq (f := turnNode p) (g := plainNode p) (fun _ => rfl) (fun _ => rfl),
        card_filter_eq_one (k := p + 1) (by omega) f₂, card_filter_eq_zero f₁] at h₁
      intro hc
      simp [hc] at h₁
    · have h₁ := h _ (hlt p (by omega))
      rw [hfib p (by omega), plainNode_eq_self.2 rfl, card_filter_turn hp] at h₁
      rw [Nat.add_sub_cancel, show p + 1 + 1 = p + 2 from rfl]
      by_contra hc
      simp [not_or.1 hc] at h₁
      omega
  refine ⟨hpref, ext fun a => ?_⟩
  by_cases ha : a ≤ m - 2
  · have h₁ := minimum_load hp hpref _ (hlt a ha)
    rw [hfib a ha] at h₁
    have h₂ := h _ (hlt a ha)
    rw [hfib a ha] at h₂
    by_cases h₃ : a ∈ (y.erase (if p + 1 + 1 ∈ y then p + 1 + 1 else p + 1 - 1)).image
        (mergeInterval (p + 1)) <;>
      by_cases h₄ : a ∈ x <;> simp only [h₃, h₄, if_true, if_false] at h₁ h₂ ⊢ <;> omega
  · refine iff_of_false (fun hm => ?_) fun hm => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx hm)))
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hm
    have := mem_range.1 (hy (mem_of_mem_erase ht))
    exact ha (mergeInterval_le (by omega) (by omega))

end BorderedKnot.Regions

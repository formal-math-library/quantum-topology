import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Tie

/-!
# The constants of the tie

At an exponent with the thresholds some constants make every choice of large main weights, and of
ties within one of a large multiple of the values plus fixed negative offsets, tie data.

## Main results

* `exists_isTieData`: the constants.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The constants of the tie.** -/
theorem exists_isTieData {L : List (E × E)} {T : List (Tree E)} {m : E → ℤ}
    (hband : ∀ p ∈ L, 0 ≤ m p.1 + m p.2 ∧ m p.1 ≤ 0)
    (hval : ∀ q ∈ parts T, 0 ≤ value m q.2)
    (hnode : ∀ q ∈ parts T, ∀ p₁ p₂ t₁ t₂, q.2 = Branch.node p₁ p₂ t₁ t₂ →
      0 ≤ m p₁.1 ∧ m p₂.1 + value m t₂ ≤ 0)
    (η : (E → ℤ) → ℤ) (hη : ∀ x, η x ≤ -2) (K₀ : ℤ) :
    ∃ K R N B : ℤ, K₀ ≤ K ∧ ∃ M₁ : ℤ, ∀ M, M₁ ≤ M → ∀ κ s : (E → ℤ) → ℤ,
      (∀ x ∈ classes L T, M ≤ κ x + 1) →
      (∀ x ∈ classes L T, |s x - (K * pairing x m + η x)| ≤ 1) →
        IsTieData L T m κ s K R N B := by
  classical
  set C := (classes L T).toFinset
  set R : ℤ := 1 + ∑ x ∈ C, |η x| with hR
  set G : (E × Bool) × Branch E → ℤ := fun q => match q.2 with
    | .node p₁ p₂ t₁ t₂ => |value m t₁ + value m t₂ + m p₁.1 - m p₂.1|
    | _ => 0 with hG
  have hG0 : ∀ q, 0 ≤ G q := fun q => by
    obtain ⟨d, _ | _ | _⟩ := q <;> simp [hG]
  set N : ℤ := 2 + ∑ p ∈ L.toFinset, |m p.2| + ∑ q ∈ (parts T).toFinset.image G, q with hN
  have hN2 : 2 ≤ N := by
    have h1 : 0 ≤ ∑ p ∈ L.toFinset, |m p.2| := Finset.sum_nonneg fun p _ => abs_nonneg _
    have h2 : 0 ≤ ∑ q ∈ (parts T).toFinset.image G, q := Finset.sum_nonneg fun g hg => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
      exact hG0 q
    omega
  set K : ℤ := max K₀ (60 * R * N) with hK
  set B : ℤ := R + |K| * ∑ x ∈ C, |pairing x m| with hB
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => abs_nonneg _)
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K, R, N, B, le_max_left _ _, max (B * (5 * N + 2 * (parts T).length + 5))
    (max (100 * K * N + B) 0) + 1, fun M hM κ s hκ hs => ?_⟩
  have hM1 : B * (5 * N + 2 * (parts T).length + 5) + 1 ≤ M :=
    le_trans (by gcongr; exact le_max_left _ _) hM
  have hM2 : 100 * K * N + B + 1 ≤ M :=
    le_trans (by gcongr; exact le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM3 : 1 ≤ M :=
    le_trans (le_add_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have key : ∀ x ∈ classes L T, Tied K R (pairing x m) (s x) ∧ |s x| ≤ B := by
    intro x hx
    have h1 : |η x| ≤ ∑ x ∈ C, |η x| :=
      Finset.single_le_sum (f := fun x => |η x|) (fun _ _ => abs_nonneg _) (List.mem_toFinset.2 hx)
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (hs x hx)
    refine ⟨⟨by omega, by omega, fun h0 => ?_⟩, ?_⟩
    · have := hη x
      rw [h0, mul_zero] at h3
      omega
    · have h4 : |K * pairing x m| ≤ |K| * ∑ x ∈ C, |pairing x m| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun x => |pairing x m|)
          (fun _ _ => abs_nonneg _) (List.mem_toFinset.2 hx)) (abs_nonneg _)
      have h5 := abs_le.1 h4
      exact abs_le.2 ⟨by omega, by omega⟩
  have hvec : ∀ q ∈ parts T, q.2.vec ∈ classes L T := fun q hq =>
    List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  refine ⟨le_max_right _ _, hN2, fun p hp => ?_, fun q hq => ?_,
    fun q hq p₁ p₂ t₁ t₂ hqe => ?_, hB0⟩
  · obtain ⟨h0, h1⟩ := hband p hp
    have hc : bandClass p.1 p.2 ∈ classes L T :=
      List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    obtain ⟨hT, hsB⟩ := key _ hc
    rw [IsBand.pairing_bandClass] at hT
    have h2 : |m p.2| ≤ ∑ p ∈ L.toFinset, |m p.2| := Finset.single_le_sum
      (f := fun p : E × E => |m p.2|) (fun _ _ => abs_nonneg _) (List.mem_toFinset.2 hp)
    have h3 : 0 ≤ ∑ q ∈ (parts T).toFinset.image G, q := Finset.sum_nonneg fun g hg => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
      exact hG0 q
    have h4 := le_abs_self (m p.2)
    have h5 := hκ _ hc
    exact ⟨h0, h1, by omega, hT, hsB, by omega⟩
  · obtain ⟨hT, hsB⟩ := key _ (hvec q hq)
    exact ⟨Branch.pairing_vec q.2 m ▸ hT, hsB⟩
  · obtain ⟨h0, h1⟩ := hnode q hq p₁ p₂ t₁ t₂ hqe
    have h2 : G q ≤ ∑ g ∈ (parts T).toFinset.image G, g :=
      Finset.single_le_sum (f := fun g => g) (fun g hg => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hg
        exact hG0 q) (Finset.mem_image_of_mem G (List.mem_toFinset.2 hq))
    have h3 : G q = |value m t₁ + value m t₂ + m p₁.1 - m p₂.1| := by simp [hG, hqe]
    have h4 := le_abs_self (value m t₁ + value m t₂ + m p₁.1 - m p₂.1)
    have h5 : 0 ≤ ∑ p ∈ L.toFinset, |m p.2| := Finset.sum_nonneg fun p _ => abs_nonneg _
    have h6 := hκ _ (hvec q hq)
    exact ⟨h0, h1, hval q hq, by omega, by omega⟩

end ConjectureProofs.FGDuality.Cut

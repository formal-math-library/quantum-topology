/-
The multiplicities of holomorphic currents.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences

/-!
# Multiplicities of currents

The multiplicity of a current at a point is the sum over the components through it.

## Main results

* `EmbeddedContact.currentWeight_add`: the multiplicity of a sum.
* `EmbeddedContact.currentWeight_translate`: the multiplicity of a current that is moved.
-/

open Set

namespace EmbeddedContact

variable {M : Type*} {𝒞 𝒟 : Set (ℝ × M) →₀ ℕ} {p : ℝ × M}

open Classical in
theorem currentWeight_eq_sum : currentWeight 𝒞 p = 𝒞.sum fun S k => if p ∈ S then k else 0 :=
  Finset.sum_filter _ _

theorem currentWeight_ne_zero_iff : currentWeight 𝒞 p ≠ 0 ↔ ∃ S ∈ 𝒞.support, p ∈ S := by
  simp only [currentWeight, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_filter,
    Finsupp.mem_support_iff]
  grind

/-- **The multiplicity** of a sum of currents. -/
theorem currentWeight_add : currentWeight (𝒞 + 𝒟) p = currentWeight 𝒞 p + currentWeight 𝒟 p := by
  classical
  simp only [currentWeight_eq_sum]
  exact Finsupp.sum_add_index' (by simp) fun S k l => by split_ifs <;> rfl

/-- **The multiplicity** of a single component. -/
theorem currentWeight_single {S : Set (ℝ × M)} {k : ℕ} (h : p ∈ S) :
    currentWeight (.single S k) p = k := by
  classical
  rw [currentWeight_eq_sum, Finsupp.sum_single_index (by simp), if_pos h]

/-- The multiplicity of a current at a point on at most one component. -/
theorem currentWeight_eq_ite {S : Set (ℝ × M)} (h : ∀ S' ∈ 𝒞.support, p ∈ S' → S' = S)
    [Decidable (p ∈ S)] : currentWeight 𝒞 p = if p ∈ S then 𝒞 S else 0 := by
  classical
  split_ifs with hp
  · refine Finset.sum_eq_single S (fun S' hS' hne => absurd (h S' (Finset.mem_filter.1 hS').1
      (Finset.mem_filter.1 hS').2) hne) fun hS => ?_
    by_contra h0
    exact hS (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, hp⟩)
  · exact Finset.sum_eq_zero fun S' hS' => absurd (h S' (Finset.mem_filter.1 hS').1
      (Finset.mem_filter.1 hS').2 ▸ (Finset.mem_filter.1 hS').2) hp

theorem mem_image_raise_iff {s : ℝ} {S : Set (ℝ × M)} : p ∈ raise s '' S ↔ raise (-s) p ∈ S := by
  have h₁ : raise s (raise (-s) p) = p := by
    obtain ⟨a, x⟩ := p
    simp [raise]
  refine ⟨?_, fun h => ⟨_, h, h₁⟩⟩
  rintro ⟨q, hq, rfl⟩
  have h₂ : raise (-s) (raise s q) = q := by
    obtain ⟨a, x⟩ := q
    simp [raise]
  rwa [h₂]

/-- **The multiplicity** of a current that is moved. -/
theorem currentWeight_translate (s : ℝ) :
    currentWeight (translate s 𝒞) p = currentWeight 𝒞 (raise (-s) p) := by
  classical
  rw [currentWeight_eq_sum, translate, Finsupp.sum_mapDomain_index (by simp)
    fun S k l => by split_ifs <;> rfl, currentWeight_eq_sum]
  exact Finset.sum_congr rfl fun S _ => if_congr mem_image_raise_iff rfl rfl

end EmbeddedContact

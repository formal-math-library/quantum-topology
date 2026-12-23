/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Stellar

/-!
# Barycentric coordinates after a starring

* `DefectTQFT.Linear.eq_of_mem_weights_starAt`: the weights of a point in a starred complex.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : Chain E} {x : E}
  {a y y' : E →₀ ℝ}

omit [AddCommGroup E] [Module ℝ E] in
/-- The weight of the new vertex is spread over the starred simplex. -/
theorem add_smul_mem_weights (hx : ∀ F ∈ T.support, x ∉ F) (ha₀ : ∀ v, 0 ≤ a v) (ha₁ : mass a = 1)
    (hy : y ∈ weights (starAt a.support x T)) :
    y + y x • (a - Finsupp.single x 1) ∈ weights T := by
  obtain ⟨h₀, h₁, F', hF', hyF⟩ := hy
  rcases mem_support_starAt hx hF' with ⟨hF'T, -⟩ | ⟨F, hFT, hAF, v, hv, rfl⟩
  · rw [Finsupp.notMem_support_iff.1 fun h => hx F' hF'T (hyF h), zero_smul, add_zero]
    exact ⟨h₀, h₁, F', hF'T, hyF⟩
  · have hax : a x = 0 := Finsupp.notMem_support_iff.1 fun h => hx F hFT (hAF h)
    have key : ∀ w, w ≠ x → (y + y x • (a - Finsupp.single x 1) : E →₀ ℝ) w = y w + y x * a w :=
      fun w hw => by simp [Finsupp.single_eq_of_ne hw]
    have key' : (y + y x • (a - Finsupp.single x 1) : E →₀ ℝ) x = 0 := by simp [hax]
    refine ⟨fun w => ?_, ?_, F, hFT, fun w hw => ?_⟩
    · by_cases hw : w = x
      · rw [hw, key']
      · rw [key w hw]
        exact add_nonneg (h₀ w) (mul_nonneg (h₀ x) (ha₀ w))
    · rw [map_add, map_smul, map_sub, h₁, ha₁, mass, Finsupp.linearCombination_single, one_smul,
        sub_self, smul_zero, add_zero]
    · have hwx : w ≠ x := fun h => Finsupp.mem_support_iff.1 hw (h ▸ key')
      by_cases hwA : w ∈ a.support
      · exact hAF hwA
      · rw [Finsupp.mem_support_iff, key w hwx, Finsupp.notMem_support_iff.1 hwA, mul_zero,
          add_zero, ← Finsupp.mem_support_iff] at hw
        exact mem_of_mem_erase ((mem_insert.1 (hyF hw)).resolve_left hwx)

/-- **The weights of a point in a starred complex.**  The weight of the new vertex is the largest
multiple of its own weights `a` below the weights `y` in the complex. -/
theorem eq_of_mem_weights_starAt (hT : Set.InjOn point (weights T)) (hx : ∀ F ∈ T.support, x ∉ F)
    (ha : a ∈ weights T) (hax : point a = x) (hy : y ∈ weights T)
    (hy' : y' ∈ weights (starAt a.support x T)) (h : point y' = point y) :
    IsGreatest {t | ∀ v, t * a v ≤ y v} (y' x) ∧ y' = y - y' x • a + Finsupp.single x (y' x) := by
  obtain ⟨ha₀, ha₁, F₀, hF₀, haF⟩ := ha
  have hxa : a x = 0 := Finsupp.notMem_support_iff.1 fun h => hx F₀ hF₀ (haF h)
  have hy₁ : y' + y' x • (a - Finsupp.single x 1) = y := by
    refine hT (add_smul_mem_weights hx ha₀ ha₁ hy') hy ?_
    rw [map_add, map_smul, map_sub, hax, point, Finsupp.linearCombination_single, one_smul, id_eq,
      sub_self, smul_zero, add_zero]
    exact h
  have key : ∀ w, w ≠ x → y w = y' w + y' x * a w := fun w hw => by
    rw [← hy₁]
    simp [Finsupp.single_eq_of_ne hw]
  refine ⟨⟨fun v => ?_, fun t ht => ?_⟩, ?_⟩
  · by_cases hv : v = x
    · rw [hv, hxa, mul_zero]
      exact hy.1 x
    · rw [key v hv]
      exact le_add_of_nonneg_left (hy'.1 v)
  · obtain ⟨-, -, F', hF', hyF⟩ := hy'
    obtain ⟨v, hv, hvy⟩ : ∃ v ∈ a.support, y' v = 0 := by
      by_contra! hne
      have hAF' : a.support ⊆ F' := fun v hv => hyF (Finsupp.mem_support_iff.2 (hne v hv))
      rcases mem_support_starAt hx hF' with ⟨-, h⟩ | ⟨F, hFT, hAF, v, hv, rfl⟩
      · exact h hAF'
      · exact notMem_erase v F ((mem_insert.1 (hAF' hv)).resolve_left
          (ne_of_mem_of_not_mem (hAF hv) (hx F hFT)))
    have hvx : v ≠ x := fun h => Finsupp.mem_support_iff.1 hv (h ▸ hxa)
    have hav : 0 < a v := (ha₀ v).lt_of_ne' (Finsupp.mem_support_iff.1 hv)
    have := ht v
    rw [key v hvx, hvy, zero_add] at this
    exact le_of_mul_le_mul_right this hav
  · rw [← hy₁, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    abel

end

end DefectTQFT.Linear

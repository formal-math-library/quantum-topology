/-
Cycles of length four with an even number of odd steps.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Cycles of length four

Every step between two points is even or odd, and may have another parity than the step back.  Then
a positive share of all cycles of length four has an even number of odd steps.

## Main results

* `ComparisonTheorems.RandomBond.exists_even_cycle`: among five points there is such a cycle.
* `ComparisonTheorems.RandomBond.card_pow_four_le`: their number.
-/

open Finset

namespace ComparisonTheorems.RandomBond

/-- **Five points.** Among five points there is a cycle of length four with an even number of odd
steps. -/
theorem exists_even_cycle (s : Fin 5 → Fin 5 → ZMod 2) :
    ∃ g : Fin 4 ↪ Fin 5, s (g 0) (g 1) + s (g 1) (g 2) + s (g 2) (g 3) + s (g 3) (g 0) = 0 := by
  by_contra! h
  have h₁ : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have key : ∀ i j k l : Fin 5, Function.Injective ![i, j, k, l] →
      s i j + s j k + s k l + s l i = 1 := fun i j k l hg => h₁ _ (h ⟨![i, j, k, l], hg⟩)
  have h₂ : (2 : ZMod 2) = 0 := by decide
  -- seven cycles pass through every step an even number of times
  have h₃ : (1 : ZMod 2) = 0 := by
    linear_combination key 0 3 2 1 (by decide) + key 0 3 4 1 (by decide) +
      key 1 3 2 4 (by decide) + key 0 1 2 3 (by decide) + key 0 1 2 4 (by decide) +
      key 0 2 1 3 (by decide) + key 0 2 3 4 (by decide) + (4 - (s 0 1 + s 0 2 + s 0 3 + s 1 0 +
        s 1 2 + s 1 3 + s 2 1 + s 2 3 + s 2 4 + s 3 0 + s 3 2 + s 3 4 + s 4 0 + s 4 1)) * h₂
  exact absurd h₃ (by decide)

/-- **Many cycles** of length four have an even number of odd steps. -/
theorem card_pow_four_le {X : Type*} [Fintype X] [Nonempty X] (s : X → X → ZMod 2) :
    Fintype.card X ^ 4 ≤ 120 *
      #{z : Fin 4 → X | s (z 0) (z 1) + s (z 1) (z 2) + s (z 2) (z 3) + s (z 3) (z 0) = 0} := by
  classical
  set G : Finset (Fin 4 → X) :=
    {z | s (z 0) (z 1) + s (z 1) (z 2) + s (z 2) (z 3) + s (z 3) (z 0) = 0} with hG
  -- five points, with the choice of a cycle among them
  have h₁ : ∀ g : Fin 4 ↪ Fin 5,
      #{f : Fin 5 → X | f ∘ g ∈ G} ≤ G.card * Fintype.card X := fun g => by
    obtain ⟨k, hk⟩ : ∃ k, ∀ j, j ∉ Set.range g → j = k := by
      have h₂ : #(univ.map g)ᶜ = 1 := by rw [card_compl, card_map, card_univ]; rfl
      obtain ⟨k, hk⟩ := card_eq_one.1 h₂
      refine ⟨k, fun j hj => mem_singleton.1 (hk ▸ mem_compl.2 fun h => hj ?_)⟩
      simpa using h
    rw [← card_univ, ← card_product]
    refine card_le_card_of_injOn (fun f => (f ∘ g, f k)) (fun f hf => ?_) fun f _ f' _ h => ?_
    · simpa using hf
    · rw [Prod.mk.injEq] at h
      ext j
      by_cases hj : j ∈ Set.range g
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun h.1 i
      · rw [hk j hj, h.2]
  have h₂ : Fintype.card (Fin 5 → X) ≤ ∑ g : Fin 4 ↪ Fin 5, #{f : Fin 5 → X | f ∘ g ∈ G} := by
    rw [← card_univ]
    refine (card_le_card fun f _ => ?_).trans card_biUnion_le
    obtain ⟨g, hg⟩ := exists_even_cycle fun i j => s (f i) (f j)
    exact mem_biUnion.2 ⟨g, mem_univ g, by simpa [hG] using hg⟩
  have h₃ := h₂.trans (sum_le_sum fun g _ => h₁ g)
  rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, pow_succ, ← mul_assoc] at h₃
  exact Nat.le_of_mul_le_mul_right h₃ Fintype.card_pos

end ComparisonTheorems.RandomBond

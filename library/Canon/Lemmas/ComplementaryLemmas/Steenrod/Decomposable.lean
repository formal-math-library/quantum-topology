/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Steenrod.CobarRelation

/-!
# Decomposable elements of the Steenrod algebra

Up to products of elements of the augmentation ideal, the Steenrod algebra at the prime two is
spanned by the squares in each degree, and `ξ₁ ^ 2 ^ j` vanishes on such products.

## Main results

* `ComplementaryLemmas.Steenrod.exists_sub_smul_power_mem`: the squares span the indecomposables.
* `ComplementaryLemmas.Steenrod.pairing_xi_one_eq_zero`: values on decomposable elements.
-/

open SteenrodAlgebra

noncomputable section

namespace ComplementaryLemmas.Steenrod

/-- The augmentation ideal. -/
abbrev augmentationIdeal : Submodule (ZMod 2) (SteenrodAlgebra 2) :=
  LinearMap.ker (augmentation 2).toLinearMap

theorem mem_augmentationIdeal {a : SteenrodAlgebra 2} :
    a ∈ augmentationIdeal ↔ augmentation 2 a = 0 := Iff.rfl

theorem augmentation_power (n : ℕ) : augmentation 2 (power 2 n) = if n = 0 then 1 else 0 := by
  simp [augmentation, power]

theorem mul_mem_mul_augmentationIdeal (a : SteenrodAlgebra 2) {b : SteenrodAlgebra 2}
    (hb : b ∈ augmentationIdeal * augmentationIdeal) :
    a * b ∈ augmentationIdeal * augmentationIdeal := by
  refine Submodule.mul_induction_on hb (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [← mul_assoc]
    refine Submodule.mul_mem_mul ?_ hy
    rw [mem_augmentationIdeal] at hx ⊢
    rw [map_mul, hx, mul_zero]
  · rw [mul_add]
    exact add_mem hx hy

/-- **The squares span the indecomposables.** -/
theorem exists_sub_smul_power_mem {n : ℕ} {a : SteenrodAlgebra 2} (ha : a ∈ homogeneous 2 n) :
    ∃ r : ZMod 2, a - r • power 2 n ∈ augmentationIdeal * augmentationIdeal := by
  have key (l : List Generator) : RingQuot.mkAlgHom (ZMod 2) (AdemRel 2)
      (l.map (FreeAlgebra.ι (ZMod 2))).prod = power 2 (l.map (Generator.degree 2)).sum ∨
      RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (l.map (FreeAlgebra.ι (ZMod 2))).prod ∈
        augmentationIdeal * augmentationIdeal := by
    have h₀ : power 2 0 = 1 := by
      rw [power, RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one]
    induction l with
    | nil => simp [h₀]
    | cons g l ih =>
      have hg : RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (FreeAlgebra.ι (ZMod 2) g) =
          power 2 (g.degree 2) := by
        cases g with
        | bockstein => exact RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)
        | power i => simp [power, Generator.degree]
      rw [List.map_cons, List.prod_cons, map_mul, hg, List.map_cons, List.sum_cons]
      rcases ih with h | h
      · rw [h]
        by_cases h₁ : g.degree 2 = 0
        · left
          rw [h₁, h₀, one_mul, zero_add]
        by_cases h₂ : (l.map (Generator.degree 2)).sum = 0
        · left
          rw [h₂, h₀, mul_one, add_zero]
        · right
          refine Submodule.mul_mem_mul ?_ ?_ <;>
            simp [augmentation_power, h₁, h₂]
      · exact Or.inr (mul_mem_mul_augmentationIdeal _ h)
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ (fun x y _ _ ⟨r, hr⟩ ⟨s, hs⟩ => ⟨r + s, ?_⟩)
    (fun c x _ ⟨r, hr⟩ => ⟨c * r, ?_⟩) ha
  · rintro x ⟨l, rfl, rfl⟩
    rcases key l with h | h
    · exact ⟨1, by rw [h, one_smul, sub_self]; exact zero_mem _⟩
    · exact ⟨0, by rwa [zero_smul, sub_zero]⟩
  · rw [add_smul, add_sub_add_comm]
    exact add_mem hr hs
  · rw [mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hr

theorem pairing_xi_one_eq_zero (j : ℕ) {a : SteenrodAlgebra 2}
    (ha : a ∈ augmentationIdeal * augmentationIdeal) :
    pairing a (DualTwo.xi 1 ^ 2 ^ j) = 0 := by
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
  · rw [mem_augmentationIdeal] at hx hy
    rw [pairing_mul_xi_one, hx, hy, mul_zero, zero_mul, add_zero]
  · rw [map_add, LinearMap.add_apply, hx, hy, add_zero]

end ComplementaryLemmas.Steenrod

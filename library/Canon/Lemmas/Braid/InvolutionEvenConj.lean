/-
Braids acting on the even elements of a free product of groups of order two by a conjugation.
-/
import Canon.Lemmas.Braid.InvolutionFaithful
import Canon.Lemmas.Braid.InvolutionRuns

/-!
# Braids acting on the even elements by a conjugation

Only the identity of the free product is inverted by three generators: it commutes with two
products of two of them, whose centralisers meet trivially.  So a braid that acts by a
conjugation on the products of two generators does so on the generators, and is a power of the
full twist.

## Main results

* `InvolutionProduct.eq_one_of_commute_two_products`: the centralisers of `x_a x_b` and `x_b x_c`
  meet trivially.
* `Braid.BraidGroup.mem_zpowers_turn_of_conj_pairs`: a braid acting by a conjugation on the
  products of two generators is a power of the full twist.
-/

namespace InvolutionProduct

variable {α : Type*} [DecidableEq α]

/-- The words of the powers of a product of two generators. -/
theorem word_zpow_pair {a b : α} (hab : a ≠ b) {k : ℤ} (hk : k ≠ 0) (c : α) :
    c ∈ word ((gen a * gen b) ^ k) ↔ c = a ∨ c = b := by
  have hr : IsCyclicallyReduced [a, b] := by
    simp [IsCyclicallyReduced, hab, hab.symm]
  have hnat : ∀ m : ℕ, m ≠ 0 → (c ∈ word ((gen a * gen b) ^ m) ↔ c = a ∨ c = b) := fun m hm => by
    have := hr.word_pow m
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    simp [this, hm]
  rcases Int.natAbs_eq k with h | h
  · rw [h, zpow_natCast]
    exact hnat _ (by omega)
  · rw [h, zpow_neg, zpow_natCast, word_inv, List.mem_reverse]
    exact hnat _ (by omega)

/-- The centralisers of `x_a x_b` and of `x_b x_c` meet trivially. -/
theorem eq_one_of_commute_two_products {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {g : InvolutionProduct α} (h1 : Commute g (gen a * gen b))
    (h2 : Commute g (gen b * gen c)) : g = 1 := by
  have e1 : ([a, b].map gen).prod = gen a * gen b := by simp
  have e2 : ([b, c].map gen).prod = gen b * gen c := by simp
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute (P := [a, b])
    (by simp [hab]) le_rfl (e1.symm ▸ h1))
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute (P := [b, c])
    (by simp [hbc]) le_rfl (e2.symm ▸ h2))
  rw [e1] at hk
  rw [e2] at hl
  by_cases hk0 : k = 0
  · rw [← hk, hk0, zpow_zero]
  have ha := (word_zpow_pair hab hk0 a).2 (.inl rfl)
  rw [hk, ← hl] at ha
  by_cases hl0 : l = 0
  · simp [hl0] at ha
  · rcases (word_zpow_pair hbc hl0 a).1 ha with h | h
    exacts [absurd h hab, absurd h hac]

end InvolutionProduct

namespace Braid.BraidGroup

open InvolutionProduct

/-- **A braid that acts on the products of two generators by a conjugation** is a power of the
full twist. -/
theorem mem_zpowers_turn_of_conj_pairs {n : ℕ} (hn : 3 ≤ n) (β : BraidGroup n)
    (u : InvolutionProduct ℕ)
    (h : ∀ i < n, ∀ j < n, involutionAction n β (gen i * gen j) = u * (gen i * gen j) * u⁻¹) :
    β ∈ Subgroup.zpowers (((List.finRange (n - 1)).map σ).prod ^ n) := by
  refine (turn_spec (by omega)).2 β u fun j hj => ?_
  set y : ℕ → InvolutionProduct ℕ := fun i => u⁻¹ * involutionAction n β (gen i) * u
  have hsq : ∀ i, y i * y i = 1 := fun i => by
    calc y i * y i
        = u⁻¹ * (involutionAction n β (gen i) * involutionAction n β (gen i)) * u := by
          simp [y, mul_assoc]
      _ = 1 := by rw [← map_mul, gen_mul_gen, map_one]; simp
  have hpair : ∀ i < n, ∀ l < n, y i * y l = gen i * gen l := fun i hi l hl => by
    calc y i * y l = u⁻¹ * involutionAction n β (gen i * gen l) * u := by
          simp [y, mul_assoc]
      _ = gen i * gen l := by rw [h i hi l hl]; group
  set c := y 0 * gen 0 with hc
  have hy : ∀ i < n, y i = c * gen i := fun i hi => by
    calc y i = y 0 * (y 0 * y i) := by rw [← mul_assoc, hsq, one_mul]
      _ = c * gen i := by rw [hpair 0 (by omega) i hi, ← mul_assoc, hc]
  have hrev : ∀ i < n, gen i * c * gen i = c⁻¹ := fun i hi => by
    have := hsq i
    rw [hy i hi] at this
    refine eq_inv_of_mul_eq_one_right ?_
    simpa [mul_assoc] using this
  have hcomm : ∀ i < n, ∀ l < n, Commute c (gen i * gen l) := fun i hi l hl => by
    have h1 : gen i * (gen l * c * gen l)⁻¹ * gen i = (gen i * gen l) * c⁻¹ * (gen i * gen l)⁻¹ := by
      simp [mul_assoc]
    rw [hrev l hl, inv_inv, hrev i hi, eq_mul_inv_iff_mul_eq] at h1
    exact Commute.inv_left_iff.1 h1
  have h1 : c = 1 := eq_one_of_commute_two_products (a := 0) (b := 1) (c := 2) (by decide)
    (by decide) (by decide) (hcomm 0 (by omega) 1 (by omega)) (hcomm 1 (by omega) 2 (by omega))
  have := hy j hj
  rw [h1, one_mul] at this
  conv_rhs => rw [← this]
  simp [y, mul_assoc]

end Braid.BraidGroup

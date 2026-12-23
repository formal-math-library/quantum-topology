/-
The Weyl group of type `A` as permutations of the traceless diagonal entries.
-/
import Canon.Bridge.Proofs.WRT.PerturbativePSU.CartanPoint

/-!
# The Weyl group of type `A` on traceless vectors

An element of the Weyl group of type `A m` acts on a weight as a permutation of the entries of the
vector whose successive differences are the fundamental coordinates.

## Main results

* `Canon.CartanDatum.TypeA.exists_perm_of_mem_weylGroup`
* `Canon.CartanDatum.TypeA.exists_eq_of_weylGroup_fixed`
-/

noncomputable section

open Finset

namespace Canon.CartanDatum.TypeA

variable {m : ℕ}

/-- A simple reflection exchanges two neighbouring entries. -/
theorem sub_succ_swap_reflection (i : Fin m) (μ : Fin (m + 1) → ℂ) (z : Fin m → ℤ)
    (h : ∀ j : Fin m, μ j.castSucc - μ j.succ = z j) (j : Fin m) :
    μ (Equiv.swap i.castSucc i.succ j.castSucc) - μ (Equiv.swap i.castSucc i.succ j.succ) =
      (((typeA m).weightLattice.reflection i z) j : ℤ) := by
  have hz : (typeA m).weightLattice.reflection i z j = z j - z i * CartanMatrix.A m j i := rfl
  rw [hz]
  push_cast
  rw [← h j, ← h i]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [Equiv.swap_apply_of_ne_of_ne (x := j.succ)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    by_cases hadj : (i : ℕ) + 1 = j
    · rw [show j.castSucc = i.succ from Fin.ext (by simp; omega), Equiv.swap_apply_right]
      rw [show CartanMatrix.A m j i = -1 by
        simp [CartanMatrix.A, Fin.ext_iff]; omega]
      push_cast
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega), show CartanMatrix.A m j i = 0 by
          simp [CartanMatrix.A, Fin.ext_iff]; omega]
      simp
  · obtain rfl : i = j := Fin.ext hij
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, show CartanMatrix.A m i i = 2 by
      simp [CartanMatrix.A]]
    push_cast
    ring
  · rw [Equiv.swap_apply_of_ne_of_ne (x := j.castSucc)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    by_cases hadj : (j : ℕ) + 1 = i
    · rw [show j.succ = i.castSucc from Fin.ext (by simp; omega), Equiv.swap_apply_left,
        show CartanMatrix.A m j i = -1 by simp [CartanMatrix.A, Fin.ext_iff]; omega]
      push_cast
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega), show CartanMatrix.A m j i = 0 by
          simp [CartanMatrix.A, Fin.ext_iff]; omega]
      simp

/-- **An element of the Weyl group permutes the entries.** -/
theorem exists_perm_of_mem_weylGroup {w : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)}
    (hw : w ∈ (typeA m).weightLattice.weylGroup) :
    ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ (μ : Fin (m + 1) → ℂ) (z : Fin m → ℤ),
      (∀ j : Fin m, μ j.castSucc - μ j.succ = z j) →
        ∀ j : Fin m, μ (τ j.castSucc) - μ (τ j.succ) = ((w z) j : ℤ) := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ τ : Equiv.Perm (Fin (m + 1)),
    ∀ (μ : Fin (m + 1) → ℂ) (z : Fin m → ℤ), (∀ j : Fin m, μ j.castSucc - μ j.succ = z j) →
      ∀ j : Fin m, μ (τ j.castSucc) - μ (τ j.succ) = ((g z) j : ℤ)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, rfl⟩
    exact ⟨Equiv.swap i.castSucc i.succ, sub_succ_swap_reflection i⟩
  · exact ⟨1, fun μ z h => h⟩
  · rintro g g' - - ⟨τ, hτ⟩ ⟨τ', hτ'⟩
    exact ⟨τ' * τ, fun μ z h => hτ (μ ∘ τ') (g' z) (hτ' μ z h)⟩
  · rintro g - ⟨τ, hτ⟩
    refine ⟨τ⁻¹, fun μ z h j => ?_⟩
    set z' : Fin m → ℤ := g⁻¹ z with hz'
    obtain ⟨t, ht⟩ := MvPolynomial.exists_cartanCoordinates (K := ℂ) fun i : Fin m => (z' i : ℂ)
    set ν : Fin (m + 1) → ℂ := fun k => ∑ i : Fin m, t i * MvPolynomial.cartanVector ℂ k i
    have hgz : g z' = z := by
      rw [hz', ← LinearEquiv.mul_apply, mul_inv_cancel]
      rfl
    have hν := hτ ν z' ht
    rw [hgz] at hν
    have hνs : ∑ k, ν (τ k) = 0 :=
      (Equiv.sum_comp τ ν).trans (MvPolynomial.sum_cartanCombination t)
    set c : ℂ := (∑ k, μ k) / (m + 1 : ℕ) with hc
    have hμν : (fun k => μ k - c) = fun k => ν (τ k) := by
      refine MvPolynomial.eq_of_sum_eq_of_sub_succ_eq ?_ fun i => ?_
      · rw [hνs, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 m.succ_ne_zero), sub_self]
      · rw [sub_sub_sub_cancel_right, h, hν]
    have e : ∀ k, μ (τ⁻¹ k) = ν k + c := fun k => by
      have := congrFun hμν (τ⁻¹ k)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
      linear_combination this
    rw [e, e, add_sub_add_right_eq_sub]
    exact ht j

/-- **A weight fixed by an odd element has two equal entries.** -/
theorem exists_eq_of_weylGroup_fixed {w : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)}
    (hw : w ∈ (typeA m).weightLattice.weylGroup) (hdet : (LinearEquiv.det w : ℤ) = -1)
    {μ : Fin (m + 1) → ℂ} {z : Fin m → ℤ} (h : ∀ j : Fin m, μ j.castSucc - μ j.succ = z j)
    (hz : w z = z) : ∃ a b : Fin (m + 1), a ≠ b ∧ μ a = μ b := by
  obtain ⟨τ, hτ⟩ := exists_perm_of_mem_weylGroup hw
  have hμ : μ ∘ τ = μ := MvPolynomial.eq_of_sum_eq_of_sub_succ_eq (Equiv.sum_comp τ μ) fun j => by
    simp only [Function.comp_apply]
    rw [hτ μ z h, hz, h]
  by_cases h1 : τ = 1
  · refine absurd hdet ?_
    have hone : w = 1 := LinearEquiv.ext fun y => funext fun j => Int.cast_injective (α := ℂ) (by
      obtain ⟨t, ht⟩ := MvPolynomial.exists_cartanCoordinates (K := ℂ) fun i : Fin m => (y i : ℂ)
      have := hτ (fun k => ∑ i : Fin m, t i * MvPolynomial.cartanVector ℂ k i) y ht j
      rw [h1] at this
      exact this.symm.trans (ht j))
    rw [hone, map_one]
    simp
  · obtain ⟨a, ha⟩ := not_forall.1 fun hall => h1 (Equiv.ext hall)
    exact ⟨τ a, a, ha, congrFun hμ a⟩

end Canon.CartanDatum.TypeA

end

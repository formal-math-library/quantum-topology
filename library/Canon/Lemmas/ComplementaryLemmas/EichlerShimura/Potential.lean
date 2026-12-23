import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.ClosedSymbol
import Canon.Lemmas.ModularGroup.Presentation

/-!
# The potential of a closed symbol

A closed symbol `m` for a subgroup `H` of `SL(2, ℤ)` is the difference `p g - p (g S)` of a function
`p` with `p (g T) = p g`. Think of `m g` as an integral from the cusp `g 0` to the cusp `g ∞` and of
`p g` as the integral from a base point to `g ∞`. The function `p` is not invariant under `H`, but
`p (h g) - p g` does not depend on `g`.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_potential`
* `ComplementaryLemmas.EichlerShimura.potential_mul_left`
-/

open ModularGroup Matrix.SpecialLinearGroup
open ComplementaryLemmas.Haberland
open scoped MatrixGroups

namespace ComplementaryLemmas.EichlerShimura

variable {V : Type*} [AddCommGroup V] {H : Subgroup SL(2, ℤ)} {m p : SL(2, ℤ) → V}

/-- **A closed symbol has a potential.** -/
theorem exists_potential (hm : IsClosedSymbol H m) :
    ∃ p : SL(2, ℤ) → V, (∀ g, p (g * T) = p g) ∧ ∀ g, p (g * S) = p g - m g := by
  -- `SL(2, ℤ)` acts on the pairs of an element and a vector from the right
  let s : Equiv.Perm (SL(2, ℤ) × V) :=
    { toFun x := (x.1 * S, x.2 - m x.1)
      invFun x := (x.1 * S⁻¹, x.2 + m (x.1 * S⁻¹))
      left_inv x := by simp
      right_inv x := by simp }
  let t : Equiv.Perm (SL(2, ℤ) × V) := Equiv.prodCongr (Equiv.mulRight T) (Equiv.refl V)
  have hs (x) : s x = (x.1 * S, x.2 - m x.1) := rfl
  have ht (x) : t x = (x.1 * T, x.2) := rfl
  have hs2 (x) : s (s x) = (-x.1, x.2) := by
    rw [hs, hs, hm.mul_S, mul_assoc, S_mul_S, mul_neg, mul_one]
    simp
  have h1 : (t * s) ^ 3 = s ^ 2 := by
    ext1 x
    have h := hm.add_add x.1
    have h' : x.1 * (S * T) * (S * T) * (S * T) = -x.1 := by
      rw [mul_assoc, mul_assoc, ← sq, ← pow_succ', S_mul_T_pow_three, mul_neg, mul_one]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, hs2]
    simp only [hs, ht, mul_assoc x.1 S T, mul_assoc _ S T]
    rw [h', Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [sq, ← mul_assoc x.1 (S * T)] at h
    rw [sub_sub, sub_sub, ← add_assoc, h, sub_zero]
  have h2 : s ^ 4 = 1 := by
    ext1 x
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, hs2, neg_neg,
      Equiv.Perm.one_apply]
  let ρ : SL(2, ℤ) →* (Equiv.Perm (SL(2, ℤ) × V))ᵐᵒᵖ :=
    lift (MulOpposite.op s) (MulOpposite.op t)
      (by rw [← MulOpposite.op_mul, ← MulOpposite.op_pow, h1, MulOpposite.op_pow])
      (by rw [← MulOpposite.op_pow, h2, MulOpposite.op_one])
  have hρs (g x) : (ρ (g * S)).unop x = s ((ρ g).unop x) := by
    rw [map_mul, lift_S, MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply]
  have hρt (g x) : (ρ (g * T)).unop x = t ((ρ g).unop x) := by
    rw [map_mul, lift_T, MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply]
  have hρ (g : SL(2, ℤ)) : ((ρ g).unop (1, 0)).1 = g := by
    induction (show g ∈ Subgroup.closure {S, T} by simp [SpecialLinearGroup.SL2Z_generators])
      using Subgroup.closure_induction_right with
    | one => simp
    | mul_right x _ y hy ih =>
      obtain rfl | rfl := hy
      · rw [hρs, hs, ih]
      · rw [hρt, ht, ih]
    | mul_inv_cancel x _ y hy ih =>
      obtain rfl | rfl := hy
      · have h := hρs (x * S⁻¹) (1, 0)
        rw [inv_mul_cancel_right, hs] at h
        rw [h] at ih
        exact eq_mul_inv_of_mul_eq ih
      · have h := hρt (x * T⁻¹) (1, 0)
        rw [inv_mul_cancel_right, ht] at h
        rw [h] at ih
        exact eq_mul_inv_of_mul_eq ih
  exact ⟨fun g ↦ ((ρ g).unop (1, 0)).2, fun g ↦ (congrArg Prod.snd (hρt g _)).trans (by rw [ht]),
    fun g ↦ (congrArg Prod.snd (hρs g _)).trans (by rw [hs, hρ])⟩

/-- Two functions with the same differences, both invariant under `T`, differ by a constant. -/
theorem potential_mul_left (hm : IsClosedSymbol H m) (hT : ∀ g, p (g * T) = p g)
    (hS : ∀ g, p (g * S) = p g - m g) {h : SL(2, ℤ)} (hh : h ∈ H) (g : SL(2, ℤ)) :
    p (h * g) = p g + (p h - p 1) := by
  induction (show g ∈ Subgroup.closure {S, T} by simp [SpecialLinearGroup.SL2Z_generators])
    using Subgroup.closure_induction_right with
  | one => simp
  | mul_right x _ y hy ih =>
    obtain rfl | rfl := hy
    · rw [← mul_assoc, hS, hS, ih, hm.mul_left h hh]
      abel
    · rw [← mul_assoc, hT, hT, ih]
  | mul_inv_cancel x _ y hy ih =>
    obtain rfl | rfl := hy
    · have h1 := hS (h * (x * S⁻¹))
      have h2 := hS (x * S⁻¹)
      rw [mul_assoc, inv_mul_cancel_right] at h1
      rw [inv_mul_cancel_right] at h2
      rw [eq_sub_iff_add_eq] at h1 h2
      rw [← h1, ← h2, ih, hm.mul_left h hh]
      abel
    · have h1 := hT (h * (x * T⁻¹))
      have h2 := hT (x * T⁻¹)
      rw [mul_assoc, inv_mul_cancel_right] at h1
      rw [inv_mul_cancel_right] at h2
      rw [← h1, ← h2, ih]

end ComplementaryLemmas.EichlerShimura

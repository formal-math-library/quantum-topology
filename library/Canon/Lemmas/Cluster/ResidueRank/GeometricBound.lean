/-
The bound in the geometric weight of a residue.
-/
import Canon.Lemmas.Cluster.ResidueRank.Symmetrisation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The bound in the geometric weight

The geometric sum `∑ x ^ n y ^ (N - 1 - n)`, `n < N`, is `y ^ (N - d)` times the one for `d ≤ N`
up to a multiple of `x ^ d`. A residue whose exponent at `x` is at most `d` does not see that
multiple, and the power of `y` shifts its exponent at `y`.

## Main results

* `Cluster.ResidueRank.coeffResidue_monomial_mul`: shifting the exponents.
* `Cluster.ResidueRank.coeffResidue_geometricWeight_bound`: changing the bound.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable {K ι : Type*} [Field K] [Fintype ι] {β : ι → ℕ}

/-- A monomial in the weight shifts the exponents of the residue. -/
theorem coeffResidue_monomial_mul (γ : ι → ℤ) (s : ι → ℕ) (w : MvPolynomial (Var β) K) :
    coeffResidue (fun k => γ k + s k) β ((∏ v : Var β, X v ^ s v.1) * w) =
      coeffResidue γ β w := by
  classical
  refine LinearMap.ext fun P => ?_
  have hm : (∏ v : Var β, X v ^ s v.1 : MvPolynomial (Var β) K) =
      monomial (Finsupp.equivFunOnFinite.symm fun v : Var β => s v.1) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  unfold coeffResidue
  split_ifs with h1 h2 h2
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    rw [hm, mul_assoc, coeff_monomial_mul', if_pos, one_mul]
    · congr 1
      ext v
      have := h1 v
      have := h2 v
      simp only [Finsupp.tsub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    · intro v
      have := h2 v
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
  · obtain ⟨v, hv⟩ := not_forall.1 h2
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    rw [hm, mul_assoc, coeff_monomial_mul', if_neg, LinearMap.zero_apply]
    intro hle
    have h3 := hle v
    have h4 := h1 v
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3 h4
    omega
  · exact absurd (fun v : Var β =>
      lt_of_lt_of_le (h2 v) (le_add_of_nonneg_right (Int.natCast_nonneg (s v.1)))) h1
  · rfl

/-- The residue kills a power of a variable that reaches its exponent. -/
theorem coeffResidue_pow_mul (γ : ι → ℤ) (w : MvPolynomial (Var β) K) {v : Var β} {m : ℕ}
    (hv : γ v.1 ≤ m) (P : MvPolynomial (Var β) K) :
    coeffResidue γ β w (X v ^ m * P) = 0 := by
  classical
  unfold coeffResidue
  split_ifs with h
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    rw [mul_left_comm, X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    intro hle
    have h1 := hle v
    have h2 := h v
    simp only [Finsupp.single_eq_same, Finsupp.equivFunOnFinite_symm_apply_apply] at h1
    omega
  · rfl

/-- **The bound of the geometric weight may be raised**, the exponents at the targets moving with
it, when no source is a target and the exponents at the sources are within the smaller bound. -/
theorem coeffResidue_geometricWeight_bound [DecidableEq ι] (γ δ N : ι → ℤ) (E : Finset (ι × ι))
    (hE : ∀ e ∈ E, ∀ e' ∈ E, e.1 ≠ e'.2) (hd : ∀ e ∈ E, γ e.1 ≤ δ e.1)
    (hN : ∀ e ∈ E, δ e.1 ≤ N e.1) (U : MvPolynomial (Var β) K) :
    coeffResidue (fun k => γ k +
        ((∑ e ∈ E with e.2 = k, β e.1 * ((N e.1).toNat - (δ e.1).toNat) : ℕ) : ℤ)) β
      (geometricWeight K N E β * U) = coeffResidue γ β (geometricWeight K δ E β * U) := by
  set s : ι → ℕ := fun k => ∑ e ∈ E with e.2 = k, β e.1 * ((N e.1).toNat - (δ e.1).toNat)
  set J : Ideal (MvPolynomial (Var β) K) :=
    Ideal.span {p | ∃ e ∈ E, ∃ a, p = X ⟨e.1, a⟩ ^ (δ e.1).toNat} with hJ
  -- the weights agree modulo the powers of the source variables
  have hmon : (∏ v : Var β, X v ^ s v.1 : MvPolynomial (Var β) K) =
      ∏ e ∈ E, ∏ _a : Fin (β e.1), ∏ b : Fin (β e.2),
        X ⟨e.2, b⟩ ^ ((N e.1).toNat - (δ e.1).toNat) := by
    rw [Fintype.prod_sigma, ← Finset.prod_fiberwise_of_maps_to (g := fun e : ι × ι => e.2)
      fun e (_ : e ∈ E) => Finset.mem_univ e.2]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [s, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e he => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 he
    rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin (β e.1))))]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (β e.1)]
  have hcong : geometricWeight K N E β - (∏ v : Var β, X v ^ s v.1) *
      geometricWeight K δ E β ∈ J := by
    rw [← Ideal.Quotient.eq, hmon, geometricWeight, geometricWeight, ← Finset.prod_mul_distrib,
      map_prod, map_prod]
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [← Finset.prod_mul_distrib, map_prod]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    have hle : (δ e.1).toNat ≤ (N e.1).toNat := Int.toNat_le_toNat (hN e he)
    rw [Ideal.Quotient.eq, ← Finset.sum_range_add_sum_Ico _ hle, Finset.mul_sum,
      add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_zero, zero_add]
    · refine Ideal.sum_mem _ fun n hn => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.1 hn).1
      rw [pow_add, mul_assoc]
      exact J.mul_mem_right _ (Ideal.subset_span ⟨e, he, a, rfl⟩)
    · intro n hn
      rw [mul_left_comm, ← pow_add, sub_eq_zero]
      congr 2
      have := Finset.mem_range.1 hn
      omega
  refine LinearMap.ext fun P => ?_
  have hkill : ∀ p ∈ J, ∀ Q, coeffResidue (fun k => γ k + s k) β 1 (p * Q) = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he, a, rfl⟩ := hx
      intro Q
      refine coeffResidue_pow_mul _ _ ?_ Q
      have h0 : s e.1 = 0 :=
        Finset.sum_eq_zero fun e' he' => absurd (Finset.mem_filter.1 he').2.symm
          (hE e he e' (Finset.mem_filter.1 he').1)
      have := hd e he
      have := Int.self_le_toNat (δ e.1)
      simp only [h0]
      omega
    | zero => intro Q; rw [zero_mul, map_zero]
    | add x y _ _ hx hy => intro Q; rw [add_mul, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro Q; rw [smul_eq_mul, mul_comm a x, mul_assoc, hx]
  have h1 := hkill _ hcong (U * P)
  rw [sub_mul, map_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, coeffResidue_mul,
    coeffResidue_mul _ 1, one_mul, one_mul, mul_assoc (∏ v : Var β, X v ^ s v.1)] at h1
  exact h1.trans (LinearMap.congr_fun (coeffResidue_monomial_mul γ s _) P)

end Cluster.ResidueRank

end

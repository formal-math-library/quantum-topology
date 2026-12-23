/-
The coefficients of a symbol from its values.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The coefficients of a symbol from its values

A principal symbol in a chart is `ξ ↦ ∑ α ∈ S, ξ ^ α • a α`. As real monomials are linearly
independent functions, each coefficient is a fixed linear combination of finitely many values of
the symbol.

## Main results

* `EllipticFredholm.exists_coefficient_combination`: the combination.
-/

namespace EllipticFredholm

variable {ι : Type*} [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The vectors of monomials at all points span all families on a finite set of multi-indices. -/
theorem span_monomial_vectors (S : Finset (ι → ℕ)) :
    Submodule.span ℝ (Set.range fun (ξ : ι → ℝ) (β : S) => ∏ i, ξ i ^ (β : ι → ℕ) i) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  set p : MvPolynomial ι ℝ := ∑ β : S, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (β : ι → ℕ)) (f fun γ => if β = γ then 1 else 0) with hp
  have hp0 : p = 0 := MvPolynomial.funext fun ξ => by
    have h := (Submodule.mem_dualAnnihilator f).1 hf _ (Submodule.subset_span ⟨ξ, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h
    rw [hp, map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) h
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, smul_eq_mul,
      mul_comm]
    simp
  refine LinearMap.pi_ext' fun β => LinearMap.ext_ring ?_
  have h := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (β : ι → ℕ))) hp0
  simp only [hp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero,
    EmbeddingLike.apply_eq_iff_eq, Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  have e : (fun γ : S => if β = γ then (1 : ℝ) else 0) = LinearMap.single ℝ (fun _ => ℝ) β 1 := by
    ext γ; simp [Pi.single_apply, eq_comm]
  simpa [e] using h

/-- Each coefficient is a combination of finitely many values of the symbol. -/
theorem exists_coefficient_combination (S : Finset (ι → ℕ)) {α : ι → ℕ} (hα : α ∈ S) :
    ∃ c : (ι → ℝ) →₀ ℝ, ∀ a : (ι → ℕ) → W,
      a α = c.sum fun ξ r => r • ∑ β ∈ S, (∏ i, ξ i ^ β i) • a β := by
  classical
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 ((span_monomial_vectors S).ge
    (Submodule.mem_top (x := fun β : S => if (β : ι → ℕ) = α then (1 : ℝ) else 0)))
  refine ⟨c, fun a => ?_⟩
  set T : (S → ℝ) →ₗ[ℝ] W :=
    ∑ β : S, (LinearMap.proj β : (S → ℝ) →ₗ[ℝ] ℝ).smulRight (a β) with hT
  have hTapply : ∀ v, T v = ∑ β : S, v β • a β := fun v => by simp [hT]
  have h := congrArg T hc
  rw [map_finsuppSum] at h
  simp only [hTapply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum] at h
  have e : ∀ ξ : ι → ℝ, ∑ β : S, (∏ i, ξ i ^ (β : ι → ℕ) i) • a β =
      ∑ β ∈ S, (∏ i, ξ i ^ β i) • a β := fun ξ =>
    Finset.sum_coe_sort S fun β => (∏ i, ξ i ^ β i) • a β
  have hright : ∑ β : S, (if (β : ι → ℕ) = α then (1 : ℝ) else 0) • a β = a α := by
    rw [Finset.sum_coe_sort S fun β => (if β = α then (1 : ℝ) else 0) • a β]
    simp [hα]
  simp only [e, hright] at h
  exact h.symm

end EllipticFredholm

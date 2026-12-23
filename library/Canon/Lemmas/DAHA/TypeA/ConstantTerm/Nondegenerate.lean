/-
The constant term with the density is a form that is not degenerate.
-/
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The constant term is not degenerate

At `q = v = 0` the density is `∏ (1 - X_i / X_j)` over `i ≠ j`, which is `V(X) V(X⁻¹)` for the
product `V` over `i < j`.  So the constant term of `f(X) f(X⁻¹) δ` is the sum of the squares of the
coefficients of `f V`.  Hence the determinant of the constant terms of `X^a X^(-c) δ`, for finitely
many exponents `a` and `c`, is not zero.

## Main results

* `DAHA.TypeA.eq_zero_of_constantTerm_eq_zero`: a polynomial that is orthogonal to its own monomials
  is zero.
-/

noncomputable section

open MvPowerSeries (constantCoeff)

namespace DAHA.TypeA

variable {n : ℕ} {K : Type*} [Field K]

/-- The product of the `1 - X_i / X_j` over `i ≠ j`. -/
theorem exists_mul_invertVars :
    ∃ V : Laurent ℚ n, V ≠ 0 ∧
      ∏ p ∈ Finset.univ.offDiag, (1 - mon (rootExponent p)) = V * invertVars V := by
  refine ⟨∏ p ∈ Finset.univ.offDiag with p.1 < p.2, (1 - mon (rootExponent p)), ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun p hp h => ?_
    have hne : rootExponent p ≠ 0 := fun h => by
      simpa [eps, Pi.single_apply, (Finset.mem_filter.1 hp).2.ne] using congrFun h p.1
    simpa [mon, AddMonoidAlgebra.one_def, hne] using congrArg (fun f : Laurent ℚ n => f.coeff 0) h
  · rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p.1 < p.2), map_prod]
    congr 1
    refine Finset.prod_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_offDiag, Equiv.prodComm_apply, Prod.fst_swap,
        Prod.snd_swap, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h => ⟨h.1.symm, lt_of_le_of_ne h.2 h.1.symm⟩, fun h => ⟨h.1.symm, h.2.le⟩⟩
    · simp [invertVars_mon]

variable {κ : MvPowerSeries (Fin 2) ℚ →+* K} {δ : MvPowerSeries (Fin 2) (Laurent ℚ n)}

/-- The constant term of a product with a monomial. -/
theorem constantTerm_mul_mon (f : Laurent K n) (c : Exponent n) :
    constantTerm κ δ (f * mon (-c)) =
      ∑ a ∈ f.coeff.support, f.coeff a * κ (seriesCoeff (c - a) δ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (AddMonoidAlgebra.single a (f.coeff a) : Laurent K n) = f.coeff a • mon a by simp [mon],
    smul_mul_assoc, mon_mul, map_smul, constantTerm_mon, smul_eq_mul, ← sub_eq_add_neg, neg_sub]

/-- **The constant term is not degenerate**: at `q = v = 0` it is positive definite. -/
theorem eq_zero_of_constantTerm_eq_zero (hκ : Function.Injective κ)
    (hδ : constantCoeff δ = ∏ p ∈ Finset.univ.offDiag, (1 - mon (rootExponent p)))
    {f : Laurent K n} (h : ∀ c ∈ f.coeff.support, constantTerm κ δ (f * mon (-c)) = 0) :
    f = 0 := by
  classical
  by_contra hne
  set G : Matrix f.coeff.support f.coeff.support (MvPowerSeries (Fin 2) ℚ) :=
    Matrix.of fun c a => seriesCoeff (c.1 - a.1) δ with hG
  have hdet : (κ.mapMatrix G).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1
      ⟨fun a => f.coeff a.1, fun h0 => hne ?_, funext fun c => ?_⟩
    · refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
      by_contra ha
      exact ha (congrFun h0 ⟨a, Finsupp.mem_support_iff.2 ha⟩)
    · have hc := h c.1 c.2
      rw [constantTerm_mul_mon, ← Finset.sum_coe_sort] at hc
      simpa [Matrix.mulVec, dotProduct, hG, mul_comm] using hc
  rw [← RingHom.map_det, map_eq_zero_iff κ hκ] at hdet
  have hdet' := congrArg constantCoeff hdet
  rw [RingHom.map_det, map_zero, ← Matrix.exists_mulVec_eq_zero_iff] at hdet'
  obtain ⟨y, hy, hy0⟩ := hdet'
  obtain ⟨V, hV, hW⟩ := exists_mul_invertVars (n := n)
  set g : Laurent ℚ n := ∑ a : f.coeff.support, y a • mon a.1 with hg
  have hmon : ∀ (f : Laurent ℚ n) a c, (f * mon a).coeff c = f.coeff (c - a) := fun f a c => by
    conv_lhs => rw [← sub_add_cancel c a]
    rw [mon, AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  have hWg : ∀ c : f.coeff.support, (V * invertVars V * g).coeff c.1 = 0 := fun c => by
    have hc := congrFun hy0 c
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hG,
      Matrix.of_apply, Pi.zero_apply] at hc
    rw [← hc, ← hW, ← hδ, hg, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, hmon, smul_eq_mul, mul_comm]
    rfl
  have hz : ((V * g) * invertVars (V * g)).coeff 0 = 0 := by
    rw [map_mul, show V * g * (invertVars V * invertVars g) = V * invertVars V * g * invertVars g by
      ring]
    conv_lhs => rw [hg, map_sum, ← hg, Finset.mul_sum]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [map_smul, invertVars_mon, mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, hmon, zero_sub,
      neg_neg, hWg, smul_zero]
  rw [coeff_mul_laurent] at hz
  simp only [coeff_invertVars, zero_sub, neg_neg] at hz
  have hVg : V * g = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun b => by
    by_contra hb
    exact hb (mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_self_nonneg _).1 hz b (Finsupp.mem_support_iff.2 hb))))
  refine hy (funext fun a => ?_)
  have := congrArg (fun x : Laurent ℚ n => x.coeff a.1) ((mul_eq_zero.1 hVg).resolve_left hV)
  simpa [hg, mon, Finsupp.single_apply] using this

end DAHA.TypeA

end

/-
The bounds of the values of the Macdonald polynomials in two variables.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Conjugation
import Canon.Lemmas.DAHA.TypeA.Stable.InvariantBounds
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldOrders
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters

/-!
# Bounds of the values

Over `ℚ(r, v)` with `q = r²` and `t = v²`: when the `boxNorm P_ν` are stable over `ℤ[q⁻¹, t]`, the
coefficients of `P_ν`, being fixed by the inversion of `q` and `t`, are regular at `q = 0` and at
`t = 0`, and so the values keep the bounds that the inductions along torus words start from.

## Main results

* `DAHA.TypeA.valueBoundsT_variables`: the bounds at `t = 0`.
* `DAHA.TypeA.valueBoundsQ_variables`: the bounds at `q = 0`, given those at `t^(-ρ)`.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
  (D : MacdonaldData r v)
  (hJ : ∀ ν, ∃ J : Family (FractionRing (MvPolynomial (Fin 2) ℚ)),
    IsStable (Subring.closure {(((r ^ 2)⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2})
      v (ν.colLen 0) 0 J ∧
      ∀ n, ν.colLen 0 ≤ n + 1 → boxNorm (r ^ 2) v ν • D.poly ν n = J n)

include hJ in
/-- The coefficients times `boxNorm` are polynomials in `q⁻¹` and `t`. -/
theorem coeff_mul_boxNorm_mem (ν : YoungDiagram) (n : ℕ) (b : Exponent n)
    (hn : ν.colLen 0 ≤ n + 1) :
    (D.poly ν n).coeff b * boxNorm (r ^ 2) v ν ∈
      Subring.closure {(((r ^ 2)⁻¹ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)),
        (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2} := by
  obtain ⟨J, ⟨ψ, hψ, hJψ⟩, hDJ⟩ := hJ ν
  have h := (nonneg_and_coeff_mem_of_mem_stableFamilies hψ
    (Subring.subset_closure (by simp)) n b).1
  rw [← hJψ n hn, ← hDJ n hn, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm] at h
  exact h

include hr hv hJ

/-- The bounds of the values at `t = 0`. -/
theorem valueBoundsT_variables :
    D.ValueBoundsT rightOrderHom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := by
  have key : ∀ μ ν, _ := fun μ ν =>
    hasOrderGE_right_macdonaldValue (μ := μ) (ν := ν) (Q := D.value μ ν) (P := D.poly ν) hr hv
      le_rfl (D.isMacdonald ν) (fun m b hm => coeff_mul_boxNorm_mem D hJ ν m b hm)
      (N₀ := μ.colLen 0 + ν.colLen 0)
      (fun m hm => D.value_eq μ ν m (by omega) (by omega))
  exact ⟨fun μ ν => (key μ ν).1, fun μ ν => (key μ ν).2⟩

/-- The bounds of the values at `q = 0`, given those of the values at `t^(-ρ)`. -/
theorem valueBoundsQ_variables
    (hbot : ∀ ν, seriesPart leftOrderHom 0 (D.value ⊥ ν) ≠ 0)
    (hscale : ∀ ν b, 1 ≤ b → seriesPart leftOrderHom 0 (D.value ⊥ (scaleRows b ν)) =
      Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (2 * ((b - 1) * rowMoment ν))) *
        seriesPart leftOrderHom 0 (D.value ⊥ ν)) :
    D.ValueBoundsQ leftOrderHom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) := by
  obtain ⟨σ, hσr, hσv⟩ := exists_ringEquiv_inv_variables hr hv
  have hfix : ∀ ν m b, ν.colLen 0 ≤ m + 1 →
      σ.toRingHom ((D.poly ν m).coeff b) = (D.poly ν m).coeff b := fun ν m b hm =>
    (D.isMacdonald ν m hm).map_eq (independentParameters_sq_variables hr hv)
      (by simp [hσr, inv_pow]) (by simp [hσv]) b
  refine ⟨fun μ ν i => ?_, fun μ ν hμν => Polynomial.ext fun i => ?_, hbot, hscale⟩
  · exact hasOrderGE_left_coeff_macdonaldValue hr hv (σ := σ.toRingHom) hσr hσv le_rfl
      (D.isMacdonald ν) (fun m b hm => coeff_mul_boxNorm_mem D hJ ν m b hm) (hfix ν)
      (N₀ := μ.colLen 0 + ν.colLen 0)
      (fun m hm => D.value_eq μ ν m (by omega) (by omega)) i
  · rw [coeff_seriesPart, coeff_left_coeff_macdonaldValue hr hv (σ := σ.toRingHom) hσr hσv le_rfl
      (D.isMacdonald ν) (fun m b hm => coeff_mul_boxNorm_mem D hJ ν m b hm) (hfix ν)
      (N₀ := μ.colLen 0 + ν.colLen 0)
      (fun m hm => D.value_eq μ ν m (by omega) (by omega)) hμν i, Polynomial.coeff_C,
      Units.val_mk0, ← zpow_natCast]
    push_cast
    rfl

end DAHA.TypeA

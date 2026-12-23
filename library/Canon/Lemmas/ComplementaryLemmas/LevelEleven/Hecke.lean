import Canon.Lemmas.ComplementaryLemmas.LevelEleven.BaseChange
import Canon.Lemmas.ComplementaryLemmas.LevelEleven.QExpansion
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeEleven
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.TraceTranslate

/-!
# Hecke operators and the involution at level eleven

On the homology of `X₀(11)` the Hecke operator `Tₙ` is multiplication by the `n`-th Fourier
coefficient of the cusp form, and the involution `w₁₁` is multiplication by `-1`.

## Main results

* `ComplementaryLemmas.LevelEleven.eigenvalue_smul`
* `ComplementaryLemmas.LevelEleven.neg_eq_comp`
-/

open CongruenceSubgroup UpperHalfPlane
open scoped ModularForm

noncomputable section

namespace ComplementaryLemmas.LevelEleven

/-- The `n`-th Fourier coefficient of the cusp form. -/
def eigenvalue (n : ℕ) : ℤ := (exists_int_coeff n).choose

theorem coe_eigenvalue (n : ℕ) : (eigenvalue n : ℂ) = (qExpansion 1 form).coeff n :=
  (exists_int_coeff n).choose_spec.symm

/-- The Hecke operator `Tₙ` is multiplication by the `n`-th Fourier coefficient. -/
theorem gamma0Hecke_eq (n : ℕ) : CuspForm.gamma0Hecke 11 n = (eigenvalue n : ℂ) • 1 := by
  rw [coe_eigenvalue]
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨b, -, h, -⟩ := exists_coeff
    rw [h, zero_smul]
    simp [CuspForm.gamma0Hecke]
  · exact WeightTwoPeriods.gamma0Hecke_eleven coeff_one hn

/-- The transpose of `Tₙ` on the cycles. -/
theorem eigenvalue_smul (n : ℕ) (φ : ModularCurve.jacobianPeriodLattice 11) :
    ((eigenvalue n • φ : ModularCurve.jacobianPeriodLattice 11) :
      Module.Dual ℂ (CuspForm (Gamma0 11) 2)) =
      (φ : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) ∘ₗ CuspForm.gamma0Hecke 11 n := by
  refine LinearMap.ext fun g => ?_
  simp [gamma0Hecke_eq]

/-- The involution `w₁₁` multiplies every cusp form by `-1`. -/
theorem traceTranslate_atkinLehner : CuspForm.traceTranslate 11 11
    (ModularForm.atkinLehnerMatrix 11) (WeightTwoPeriods.det_atkinLehnerMatrix_pos 11) = -1 := by
  refine LinearMap.ext fun g => ?_
  obtain ⟨c, rfl⟩ := exists_eq_smul form_ne_zero g
  have h : CuspForm.traceTranslate 11 11 (ModularForm.atkinLehnerMatrix 11)
      (WeightTwoPeriods.det_atkinLehnerMatrix_pos 11) form = -form := DFunLike.coe_injective (by
    refine (WeightTwoPeriods.coe_traceTranslate _
      WeightTwoPeriods.exists_atkinLehnerMatrix_mul form).trans ?_
    exact form_slash_fricke (by simpa using! WeightTwoPeriods.map_atkinLehnerMatrix 11))
  rw [map_smul, h, LinearMap.neg_apply, Module.End.one_apply, smul_neg]

/-- The transpose of `w₁₁` on the cycles. -/
theorem neg_eq_comp (φ : ModularCurve.jacobianPeriodLattice 11) :
    ((-φ : ModularCurve.jacobianPeriodLattice 11) : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) =
      (φ : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) ∘ₗ CuspForm.traceTranslate 11 11
        (ModularForm.atkinLehnerMatrix 11) (WeightTwoPeriods.det_atkinLehnerMatrix_pos 11) := by
  rw [traceTranslate_atkinLehner]
  refine LinearMap.ext fun g => ?_
  simp

end ComplementaryLemmas.LevelEleven

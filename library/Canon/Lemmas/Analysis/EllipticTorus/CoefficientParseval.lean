/-
The pairing of coefficient families is that of the functions on the cube.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CoefficientAdjoint
import Canon.Lemmas.Analysis.EllipticTorus.Embedding

/-!
# Parseval for the pairing

The sum of the inner products of an absolutely summable family with the coefficients of a
continuous function is the integral over the cube of the inner products of the series and the
function.

## Main results

* `EllipticTorus.integral_inner_fourierSeries`: the identity.
-/

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- **Parseval** for a series and a continuous function. -/
theorem integral_inner_fourierSeries {c : (ι → ℤ) → V} (hc : kerNorm 0 c ≠ ⊤)
    {g : (ι → ℝ) → V} (hg : Continuous g) :
    ∫ y in unitCube ι, ⟪fourierSeries c y, g y⟫_ℂ = coeffInner c (coeff g) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hconj : ∀ (n : ι → ℤ) (y : ι → ℝ), (starRingEnd ℂ) (character n y) = character (-n) y := by
    intro n y
    simp [character, ← Complex.exp_conj, Finset.sum_neg_distrib, Complex.conj_ofNat]
  have hn : ∀ (n : ι → ℤ), ∀ y ∈ unitCube ι, ‖⟪character n y • c n, g y⟫_ℂ‖ ≤ ‖c n‖ * R :=
    fun n y hy => (norm_inner_le_norm _ _).trans <| by
      rw [norm_smul, norm_character, one_mul]
      exact mul_le_mul_of_nonneg_left (hR y (unitCube_subset_Icc hy)) (norm_nonneg _)
  have hint : ∀ n, IntegrableOn (fun y => ⟪character n y • c n, g y⟫_ℂ) (unitCube ι) := fun n =>
    integrableOn_unitCube
      (((contDiff_character n (k := 0)).continuous.smul continuous_const).inner hg)
  have hvol : (volume : Measure (ι → ℝ)).real (unitCube ι) = 1 := by
    simp [measureReal_def, volume_unitCube]
  have hsum : Summable fun n => ∫ y in unitCube ι, ‖⟪character n y • c n, g y⟫_ℂ‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      ((summable_norm_of_kerNorm hc).mul_right R)
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := ‖c n‖ * R)
      (f := fun y => ‖⟪character n y • c n, g y⟫_ℂ‖) (s := unitCube ι)
      (by simp [volume_unitCube]) fun y hy => by rw [norm_norm]; exact hn n y hy
    rw [hvol, mul_one] at h
    exact le_trans (le_abs_self _) h
  calc ∫ y in unitCube ι, ⟪fourierSeries c y, g y⟫_ℂ
      = ∫ y in unitCube ι, ∑' n, ⟪character n y • c n, g y⟫_ℂ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        show ⟪∑' n, character n y • c n, g y⟫_ℂ = _
        have hs := summable_character_smul hc y
        have h := congrArg (starRingEnd ℂ) ((innerSL ℂ (g y)).map_tsum hs)
        simp only [innerSL_apply_apply, inner_conj_symm, Complex.conj_tsum] at h
        exact h
    _ = ∑' n, ∫ y in unitCube ι, ⟪character n y • c n, g y⟫_ℂ :=
        (integral_tsum_of_summable_integral_norm hint hsum).symm
    _ = coeffInner c (coeff g) := by
        refine tsum_congr fun n => ?_
        rw [coeff, ← integral_inner (integrable_character_smul (integrableOn_unitCube hg) _) (c n)]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp [inner_smul_left, inner_smul_right, hconj]

end EllipticTorus

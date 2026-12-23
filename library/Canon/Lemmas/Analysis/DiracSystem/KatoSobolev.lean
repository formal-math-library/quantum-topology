/-
The inequality of Sobolev for twisted derivatives in dimension four.
-/
import Canon.Lemmas.Analysis.DiracSystem.TwistedGarding
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# The inequality of Sobolev and Kato

In dimension four a function with compact support is bounded in `L⁴` by the square mean of its
derivatives twisted by any potential: the derivative of `√(ε² + |u|²)` is bounded by the twisted
derivative, since the twist is skew.

## Main result

* `DiracSystem.exists_eLpNorm_four_le_twistDeriv`.
-/

open MeasureTheory Set Filter Topology Module
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {J : F →L[ℝ] F}

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of `√(ε² + |u|²)` is bounded by the twisted derivative of `u`. -/
theorem abs_fderiv_sqrt_le (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫) {ε : ℝ} (hε : 0 < ε) {u : E → F}
    (hu : ContDiff ℝ 1 u) (v : ι → E) (α : ι → E → ℝ) (i : ι) (x : E) :
    |fderiv ℝ (fun y => √(ε ^ 2 + ‖u y‖ ^ 2) - ε) x (v i)| ≤ ‖twistDeriv v J α u i x‖ := by
  have hd := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hpos : 0 < ε ^ 2 + ‖u x‖ ^ 2 := by positivity
  rw [((((hd.norm_sq).const_add (ε ^ 2)).sqrt hpos.ne').sub_const ε).fderiv]
  have hskew : ⟪u x, J (u x)⟫ = 0 := by
    have h := hJ (u x) (u x)
    rw [real_inner_comm (u x) (J (u x))] at h
    linarith
  have hkey : ⟪u x, fderiv ℝ u x (v i)⟫ = ⟪u x, twistDeriv v J α u i x⟫ := by
    simp [twistDeriv, inner_add_right, real_inner_smul_right, hskew]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, hkey]
  have hle : ‖u x‖ ≤ √(ε ^ 2 + ‖u x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])
  have hs : 0 < √(ε ^ 2 + ‖u x‖ ^ 2) := Real.sqrt_pos.2 hpos
  rw [show 1 / (2 * √(ε ^ 2 + ‖u x‖ ^ 2)) * (2 * ⟪u x, twistDeriv v J α u i x⟫) =
    ⟪u x, twistDeriv v J α u i x⟫ / √(ε ^ 2 + ‖u x‖ ^ 2) by field_simp, abs_div, abs_of_pos hs,
    div_le_iff₀ hs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- **The inequality of Sobolev and Kato in dimension four**: a function supported in a compact
set is bounded in `L⁴` by its twisted derivatives in square mean, whatever the potential. -/
theorem exists_eLpNorm_four_le_twistDeriv {κ : Type*} [Fintype κ] (hE : finrank ℝ E = 4)
    (v : Basis κ ℝ E) (hJ : ∀ p q, ⟪J p, q⟫ = -⟪p, J q⟫) :
    ∃ C : ℝ≥0, ∀ u : E → F, ContDiff ℝ 1 u → HasCompactSupport u →
      ∀ α : κ → E → ℝ, (∀ i, Continuous (α i)) →
      eLpNorm u 4 μ ≤ C * ∑ i, eLpNorm (twistDeriv v J α u i) 2 μ := by
  obtain ⟨C₁, hC₁, hop⟩ := v.exists_opNorm_le (F := ℝ)
  set C₂ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ μ (2 : ℝ≥0)
  refine ⟨C₂ * C₁.toNNReal, fun u hu hs α hα => ?_⟩
  set P := twistDeriv v J α u
  set R := ((C₂ * C₁.toNNReal : ℝ≥0) : ℝ≥0∞) * ∑ i, eLpNorm (P i) 2 μ
  set K := tsupport u
  have hK : IsCompact K := hs
  have hb : ∀ ε > (0 : ℝ), eLpNorm u 4 μ ≤ R + ENNReal.ofReal ε * μ K ^ (4 : ℝ)⁻¹ := by
    intro ε hε
    set f : E → ℝ := fun y => √(ε ^ 2 + ‖u y‖ ^ 2) - ε with hf
    have hf1 : ContDiff ℝ 1 f :=
      ((contDiff_const.add (hu.norm_sq ℝ)).sqrt fun y => by positivity).sub contDiff_const
    have hfs : HasCompactSupport f := hs.mono fun y hy => by
      contrapose! hy
      simp [hf, Function.notMem_support.1 hy, Real.sqrt_sq hε.le]
    have h4 := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) μ (p := 2) (p' := 4) hf1 hfs one_le_two
      (by omega) (by rw [hE]; norm_num)
    have hcP : ∀ i, Continuous (P i) := continuous_twistDeriv hα hu
    have hS : eLpNorm (fderiv ℝ f) 2 μ ≤ (C₁.toNNReal : ℝ≥0∞) * ∑ i, eLpNorm (P i) 2 μ := by
      calc eLpNorm (fderiv ℝ f) 2 μ
          ≤ ENNReal.ofReal C₁ * eLpNorm (fun x => ∑ i, ‖P i x‖) 2 μ := by
            refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]
            refine hop (Finset.sum_nonneg fun j _ => norm_nonneg _) fun j => ?_
            exact (abs_fderiv_sqrt_le hJ hε hu v α j x).trans
              (Finset.single_le_sum (f := fun j => ‖P j x‖) (fun j _ => norm_nonneg _)
                (Finset.mem_univ j))
        _ ≤ _ := by
            refine mul_le_mul' le_rfl ?_
            calc eLpNorm (fun x => ∑ j, ‖P j x‖) 2 μ
                = eLpNorm (∑ j, fun x => ‖P j x‖) 2 μ := by congr 1; funext x; simp
              _ ≤ ∑ j, eLpNorm (fun x => ‖P j x‖) 2 μ :=
                  eLpNorm_sum_le (fun j _ => (hcP j).norm.aestronglyMeasurable) (by norm_num)
              _ = _ := by simp only [eLpNorm_norm]
    have hle : eLpNorm u 4 μ ≤ eLpNorm (f + K.indicator fun _ => ε) 4 μ := by
      refine eLpNorm_mono fun x => ?_
      rw [Pi.add_apply, Real.norm_eq_abs]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, hf]
        simp only [sub_add_cancel]
        exact (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])).trans (le_abs_self _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    refine hle.trans ((eLpNorm_add_le hf1.continuous.aestronglyMeasurable
      (aestronglyMeasurable_const.indicator hK.isClosed.measurableSet) (by norm_num)).trans
      (add_le_add ?_ ?_))
    · calc eLpNorm f 4 μ ≤ C₂ * eLpNorm (fderiv ℝ f) 2 μ := by simpa [C₂] using h4
        _ ≤ R := by
          simp only [R, ENNReal.coe_mul, mul_assoc]
          exact mul_le_mul' le_rfl hS
    · refine (eLpNorm_indicator_const_le ε 4).trans_eq ?_
      rw [Real.enorm_eq_ofReal hε.le]
      norm_num
  have hlim : Tendsto (fun ε : ℝ => R + ENNReal.ofReal ε * μ K ^ (4 : ℝ)⁻¹) (𝓝[>] 0) (𝓝 R) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hfin : μ K ^ (4 : ℝ)⁻¹ ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hfin)
    simpa using tendsto_const_nhds.add h2
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hb)

end DiracSystem

/-
An operator of Dirac type is solvable on smooth sections.
-/
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.SpectralFlow.RegularScale.Solve

/-!
# Solvability of operators read in charts

The limits of Cauchy sequences of weak solutions of `(T - μ) u = f` with smooth `f` are smooth,
so an operator of Dirac type has a scale in the sense of `SpectralFlow.SolvableOperator`.

## Main results

* `DiracSystem.Readings.IsDirac.solvableOperator`: solvability.
-/

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}

/-- **An operator of Dirac type is solvable** on the space of smooth sections. -/
theorem Readings.IsDirac.solvableOperator (h : X.IsDirac bas T a b) :
    SpectralFlow.SolvableOperator T := by
  refine { h.regularOperator with exists_tendsto_source := fun k f u hu hk => ?_ }
  refine X.exists_tendsto_of_local u hu fun c => ?_
  obtain ⟨W, w, hW, hcW, hWU, hw, hint, hlim, hweak⟩ :=
    Readings.exists_weak_solution_of_image h k hu hk c
  obtain ⟨χ, -, hχs, hχU, -, V, hV, hcV, hV1⟩ := exists_cutoff (X.isCompact_core c) hW hcW
  have hVW : V ⊆ W := fun x hx => hχU (subset_tsupport χ (by simp [hV1 x hx]))
  have hVc : IsCompact (closure V) := hχs.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => subset_tsupport χ (by simp [hV1 x hx])) (isClosed_tsupport χ))
  have hVU := hVW.trans hWU
  obtain ⟨G, hG, hsym, hpos⟩ := h.exists_gram c
  obtain ⟨g, hg, hwg⟩ := exists_contDiffOn_ae_eq_of_weak_eq bas hV hVc
    (fun i => (h.contDiffOn_symbol c i).mono hVU) (fun i j => (hG i j).mono hVU)
    (fun i j x hx => hsym i j x (hVU hx)) (fun x hx => hpos x (hVU hx))
    (b := fun x => b c x - k • ContinuousLinearMap.id ℝ F)
    (((h.contDiffOn_zeroOrder c).mono hVU).sub contDiffOn_const)
    ((X.contDiffOn_read c f).mono hVU) hw
    fun ψ hψ hψs hψV => by
      simpa only [sub_apply, smul_apply, ContinuousLinearMap.id_apply] using
        hweak ψ hψ hψs (hψV.trans hVW)
  refine ⟨V, g, hV, hcV, hVU, hg, fun n => ((hint n).mono_set hVW).congr_fun_ae ?_, ?_⟩
  · filter_upwards [hwg] with x hx
    rw [hx]
  refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hlim
  refine le_of_eq_of_le (integral_congr_ae ?_)
    (setIntegral_mono_set (hint n) (ae_of_all _ fun x => sq_nonneg _) hVW.eventuallyLE)
  filter_upwards [hwg] with x hx
  rw [hx]

end DiracSystem

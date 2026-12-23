import Canon.Lemmas.ComplementaryLemmas.DensityIntegral
import Canon.Manifold.Integral

/-!
# Tests for the integral of a density
-/

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace ComplementaryLemmas.DensityIntegralSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {P : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P] [SigmaCompactSpace P]

/-- On an oriented manifold, the integral of a form of top degree is the integral of the density
which it defines: the value of the form on a frame, with a sign for the frames which do not agree
with the orientation. -/
theorem densityIntegral_eq_integral (o : Manifold.Orientation I P)
    (α : (x : P) → TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℂ) :
    densityIntegral I rfl (fun p : (frameBundle E (TangentSpace I : P → Type _) rfl).E ↦
      Manifold.frameSign (o.toFun (TotalSpace.proj p))
          (fun i ↦ (TotalSpace.snd p : (Fin _ → ℝ) ≃ₗ[ℝ] _) (Pi.single i 1)) •
        α (TotalSpace.proj p)
          (fun i ↦ (TotalSpace.snd p : (Fin _ → ℝ) ≃ₗ[ℝ] _) (Pi.single i 1))) =
      Manifold.integral I o α := by
  have hb : finBasisOfFinrankEq ℝ E rfl = finBasis ℝ E := Basis.reindex_refl _
  rw [densityIntegral, Manifold.integral, dif_pos rfl, hb]
  refine finsum_congr fun c ↦ MeasureTheory.setIntegral_congr_fun
    (Manifold.measurableSet_extChartAt_target I c) fun y hy ↦ ?_
  have hx : (extChartAt I c).symm y ∈ (chartAt H c).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I c).map_target hy
  have hv : (fun i ↦ Manifold.coordFrame I rfl c ((extChartAt I c).symm y) (Pi.single i 1)) =
      Manifold.chartFrame I c ((extChartAt I c).symm y) := by
    funext i
    rw [coordFrame_apply I rfl hx, Manifold.chartFrame, FrameBundle.modelEquiv,
      Basis.equivFun_symm_single, hb]
  refine Eq.trans (congrArg (fun v : Fin (finrank ℝ E) → TangentSpace I ((extChartAt I c).symm y) ↦
    ((Manifold.chartPartition I P).1 c ((extChartAt I c).symm y) : ℂ) *
      (Manifold.frameSign (o.toFun ((extChartAt I c).symm y)) v • α ((extChartAt I c).symm y) v))
    hv) ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, mul_assoc, Fin.cast_eq_self]

end ComplementaryLemmas.DensityIntegralSanity

end

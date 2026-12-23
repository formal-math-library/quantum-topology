/-
Integrals over a hyperbolic 3-manifold in the coordinates `(x, y, log t)`.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.GaugeFrame
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CellIntegral
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.SupportParametrization

/-!
# Integrals in the coordinates `(x, y, log t)`

## Main results

* `Checks.ChernSimonsMetric.integral_eq_setIntegral_of_preserves`: the integral of a 3-form through
  a parametrization that preserves orientation.
* `Checks.ChernSimonsMetric.setIntegral_exp_mul_fromLog`: the change from `(x, y, log t)` to
  `(z, t)`.
-/

open Set Module MeasureTheory Manifold Hyperbolic Hyperbolic.CoordinateModels
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **The integral of a 3-form of compact support through a parametrization** that preserves
orientation and is a bijection of a measurable set to the manifold. -/
theorem integral_eq_setIntegral_of_preserves {o : Orientation (𝓡 3) M}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡 3) α)
    (hαc : IsCompact (closure {x | α x ≠ 0})) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (ho : (Orientation.euclidean 3).Preserves o φ) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : MeasurableSet U) (hinj : InjOn φ U) (hsurj : φ '' U = univ) :
    integral (𝓡 3) o α =
      ∫ y in U, pullback (𝓡 3) (𝓡 3) φ α y fun i => EuclideanSpace.single i 1 := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr hn.symm)).toBasis
  have hb : b.addHaar = volume := OrthonormalBasis.addHaar_eq_volume _
  rw [integral_eq_setIntegral_of_null_of_isCompact (𝓡 3) o hα.continuousInCharts hαc hn.symm b hU
    (fun z _ => (hφ z).mdifferentiableAt (by simp)) hinj fun c => ?_, hb]
  · refine setIntegral_congr_fun hU fun x _ => ?_
    have hsign : frameSign (o.toFun (φ x)) (fun i => mfderiv (𝓡 3) (𝓡 3) φ x (b i)) = 1 := by
      obtain ⟨A, hA, hAo⟩ := ho x
      let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
      have hbo : b.orientation = (Orientation.euclidean 3).toFun x := by
        show _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) _ _
        rw [← Basis.orientation_reindex]
        congr 1
        exact Basis.eq_of_apply_eq fun i => by simp [b]
      refine if_pos ⟨b.map A', funext fun i => hA _, (Basis.orientation_map b A').trans ?_⟩
      rw [hbo, ← hAo]
      exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 3))
        (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) _).symm
    show frameSign _ _ • _ = _
    rw [hsign, one_smul]
    have hbi : ∀ i, b (Fin.cast hn.symm i) = EuclideanSpace.single i 1 := fun i => by simp [b]
    exact congrArg (α (φ x)) (funext fun i => congrArg (mfderiv (𝓡 3) (𝓡 3) φ x) (hbi i))
  · refine measure_mono_null (t := ∅) (fun y hy => ?_) measure_empty
    exact hy.2.2 (hsurj ▸ mem_univ _)

/-- **The change from `(x, y, log t)` to `(z, t)`.** -/
theorem setIntegral_exp_mul_fromLog {F : Set UpperHalfSpace} (hF : MeasurableSet F)
    (f : ℂ × ℝ → ℝ) :
    ∫ y in logChart ⁻¹' F, Real.exp (y 2) * f (fromLog y) = ∫ x in coords '' F, f x := by
  let L : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hinj : Function.Injective (fromLog ∘ L) :=
    (coords_injective.comp logChartHomeomorph.injective).comp L.injective
  have himg : (fromLog ∘ L) '' (L ⁻¹' (logChart ⁻¹' F)) = coords '' F := by
    rw [image_comp, image_preimage_eq _ L.surjective]
    exact (image_comp coords logChart _).trans
      (congrArg (coords '' ·) (image_preimage_eq F logChartHomeomorph.surjective))
  have hψ : ∀ c, HasFDerivAt (fromLog ∘ L) ((fderiv ℝ fromLog (L c)).comp
      (L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3))) c := fun c =>
    (contDiff_fromLog.differentiable (by simp) (L c)).hasFDerivAt.comp c L.hasFDerivAt
  have hdet : ∀ c, (FiniteTypeFoundations.cellJacobian (fromLog ∘ L) c).det =
      Real.exp (c 2) := fun c => by
    have h : ∀ a, fderiv ℝ (fromLog ∘ L) c (Pi.single a 1) =
        fderiv ℝ fromLog (L c) (L (Pi.single a 1)) := fun a => by
      rw [(hψ c).fderiv]
      rfl
    simp only [FiniteTypeFoundations.cellJacobian, h, fderiv_fromLog]
    simp [Matrix.det_fin_three, FiniteTypeFoundations.axisCoord, L]
  have h := FiniteTypeFoundations.setIntegral_image_eq_abs_det
    (s := L ⁻¹' (logChart ⁻¹' F)) ((hF.preimage logChartHomeomorph.continuous.measurable).preimage
      L.continuous.measurable) (fun c _ => (hψ c).differentiableAt) hinj.injOn
    fun x => (f x : ℂ)
  rw [himg] at h
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    L.toHomeomorph.measurableEmbedding (fun y => Real.exp (y 2) * f (fromLog y)) (logChart ⁻¹' F)
  rw [← h1]
  refine Complex.ofReal_injective ?_
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  show _ = |(FiniteTypeFoundations.cellJacobian (fromLog ∘ L) c).det| • (f (fromLog (L c)) : ℂ)
  rw [hdet, abs_of_pos (Real.exp_pos _), Complex.real_smul]
  exact Complex.ofReal_mul _ _

end Checks.ChernSimonsMetric

end

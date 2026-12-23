/-
The smooth kernels of differences of propagators.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Regularity

/-!
# Differences of propagators

The sum over the places of the transposed Laplacian takes the difference of two parametrices to a
smooth kernel, so by elliptic regularity the difference is a smooth kernel and so is that of the
propagators.

## Main results

* `BVTheory.exists_isPropagatorDifference`
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The functional of a smooth kernel as an integral over the square. -/
theorem kernelIntegral_eq_integral_pi {E : FieldBundle n M} {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) {K t : Kernel E 2} (hK : IsSmoothKernel K)
    (ht : IsTestKernel t) :
    kernelIntegral μ K t = ∫ x, ∑ α, K x α * t x α ∂(Measure.pi fun _ : Fin 2 => μ) := by
  have := hμ.isLocallyFiniteMeasure
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  rw [(kernelIntegral_eq_integral_prod hμ hK ht).2,
    ← hmp.integral_comp' (fun p : M × M => ∑ α, K ![p.1, p.2] α * t ![p.1, p.2] α)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : ![x 0, x 1] = x := funext fun i => by fin_cases i <;> rfl
  simp [e]

variable {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- **Two parametrices differ by a smooth kernel**, and so do their propagators. -/
theorem exists_isPropagatorDifference (Φ Ψ : Parametrix G) :
    ∃ P, IsPropagatorDifference Φ Ψ P := by
  have hμ := T.isSmoothPositiveDensity
  have hΦ := Φ.2.isDistribution.isTestFunctional
  have hΨ := Ψ.2.isDistribution.isTestFunctional
  set H : Functional T.bundle 2 := Ψ.1 + (-1 : ℝ) • Φ.1 with hHdef
  have hH : IsTestFunctional H := hΨ.add (hΦ.const_smul _)
  obtain ⟨k, hk, hkt⟩ := Φ.2.exists_smooth
  obtain ⟨k', hk', hkt'⟩ := Ψ.2.exists_smooth
  set σ := Equiv.swap (0 : Fin 2) 1
  have hnk : IsSmoothKernel ((-1 : ℝ) • k) := hk.const_smul _
  set d : Kernel T.bundle 2 := k' + (-1 : ℝ) • k
  have hd : IsSmoothKernel d := hk'.add hnk
  have hD := G.isFieldOperator_laplacian
  obtain ⟨g, hg, hgt⟩ := G.isGeneralisedLaplacian.exists_contMDiffOn_of_sum_applyAt
    (D := G.laplacian) hμ hD.1 (k := 2) two_pos hH.extendTest_spec.1 isOpen_univ
    (f := d + reindex σ d) (hd.add (hd.reindex σ)).contMDiffOn fun t ht _ => by
      rw [← kernelIntegral_eq_integral_pi hμ (hd.add (hd.reindex σ)) ht,
        kernelIntegral_add_left hμ hd (hd.reindex σ) ht, kernelIntegral_reindex hμ hd ht,
        kernelIntegral_add_left hμ hk' hnk ht, kernelIntegral_add_left hμ hk' hnk ht.reindex_two,
        kernelIntegral_smul_left, kernelIntegral_smul_left]
      rw [Fin.sum_univ_two, hH.extendTest_apply_testKernel (hD.2.isTestKernel_applyAt 0 0 ht),
        hH.extendTest_apply_testKernel (hD.2.isTestKernel_applyAt 0 1 ht)]
      simp only [hHdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        apply_laplacianTranspose_one Φ ht, apply_laplacianTranspose_one Ψ ht]
      have a := hkt t ht
      have b := hkt _ ht.reindex_two
      have a' := hkt' t ht
      have b' := hkt' _ ht.reindex_two
      rw [diagonalIntegral_reindex] at b b'
      linear_combination a' + b' - a - b
  have hgs : IsSmoothKernel g := contMDiffOn_univ.1 hg
  have hgt' : ∀ t, IsTestKernel t → kernelIntegral T.density g t = Ψ.1 t - Φ.1 t := fun t ht => by
    rw [kernelIntegral_eq_integral_pi hμ hgs ht, ← hgt t ht (subset_univ _),
      hH.extendTest_apply_testKernel ht]
    simp [hHdef, sub_eq_add_neg]
  have hA := G.isFieldOperator
  have hAt := G.isFieldOperator_transpose
  have hs := fun i => hA.isSmoothKernel_applyAt 1 i hgs
  refine ⟨(1 / 2 : ℝ) • (applyAt 1 G.op 0 g + applyAt 1 G.op 1 g),
    ((hs 0).add (hs 1)).const_smul _, fun t ht => ?_⟩
  rw [kernelIntegral_smul_left, kernelIntegral_add_left hμ (hs 0) (hs 1) ht,
    (hA.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hA hAt 1 0 hgs ht,
    (hA.isTranspose_transpose hμ).kernelIntegral_applyAt hμ hA hAt 1 1 hgs ht,
    hgt' _ (hAt.isTestKernel_applyAt 1 0 ht), hgt' _ (hAt.isTestKernel_applyAt 1 1 ht)]
  simp only [propagator, Fin.sum_univ_two]
  ring

end BVTheory

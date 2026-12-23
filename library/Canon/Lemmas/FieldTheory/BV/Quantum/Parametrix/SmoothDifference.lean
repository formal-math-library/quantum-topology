/-
The propagators of parametrices that differ by a smooth kernel.
-/
import Canon.Lemmas.FurtherTheory.BV.ParametrixShift

/-!
# Propagators and smooth kernels

The propagator of a parametrix is defined by transposed operators, as the parametrix is a
distribution. On smooth kernels these are the operators themselves: if two parametrices differ by a
smooth kernel `K`, their propagators differ by the smooth kernel `½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF) K`.
-/

open scoped Manifold ContDiff

namespace BVTheory

/-- **The operator `½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF)` of the propagator.** If two parametrices differ by a
smooth kernel `K`, their propagators differ by `½ (Q^GF ⊗ 1 + 1 ⊗ Q^GF) K`. -/
theorem propagator_sub_propagator {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} {Φ Ψ : Parametrix G} {K : Kernel T.bundle 2} (hK : IsSmoothKernel K)
    (h : ∀ t, IsTestKernel t → Ψ.1 t - Φ.1 t = kernelIntegral T.density K t)
    {t : Kernel T.bundle 2} (ht : IsTestKernel t) :
    propagator Ψ t - propagator Φ t =
      kernelIntegral T.density ((1 / 2 : ℝ) • ∑ i, applyAt 1 G.op i K) t := by
  have hμ := T.isSmoothPositiveDensity
  have hB := G.isFieldOperator.isTranspose_transpose hμ
  simp only [propagator, ← mul_sub, ← Finset.sum_sub_distrib, kernelIntegral_smul_left,
    h _ (G.isFieldOperator_transpose.isTestKernel_applyAt 1 _ ht)]
  rw [← FurtherTheory.BV.sum_kernelIntegral_applyAt hμ G.isFieldOperator hB 1 hK ht]

end BVTheory

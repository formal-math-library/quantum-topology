/-
The leading term of the invariant of a Seifert fibred manifold.
-/
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Gauge.AsymptoticExpansion.Proofs.SeifertPieces
import Canon.Lemmas.Gauge.SeifertFlow.Segments

/-!
# Proof of the semiclassical leading term for Seifert fibred manifolds

The manifold has Seifert blocks with three exceptional fibres, on which both sides are computed
and compared.

* `Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration_proved`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The proof of `Gauge.tendsto_wittenValue_sub_semiclassical_of_seifertFibration`.

Route: Freed refers to Jeffrey, Garoufalidis and Rozansky, who find the limit by analysis of the
surgery formula for the invariant: the formula is `WRT.IsWittenValue.eq_starSum`, its limit
`WRT.tendsto_inv_mul_starSum_sub`, and, as a sum over the classes of flat connections,
`WRT.IsWittenValue.tendsto_sub_sum_summand`. There are three exceptional fibres and a non-zero Euler
number by `Manifold3.exists_seifertBlocks_of_finite_gauge_classes`. The irreducible flat connections
are those classes (`Manifold3.SeifertBlocks.IsPresentation.exists_mem_classes`,
`Manifold3.SeifertBlocks.IsPresentation.exists_connection`,
`Manifold3.SeifertBlocks.IsPresentation.gaugeEquivalent`,
`Manifold3.SeifertBlocks.IsPresentation.class_unique`); Chern-Simons values:
`Gauge.exists_int_chernSimons_eq_csValue`; torsion:
`Manifold3.SeifertBlocks.sqrt_eq_amplitude_of_isReidemeisterTorsion`.

Departures: the limit is that of the finite sum
(`QuadraticPhaseSum.tendsto_inv_mul_sum_div_sin_sub`), not of integrals after Poisson summation.
The spectral flow is found modulo four, which is all the phase sees, without index theorems: at
metrics with short fibres it is counted along a chain of configurations of two lines
(`Gauge.SeifertFlow.segmentFlows_of_hasFibreData`), and it does not depend on the metric
(`Manifold3.SeifertBlocks.IsPresentation.flow_modEq_flowValue_of_subsingleton`). -/
theorem tendsto_wittenValue_sub_semiclassical_of_seifertFibration_proved
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hM : Nonempty (Manifold3.SeifertFibration M))
    (hfin : ∃ T : Finset (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
        ∃ B ∈ T, GaugeEquivalent A B)
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hirr : ∃ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.IsIrreducible) :
    (∀ k : ℕ, 1 ≤ k → ∃ z : ℂ, WRT.IsWittenValue (k + 2) M o z) ∧
    (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible →
        (∃ i : ZMod 8, IsSpectralFlow g o A i) ∧
          ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ),
            IsReidemeisterTorsion A B h t) ∧
    ∀ S : Set (Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      (∀ A ∈ S, A.IsFlat ∧ A.IsIrreducible) →
      (∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        A.IsFlat → A.IsIrreducible → ∃! B, B ∈ S ∧ GaugeEquivalent A B) →
      ∀ F : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → WRT.IsWittenValue (k + 2) M o (F k)) →
      ∀ sf : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ZMod 8,
        (∀ A ∈ S, IsSpectralFlow g o A (sf A)) →
      ∀ τ : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℝ,
        (∀ A ∈ S, ∃ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
            (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)),
          IsReidemeisterTorsion A B h (τ A)) →
        Filter.Tendsto
          (fun k : ℕ => F k - 1 / 2 * Complex.exp (-3 * Real.pi * Complex.I / 4) *
            ∑ᶠ A ∈ S,
              Complex.exp (2 * Real.pi * Complex.I * chernSimons o A * (k + 2)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((sf A).val : ℂ) / 4) *
              (Real.sqrt (τ A) : ℂ))
          Filter.atTop (nhds 0) :=
  semiclassical_seifertFibration_of_segmentFlows o g hM hfin hH1 hirr
    fun _ _ _ _ B hβ _ he _ hd _ hA hi hdA =>
      SeifertFlow.segmentFlows_of_hasFibreData B hβ hd hA hdA hi hH1 he

end Gauge

end

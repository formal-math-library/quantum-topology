/-
The leading term for Seifert fibred manifolds from the costs of the segments of the chain.
-/
import Canon.Bridge.Proofs.Gauge.SeifertTorsionValue
import Canon.Bridge.Proofs.Manifold3.SeifertBlocksExistence
import Canon.Gauge.AsymptoticExpansion.Proofs.SeifertBlocksCase
import Canon.Lemmas.Gauge.SeifertFlow.FlowExistsValue
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FlowMetric
import Canon.Lemmas.Gauge.SeifertLeadingTerm.NonDegenerate
import Canon.Lemmas.Gauge.TwistedSignature.FlowExistence
import Canon.Lemmas.Gauge.TwistedSignature.SectionRealisation

/-!
# The leading term for Seifert fibred manifolds

A Seifert fibred manifold with finitely many classes of flat connections and an irreducible one
has Seifert blocks; on these the classification, the Chern-Simons values, the asymptotics of the
invariant, the torsions and the existence of spectral flows are known, and the flow modulo `4`
does not depend on the metric. The flow of one connection of each class at a stretched metric
follows from the costs of the segments of a chain, and so does the statement.

## Main results

* `Gauge.semiclassical_seifertFibration_of_segmentFlows`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Quaternion
open Filter MeasureTheory Gauge.SeifertLeadingTerm
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- **The leading term from the segments of the chain.**  The clauses for a Seifert fibred
manifold hold once on all Seifert blocks the segments of the chain of a flat irreducible
connection of a class cost what they should. -/
theorem semiclassical_seifertFibration_of_segmentFlows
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
      A.IsFlat ∧ A.IsIrreducible)
    (hseg : ∀ (α β a b : Fin 3 → ℤ) (B : Manifold3.SeifertBlocks o α β a b)
      (hβ : ∀ i, 1 ≤ β i), (∀ i, 2 ≤ β i) →
      eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0 →
      ∀ (d : ℕ × (Fin 3 → ℕ)), d ∈ classes (fun i => (β i).toNat) (fun i => -α i) →
      ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      A.IsIrreducible → B.HasFibreData A d →
      SeifertFlow.SegmentFlows B (𝓝[>] (0 : ℝ))
        (fun ε => pairRealisation (SeifertFlow.stretchMetric B hβ ε) o MatrixValues)
        (connectionMatrixForm A) (fun i => d.2 i / 2) d.1) :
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
          Filter.atTop (nhds 0) := by
  obtain ⟨α, β, a, b, ⟨B⟩, hβ, hH⟩ :=
    Manifold3.exists_seifertBlocks_of_finite_gauge_classes (o := o) hM hfin hirr
  have hpos : ∀ i, 0 < β i := fun i => lt_of_lt_of_le two_pos (hβ i)
  obtain ⟨-, x₀, h, x, P⟩ := B.exists_isPresentation hpos
  let _ := (pairCharts g o ℍ[ℝ]).normedAddCommGroup volume
  let _ := (pairCharts g o ℍ[ℝ]).innerProductSpace volume
  exact P.semiclassical_clauses hpos g hH1
    (fun A _ => exists_isSpectralFlow (pairRealisation g o ℍ[ℝ]) A)
    (fun A hA hi d hd hAd B' h' t ht =>
      B.sqrt_eq_amplitude_of_isReidemeisterTorsion hpos hA hi hd hAd B' h' t ht)
    (fun A hA _ d hd hAd i hi =>
      P.flow_modEq_flowValue_of_subsingleton hpos g hH1
        (fun d hd => P.exists_flow_modEq_flowValue (fun i => hpos i) hH1
          (hseg α β a b B _ hβ hH) hd) hA hd hAd hi)
    hH (P.sum_halfTrace_sq_ne hpos hH1)

end Gauge

end

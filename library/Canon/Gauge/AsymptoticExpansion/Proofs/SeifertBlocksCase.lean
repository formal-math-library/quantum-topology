/-
The leading term on a manifold with Seifert blocks of three exceptional fibres.
-/
import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Representative
import Canon.Bridge.Proofs.Gauge.SeifertLeadingTerm.WittenAsymptotic
import Canon.Gauge.AsymptoticExpansion.Proofs.SeifertAssembly
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification

/-!
# The leading term on a manifold with Seifert blocks

For a presentation of the fundamental group by the loops of the blocks the flat irreducible
connections up to gauge are the classes of the surgery data, so the three clauses of the leading
term follow from the spectral flow and the torsion of these connections, a non-zero Euler number and
a triangle condition without equality.

## Main results

* `Manifold3.SeifertBlocks.IsPresentation.semiclassical_clauses`: the three clauses.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Filter Gauge Gauge.SeifertLeadingTerm

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks.IsPresentation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b}
  {x₀ : M} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- The three clauses of the leading term on a manifold with Seifert blocks. -/
theorem semiclassical_clauses (P : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (hex : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → ∃ i : ZMod 8, IsSpectralFlow g o A i)
    (htau : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes
        (fun i => (β i).toNat) (fun i => -α i), B.HasFibreData A d →
      ∀ (B' : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
        (h' : ∀ j, Module.Basis (Fin 0) ℝ (A.twistedCohomology j)) (t : ℝ),
        IsReidemeisterTorsion A B' h' t → Real.sqrt t = amplitude (fun i => (β i).toNat) d)
    (hflow : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat → A.IsIrreducible → ∀ d ∈ classes
        (fun i => (β i).toNat) (fun i => -α i), B.HasFibreData A d →
      ∀ i : ZMod 8, IsSpectralFlow g o A i → (i.val : ℤ) ≡ flowValue
        (fun i => (β i).toNat) (fun i => -α i) d [ZMOD 4])
    (hH : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0)
    (hnd : ∀ (m : ℕ) (v : Fin 3 → ℕ), (∀ i, 0 < v i ∧ v i < (β i).toNat ∧ v i % 2 = m) →
      ∑ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i ^ 2 ≠
        1 + 2 * ∏ i, halfTrace (fun i => (β i).toNat) (fun i => -α i) v i) :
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
  exact Gauge.SeifertLeadingTerm.semiclassical_clauses _ _ o g
    (Rel := fun A d => B.HasFibreData A d) hH1 hex (P.exists_mem_classes hβ)
    (fun d hd => P.exists_connection hβ hd)
    (fun A A' hA hi hA' _ d _ hd hd' => P.gaugeEquivalent hβ hA hi hA' hd hd')
    (fun A A' hA hA' he d hd d' hd' hr hr' => P.class_unique hβ hA hA' he hd hd' hr hr')
    (exists_int_chernSimons_eq_csValue P hβ) htau hflow
    (fun F hF => WRT.IsWittenValue.tendsto_sub_sum_summand B hβ hH hnd hF)

end Manifold3.SeifertBlocks.IsPresentation

end

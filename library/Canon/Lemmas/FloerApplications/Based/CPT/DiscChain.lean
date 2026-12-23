/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain

/-!
# Chains of discs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CPT.DiscChain`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Filter Set Metric Topology
open HeegaardFloer
open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

/-- **Finiteness in index one from chains.**  For a path of nearly symmetric structures at which
the non-constant discs of the `w`-free classes are cut out transversally, a `w`-free class of index
one all whose sequences of discs have chain subsequences has finitely many unparametrised discs. -/
theorem finite_unparametrizedModuli_of_hasChainSubseq {D : BasedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : A.IsPath J)
    (hTR : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
        let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
        (μ ≤ 0 → M = ∅) ∧
        (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
          Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
        (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
        ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
          IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    (hchain : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) →
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  refine CPT.finite_unparametrizedModuli_of_seq_compact hμ (hTR x y φ hfree) fun u hu =>
    (hchain u hu).exists_tendsto_translate D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (fun i => D.w_notMem i) hfree hμ (fun p q ψ v hv l n hn => ?_)
      (fun p hp q hq ψ hψ v hv hne μ hμψ => ?_) he hu
  · obtain ⟨J₀, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
    exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hv
      (by rw [iUnion_union_distrib]; exact D.w_notMem l) hn
  · obtain ⟨μ', hiff, hempty, -⟩ := hTR ⟨p, hp⟩ ⟨q, hq⟩ ψ hψ
    obtain rfl := (hiff μ).1 hμψ
    by_contra hlt
    exact (eq_empty_iff_forall_notMem.1 (hempty (by omega))) v ⟨hv, hne⟩

end FarFloer.Based

/-
The inputs of the ends in index two at a path with transversality.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Proofs.DiagramChains
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction.FiniteBrokenPairs
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsInputs.Basic

/-!
# The ends at a path with transversality

At a path at which the non-constant discs are cut out transversally, non-constant discs have
positive index, index one classes have finitely many discs up to translation, finitely many of
them with bounded multiplicities carry discs, and sequences of discs of one class have chain
subsequences.  So the ends of a class of index two follow from charts of its orbit space and
gluing at the broken pairs.

## Main results

* `FloerAnalysis.GLUA.finite_brokenPairs_of_transversality`: finitely many broken pairs.
* `FloerAnalysis.GLUA.exists_compactification_of_transversality`: the ends from charts and gluing.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GLUA

open GLUB (BrokenPair IsGluable)

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hTR : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
      (μ ≤ 0 → M = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
      (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
        IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))

include hTR in
/-- At a path with transversality a class has finitely many broken pairs of index one. -/
theorem finite_brokenPairs_of_transversality (A : AnalyticData D) (hJ : A.IsPath J)
    (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    Finite (BrokenPair D J φ) :=
  finite_brokenPairs A.toNearlySymmetricData hJ (fun x y M => finite_bounded_classes A hJ x y 1 M)
    (fun _ _ _ hfree hμ => A.finite_unparametrizedModuli_of_transversality hJ
      (fun x y ψ _ => hTR x y ψ) hfree hμ) x z φ

include hTR in
/-- **The ends at a path with transversality.**  A `w`-free class of index two whose orbit space
has charts on the line and all whose broken pairs can be glued has its orbit space as the interior
of a compact one-manifold with boundary in bijection with the broken pairs. -/
theorem exists_compactification_of_transversality (A : AnalyticData D) (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hline : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ b : BrokenPair D J φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z φ
  exact exists_compactification_of_path A hJ (fun x y M => finite_bounded_classes A hJ x y 1 M)
    (fun _ _ _ hfree hμ => A.finite_unparametrizedModuli_of_transversality hJ
      (fun x y ψ _ => hTR x y ψ) hfree hμ)
    (fun _ hp _ hq _ _ _ hu hne _ hμ => one_le_index_of_transversality hTR hp hq hu hne hμ)
    T.isClosedEmbedding.isEmbedding x z φ hfree h2
    (fun u => A.hasChainSubseq hJ T (fun _ => hfree) (fun n => (u n).2) fun n => hB _ (u n).2)
    hline hglue

end FloerAnalysis.GLUA

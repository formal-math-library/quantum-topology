/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.FloerAnalysis.Transversality.Proofs
import Canon.Lemmas.FloerApplications.Based.TR.DiscIndex
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity

/-!
# Transversality for discs, for based diagrams

The results of
`Canon.FloerAnalysis.Transversality.Proofs`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff ENNReal
open HeegaardFloer Metric

namespace FarFloer.Based

open FloerAnalysis

-- The statement's imports find the norm of `ℂ` through `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing

/-- Transversality of the discs of a based diagram for a generic path.

Route: neither the Sard–Smale theorem nor a universal moduli space is used.  The discs are split
into countably many pieces that are compact over the paths; near each disc finitely many
perturbations of the path make the equation onto, and the finite-dimensional theorem of Sard
makes the singular parameters null, so the regular paths of every piece are open and dense. -/
theorem transversality_for_discs (D : BasedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
        ∃ μ : ℤ,
          (∀ ν, IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ ν ↔ ν = μ) ∧
          let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ |
            ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
          (μ ≤ 0 → M = ∅) ∧
          (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
            Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
          (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
          ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
            IsProperMap fun p : ℝ × M =>
              ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hindex : TR.HasDiscIndex A 3 := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  exact TR.holdsForGenericPath_regularDiscs A hp hp' hindex fun J hJ =>
    TR.moduli_of_regular hp hp' hindex (TR.hasSmoothDiscs A) hJ

end FarFloer.Based

/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.FloerAnalysis.CompactnessIndexOne.Proofs
import Canon.Lemmas.FloerApplications.Based.CPT.Proofs.DiagramChains
import Canon.Lemmas.FloerApplications.Based.Transversality.Proofs

/-!
# Finitely many holomorphic disks of index one, for based diagrams

The results of
`Canon.FloerAnalysis.CompactnessIndexOne.Proofs`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FarFloer.Based

open FloerAnalysis

-- The statement finds the ring `ℂ` through `NormedField`: elaborate its type to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing

/-- For every based diagram and data for nearly symmetric almost complex structures on it, a
generic path has finitely many unparametrised holomorphic disks in every `w`-free class of Maslov
index one between any two generators, proved.

Route: the genericity is that of transversality (`transversality_for_discs`): there every
non-constant disc has index at least one and the discs of index one are a line's worth of
translates near each of them. A sequence of discs of the class has a subsequence breaking into
non-constant discs (`AnalyticData.hasChainSubseq`) whose indices add up to one, so there is one,
and the translates converge uniformly. Departures from Gromov compactness as cited by
Ozsváth and Szabó: no bubbles are formed, for discs off a neighbourhood of the basepoints see an
exact Kähler form, which by a logarithmic cut-off leaves no energy in small squares
(`AnalyticData.exists_small_energy_stripForm`), and Hofer's lemma bounds the derivatives
(`exists_deriv_bounds_on_strip`); no spheres, removal of singularities or degree enters. -/
theorem finite_unparametrizedModuli_of_index_one (D : BasedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite := by
  obtain ⟨G, h1, h2, hG⟩ := transversality_for_discs D A
  exact ⟨G, h1, h2, fun J hJ x y φ hfree hμ =>
    A.finite_unparametrizedModuli_of_transversality J.2.1 (fun x y ψ _ => hG J hJ x y ψ)
      hfree hμ⟩

end FarFloer.Based

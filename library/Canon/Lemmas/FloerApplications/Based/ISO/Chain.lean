/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.ALG.HatEquivalence
import Canon.Lemmas.FloerApplications.Based.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.ISO.Chain

/-!
# Composing equivalences for generic paths, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.ISO.Chain`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FarFloer.Based

open FloerAnalysis

/-- **Two generic sets of paths meet**: some path has both of two generic properties. -/
theorem NearlySymmetricData.exists_of_holdsForGenericPath {D : BasedDiagram}
    (A : NearlySymmetricData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) : ∃ J, P J ∧ Q J := by
  obtain ⟨G, -, hG, hGP⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => if i then P else Q) fun i => by cases i <;> assumption
  have hne : (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F}).Nonempty := by
    rw [A.nearlySymmetricPaths_eq]
    exact ⟨_, A.isPath_complexStructurePath⟩
  have := hne.to_subtype
  obtain ⟨J, hJ⟩ := hG.nonempty
  exact ⟨J.1, hGP J hJ true, hGP J hJ false⟩

end FarFloer.Based

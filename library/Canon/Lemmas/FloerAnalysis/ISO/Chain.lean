/-
Equivalences of hat complexes compose along chains of diagrams.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Composing equivalences for generic paths

The nearly symmetric paths for given data form a non-empty Baire space, so two generic sets of
paths meet.  Hence equivalence of hat complexes for generic paths is transitive, provided the
middle diagram is filtered whenever one of the outer ones is.

## Main results

* `FloerAnalysis.NearlySymmetricData.exists_of_holdsForGenericPath`: two generic properties hold
  for some path together.
* `FloerAnalysis.AreHatEquivalentForGenericPaths.comp`: transitivity.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- **Two generic sets of paths meet**: some path has both of two generic properties. -/
theorem NearlySymmetricData.exists_of_holdsForGenericPath {D : PointedDiagram}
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

/-- Equivalence for generic paths is transitive. -/
theorem AreHatEquivalentForGenericPaths.comp {D D' D'' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} {z'' : Finset D''.Surface} {data : AnalyticData D}
    {data' : AnalyticData D'} {data'' : AnalyticData D''}
    (h : AreHatEquivalentForGenericPaths data z data' z')
    (h' : AreHatEquivalentForGenericPaths data' z' data'' z'') :
    AreHatEquivalentForGenericPaths data z data'' z'' :=
  h.trans h' (fun _ _ => data'.toNearlySymmetricData.exists_of_holdsForGenericPath)

end FloerAnalysis

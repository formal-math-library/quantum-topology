/-
Paths of almost complex structures with a generic property.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Some path has a generic property

The nearly symmetric paths of almost complex structures of a diagram are not empty, so a property of
generic paths holds for some path, and two of them hold together for some path.

## Main results

* `FloerAnalysis.Grid.exists_of_holdsForGenericPath`
* `FloerAnalysis.Grid.exists_and_of_holdsForGenericPath`
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Grid

/-- Some path has a property that holds for a generic path. -/
theorem exists_of_holdsForGenericPath {D : PointedDiagram} (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : A.HoldsForGenericPath P) : ∃ J, P J := by
  obtain ⟨t, -, hd, hP⟩ := h
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F}) := ⟨⟨fun _ => K, hK.2, fun _ _ => hK⟩⟩
  obtain ⟨J, hJ⟩ := hd.nonempty
  exact ⟨_, hP J hJ⟩

/-- Two properties that hold for generic paths hold together for some path. -/
theorem exists_and_of_holdsForGenericPath {D : PointedDiagram} (A : NearlySymmetricData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) : ∃ J, P J ∧ Q J := by
  obtain ⟨J, hJ⟩ := exists_of_holdsForGenericPath A
    (A.holdsForGenericPath_forall (P := fun b : Bool => if b then P else Q) fun b => by
      cases b <;> assumption)
  exact ⟨J, by simpa using hJ true, by simpa using hJ false⟩

end FloerAnalysis.Grid

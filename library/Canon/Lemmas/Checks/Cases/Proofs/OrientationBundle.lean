import Canon.Bordism.Higher.CobordismCategory
import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingPair

/-!
# Universal oriented bundles

In every dimension some vector bundle over a CW complex classifies orientations: over the two
points in dimension zero, and over a classifying space of the rotation group above.

## Main results

* `Checks.OrientationBundle.exists_isOrientationBundle`
-/

open Bundle

namespace Checks.OrientationBundle

/-- **In every dimension some bundle over a CW complex classifies orientations.** -/
theorem exists_isOrientationBundle (n : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : Topology.CWComplex (Set.univ : Set X)) (E : X → Type)
      (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin n)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E),
      HigherBord.IsOrientationBundle n E := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨Bool, inferInstance, inferInstance, inferInstance,
      Trivial Bool (EuclideanSpace ℝ (Fin 0)), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, fun _ => ⟨inferInstance, by simp⟩,
      fun h => absurd rfl h⟩
  · obtain ⟨X, P, t, t₂, cw, tP, aP, E, e₁, e₂, e₃, e₄, e₅, e₆, pr, φ, h⟩ :=
      CobordismGeneral.StructureGroup.exists_isClassifyingReduction
        (Matrix.rotationGroup.inclusion n)
    exact ⟨X, t, t₂, cw, E, e₁, e₂, e₃, e₄, e₅, e₆, fun h => absurd h hn, fun _ =>
      ⟨P, tP, aP, pr, φ, h⟩⟩

end Checks.OrientationBundle

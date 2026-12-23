import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.Checks.Cases.Proofs.OrientationBundle
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect

/-!
# A perfect stack with a field theory of surfaces

The hypotheses of the theorem on the surface theory of a perfect stack hold together: `Spec k` is a
perfect derived stack over an affine one, and a universal oriented plane bundle exists.

## Main results

* `Checks.SurfaceTheory.exists_surfaceTheory_case`
-/

universe u

open CategoryTheory Simplicial Bundle DerivedGeometry DerivedGeometry.Prestack

namespace Checks.SurfaceTheory

/-- **Over every commutative ring the hypotheses of the surface theory hold together**, for the
point over the affine prestack of the ring and a universal oriented plane bundle. -/
theorem exists_surfaceTheory_case (k : Type u) [CommRing k] :
    (∃ (B : (animatedAlgebras k) _⦋0⦌) (X : Prestack k) (_ : X ⟶ Spec B),
      IsDerivedStack X.obj ∧ IsPerfectQC X) ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (E : T → Type)
      (_ : ∀ x, NormedAddCommGroup (E x)) (_ : ∀ x, InnerProductSpace ℝ (E x))
      (_ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E))
      (_ : FiberBundle (EuclideanSpace ℝ (Fin 2)) E)
      (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E)
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E),
      HigherBord.IsOrientationBundle 2 E := by
  constructor
  · obtain ⟨B, hB⟩ := animatedAlgebras.exists_isStronglyInitial k
    obtain ⟨f, hf, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (Spec B).property
      (𝟙 (animatedAlgebras k : SSet.{u + 1})) hB (Spec.identityPoint B) (Spec.proj_identityPoint B)
    exact ⟨B, point k, ObjectProperty.homMk (Over.homMk f hf), point.isDerivedStack k,
      DerivedGeometry.FurtherTheory.isPerfectQC_point k⟩
  · obtain ⟨X, t, -, -, E, e₁, e₂, e₃, e₄, e₅, e₆, h⟩ :=
      OrientationBundle.exists_isOrientationBundle 2
    exact ⟨X, t, E, e₁, e₂, e₃, e₄, e₅, e₆, h⟩

end Checks.SurfaceTheory

import Canon.Lemmas.SharedLemmasB.CraneYetterForms
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.StateSumUnique

/-!
# The Crane–Yetter sum over states does not depend on the triangulation

The sum over states with vectors of the fusion spaces of the tetrahedra
(`CraneYetter.IsInvariantValue`) has the values of the state sum with labels on the tetrahedra
(`SharedLemmasB.isInvariantValue_iff_isStateSum`), which are one number for all triangulations of
class `C¹` of a closed oriented 4-manifold.

## Main results

* `Checks.CraneYetterValue.exists_forall_isInvariantValue_iff`
-/

universe w v u

open CategoryTheory TensorCat
open scoped Manifold ContDiff

namespace Checks.CraneYetterValue

/-- All triangulations of class `C¹` of a closed oriented 4-manifold have values of the sum over
states of a premodular category, whatever simple objects, bases and signs are used, and these values
agree. -/
theorem exists_forall_isInvariantValue_iff {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) (W : Type)
    [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    (o : Manifold.Orientation (𝓡 4) W) :
    ∃ z : k, ∀ T : TriangulationB W, T.IsOfClass (𝓡 4) 1 →
      ∀ z' : k, CraneYetter.IsInvariantValue k θ W o T z' ↔ z' = z := by
  obtain ⟨-, z, hz⟩ := HandleCalculus.Inclusion.exists_forall_isStateSum_iff θ hC W o
  exact ⟨z, fun T hT z' => SharedLemmasB.isInvariantValue_iff_isStateSum.trans (hz T hT z')⟩

end Checks.CraneYetterValue

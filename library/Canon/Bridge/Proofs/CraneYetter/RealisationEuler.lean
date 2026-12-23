/-
The Euler characteristic of a triangulated four-manifold.
-/
import Canon.Bridge.Proofs.CraneYetter.Manifold
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The Euler characteristic of a triangulated four-manifold

It is that of the realisation of the combinatorial manifold of the triangulation.

## Main results

* `CraneYetter.Bridge.eulerCharacteristic_combinatorialFourManifold`
-/

namespace CraneYetter.Bridge

/-- The realisation of the combinatorial manifold of a triangulation has the Euler characteristic
of the triangulated space. -/
theorem eulerCharacteristic_combinatorialFourManifold {X : Type} [TopologicalSpace X]
    {T : TriangulationB X} (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (oT : T.Orientation 4) :
    Canon.eulerCharacteristic (Canon.geometricRealization
      (combinatorialFourManifold T hT oT).toAbstractSimplicialComplex) =
      AlgebraicTopology.eulerCharacteristic X := by
  rw [← AlgebraicTopology.eulerCharacteristic_eq_other]
  exact AlgebraicTopology.eulerCharacteristic_congr T.toHomeomorph

end CraneYetter.Bridge

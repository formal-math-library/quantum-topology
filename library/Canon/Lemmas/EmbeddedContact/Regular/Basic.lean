/-
Regular almost complex structures on the symplectisation of a contact three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic

/-!
# Regular structures

For a generic compatible structure the holomorphic curves that are not cylinders over closed orbits
have positive index, and those of index one are cut out transversally.  Then a current of embedded
contact index one consists of one embedded curve of index one and of cylinders over closed orbits.

## Main definitions

* `EmbeddedContact.IsRegularStructure α J`
-/

open FarFloer.Taubes
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The compatible structure `J` is *regular*: curves that are not cylinders over closed orbits have
positive index, and the normal operator of an immersed one of index one is onto. -/
structure IsRegularStructure : Prop where
  isCompatibleStructure : IsCompatibleStructure α J
  one_le (u : Parametrisation M) : u.IsCurve α J → ¬ IsOrbitCylinder α u →
    ∀ n, HasCurveIndex α J u n → 1 ≤ n
  exists_normalOperator_eq (u : Parametrisation M) : u.IsCurve α J → ¬ IsOrbitCylinder α u →
    (∀ z ∈ u.interior, Function.Injective (curveDeriv u z)) → HasCurveIndex α J u 1 →
      ∀ g ∈ normalTargets α J fun _ : Unit => u, ∃ ξ ∈ normalSections α J fun _ : Unit => u,
        normalOperator α J (fun _ : Unit => u) 0 ξ = g

end EmbeddedContact

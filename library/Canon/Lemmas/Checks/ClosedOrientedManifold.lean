/-
The objects of the oriented bordism category are the closed oriented smooth manifolds.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.SmallOrientedModel
import Mathlib.Geometry.Manifold.Metrizable

/-!
# The objects of the oriented bordism category

The source takes all closed oriented manifolds of a fixed dimension as objects.  The type
`BordismB.ClosedOrientedManifold m` holds them in the lowest universe and does not mention
countability.  Neither changes the notion.

## Main results

* `Checks.secondCountableTopology_carrier`: an object is second countable.
* `Checks.exists_closedOrientedManifold_iff`: an oriented smooth manifold without boundary, in
  whatever universe, is the image of an object under an orientation-preserving diffeomorphism
  exactly when it is compact, Hausdorff and second countable.
-/

open scoped Manifold ContDiff

namespace Checks

open BordismB

universe u

variable {m : ℕ}

/-- The space of a closed oriented manifold is second countable: finitely many charts cover
it. -/
theorem secondCountableTopology_carrier (M : ClosedOrientedManifold m) :
    SecondCountableTopology M.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin m)) M.carrier

/-- An oriented smooth `m`-manifold without boundary, in whatever universe, is the image of an
object of the bordism category under an orientation-preserving diffeomorphism if and only if it
is compact, Hausdorff and second countable, that is, a closed manifold. -/
theorem exists_closedOrientedManifold_iff {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]
    (o : Manifold.Orientation (𝓡 m) X) :
    (∃ (M : ClosedOrientedManifold m) (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ X),
      M.orientation.Preserves o φ) ↔
      CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X := by
  constructor
  · rintro ⟨M, φ, -⟩
    have := secondCountableTopology_carrier M
    exact ⟨φ.toHomeomorph.compactSpace, φ.toHomeomorph.t2Space,
      φ.symm.toHomeomorph.secondCountableTopology⟩
  · rintro ⟨_, _, _⟩
    obtain ⟨N, _, _, _, oN, φ, h⟩ := Manifold.exists_type_zero_diffeomorph o
    have : CompactSpace N := φ.symm.toHomeomorph.compactSpace
    have : T2Space N := φ.symm.toHomeomorph.t2Space
    exact ⟨⟨N, oN⟩, φ, h⟩

end Checks

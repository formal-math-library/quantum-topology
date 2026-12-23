import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Structured
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Circles as objects of bordisms of surfaces

An object of the surfaces cut along one direction is a circle when the closed curve that it
carries over the midpoint of its interval is a circle.

## Main definitions

* `HigherBord.IsCircleObject p`: the object `p` of structured surfaces is a circle.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

namespace HigherBord

variable {T : Type} [TopologicalSpace T] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : T → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- An object `p` of the bordisms of `(T, E)`-structured surfaces cut along one direction is a
*circle*: a closed curve diffeomorphic to the circle is embedded as the fibre of its surface over
the midpoint of its interval.

See more: ben-zvi-francis-nadler-integral-transforms p.43
See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: the structure and the embedding are arbitrary; the curve is read off the underlying embedded surface as for unstructured bordisms. -/
def IsCircleObject
    (p : NUpleSimplicialSpace.Obj ((PBordStrGamma F E (1 + 1) (0 + 1)).obj (1 : ℕ))) : Prop :=
  ∃ (C : Unoriented.BordismB.ClosedManifold 1) (j : C.carrier → TotalInf (1 + 0) 0),
    Nonempty (C.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) ∧
      PBordGamma.IsEmbeddedClosedManifold
        ((((PBordStrGamma.forget (F := F) (E := E) (1 + 1) (0 + 1)).app (1 : ℕ)).app _).app
          (op ⦋0⦌) p) C j

end HigherBord

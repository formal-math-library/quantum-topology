import Canon.Bordism.Higher.BoxBordism
import Canon.Bordism.Higher.TangentSpace
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Basic

/-!
# Bordisms embedded in a box with a tangential structure

Let `E` be a real vector bundle over a space `X`.  An `(X, E)`-structure on a manifold `M` is a
continuous map `f` from `M` to `X` together with an isomorphism of vector bundles from the
tangent bundle of `M` to the pullback of `E` along `f`.  Following Calaque and Scheimbauer, an
element of a level of the space of embedded bordisms with an `(X, E)`-structure is an element
`(M, I)` of that level of the space of embedded bordisms, see `Canon.Bordism.Higher.BoxBordism`,
with an `(X, E)`-structure on `M`.  Here `M` is a submanifold of `ℝ^r × ℝ^d`, and its tangent
spaces are the subspaces of `ℝ^r × ℝ^d` of `Canon.Bordism.Higher.TangentSpace`.

## Main definitions

* `HigherBord.IsStructuredBoxBordism F E r n I M f triv`: the tuple `(M, f, triv, I)` is an
  element of the level `(k_1, …, k_d)` of the space of `n`-dimensional bordisms embedded in
  `ℝ^r × ℝ^d` with an `(X, E)`-structure.
-/

namespace HigherBord

open Bundle

/-- The tuple `(M, f, triv, I)` is an element of the level `(k_1, …, k_d)` of the space of
`n`-dimensional bordisms embedded in `V × ℝ^d`, `V = ℝ^r`, with an `(X, E)`-structure, for a
topological space `X` and a real vector bundle `E` over `X` with fibre `F`.  Here `I` lists the
end points of the intervals in each box direction, `M` is a subset of `V × ℝ^d`, `f` is a map
from `M` to `X`, and `triv y` is, for each point `y` of `M`, a linear isomorphism from the
tangent space of `M` at `y` onto the fibre of `E` over `f y`.  The conditions are:

* without `f` and `triv`, the pair `(M, I)` is an element of the level `(k_1, …, k_d)` of the
  space of `n`-dimensional bordisms embedded in `V × ℝ^d`;
* `f` is continuous;
* `triv` is an isomorphism of vector bundles from the tangent bundle of `M` to the pullback of
  `E` along `f`: the map `(y, v) ↦ (y, triv y v)` from the space of the pairs of a point `y` of
  `M` and a vector `v` tangent to `M` at `y` to the total space of the pullback is a
  homeomorphism.

See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: calaque-scheimbauer-infinity-n-cobordisms p.68
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: stated for d box directions and manifolds of dimension n, the source has d = n; E is a vector bundle in Mathlib's sense with model fibre a normed space F, which a non-empty M forces to have dimension n (the source's E has rank n); the tangent bundle of M is the subspace of M × (ℝ^r × ℝ^d) of the pairs (y, v) with v tangent to M at y; the pullback of E is Mathlib's Bundle.Pullback. -/
def IsStructuredBoxBordism {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (r n : ℕ) {d : ℕ} {k : Fin d → ℕ}
    (I : ∀ i : Fin d, (Fin (k i + 1) → ℝ) × (Fin (k i + 1) → ℝ))
    (M : Set ((Fin r → ℝ) × (Fin d → ℝ))) (f : M → X)
    (triv : ∀ y : M, tangentSpace M (y : (Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] E (f y)) : Prop :=
  IsBoxBordism r n I M ∧ Continuous f ∧
    IsHomeomorph fun p : {p : M × ((Fin r → ℝ) × (Fin d → ℝ)) //
        p.2 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin d → ℝ))} =>
      (TotalSpace.mk' F p.1.1 (triv p.1.1 ⟨p.1.2, p.2⟩) : TotalSpace F (Bundle.Pullback f E))

end HigherBord

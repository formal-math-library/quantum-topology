import Canon.Bordism.Higher.Structured
import Canon.HigherCat.SymmMonoidalFunctor

/-!
# Field theories on bordisms with a tangential structure

A tangential structure for manifolds of dimension at most `n` is a space `X` with a map to the
classifying space of `O(n)`, that is, with a real vector bundle `E` of rank `n`.  A manifold
of dimension `k ≤ n` has an `(X, E)`-structure when it comes with a map to `X` and an
isomorphism of its tangent bundle, stabilised by a trivial bundle of rank `n - k`, with the
pullback of `E`: orientations, spin structures and `n`-framings are the cases of the universal
bundles over the classifying spaces of `SO(n)` and `Spin(n)` and of the bundle `ℝ^n` over a
point.  The bordisms with such a structure form a symmetric monoidal `(∞, n)`-category under
disjoint union, and a fully extended (local) topological field theory on them with values in a
symmetric monoidal `(∞, n)`-category `C` is a symmetric monoidal functor from it to `C`.

Here a symmetric monoidal `(∞, n)`-category is a functor from Segal's category `Γ` to `n`-uple
simplicial spaces, and the bordisms with an `(X, E)`-structure are the `Γ`-object
`HigherBord.PBordStrGamma` of `n`-dimensional bordisms with an `(X, E)`-structure embedded in
`ℝ^∞ × ℝ^n`.

## Main definitions

* `HigherBord.StructuredFieldTheory n E C`: the fully extended field theories on bordisms with
  an `(X, E)`-structure with values in `C`.
* `HigherBord.StructuredFieldTheory.value Z K p`: the value of a field theory at a structured
  bordism.
-/

open CategoryTheory Bundle

namespace HigherBord

open HigherCat Simplicial Opposite

/-- The fully extended (local) topological field theories on bordisms with a tangential
structure, with values in `C`.  The tangential structure is a topological space `X` with a real
vector bundle `E` of rank `n`, with model fibre `ℝ^n`: in the source, a map from `X` to the
classifying space of `O(n)`, which classifies such a bundle.  A manifold of dimension at most
`n` has an `(X, E)`-structure when it comes with a continuous map to `X` and an isomorphism of
its tangent bundle, stabilised to rank `n`, with the pullback of `E`; when `X` is a point these
are the `n`-framings.  The target `C` is a functor from Segal's category `Γ` to `n`-uple
simplicial spaces, such as a symmetric monoidal `(∞, n)`-category.

Such a field theory is a symmetric monoidal functor to `C` from the bordisms with an
`(X, E)`-structure, the `Γ`-object of `n`-dimensional bordisms with an `(X, E)`-structure
embedded in `ℝ^∞ × ℝ^n`, whose symmetric monoidal structure is disjoint union: a homotopy
coherent map of `Γ`-objects, which assigns to every structured bordism a cell of `C` of the
same multi-index, to a disjoint union the product of the values and to the empty bordism the
unit.

See more: dsps-dualizable-tensor-categories p.91
See more: calaque-scheimbauer-infinity-n-cobordisms p.73
See more: dsps-dualizable-tensor-categories p.91
See more: calaque-scheimbauer-infinity-n-cobordisms p.73
Convention: ξ enters as the rank-n bundle E on X that it classifies (Calaque–Scheimbauer, 10.3), the homotopy as an isomorphism from the stabilised tangent bundle to the pullback of E; Bord is PBordStrGamma n n, uncompleted, whose functors to a complete C are those of its completion; C any functor from Γ. -/
def StructuredFieldTheory (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : Type :=
  SymmMonoidalFunctor (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C

/-- The value of the field theory `Z` on bordisms with an `(X, E)`-structure, with values in
`C`, at a structured bordism `p`, a cell of a multi-index `K` of the bordism category: a cell
of `C` of the same multi-index. -/
noncomputable def StructuredFieldTheory.value {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (Z : StructuredFieldTheory n E C)
    (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (((C.obj (1 : ℕ)).obj K) _⦋0⦌) :=
  (symmMonoidalFun.evalAt C K p).app (op ⦋0⦌) Z

end HigherBord

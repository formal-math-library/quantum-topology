import Canon.Bordism.Higher.Structured
import Canon.HigherCat.Looping
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Closed manifolds as morphisms of bordisms

Bordisms of dimension `n` may be cut along any number of directions.  A 1-morphism is a manifold
over two intervals in the first direction and one interval in each of the others.  It is a closed
manifold, as an endomorphism of the empty manifold, when both of its ends in the first direction
are empty.

## Main definitions

* `HigherBord.PBordStrGamma.Morphism n F E m`: the 1-morphisms of the `n`-dimensional bordisms cut
  along `m + 1` directions.
* `HigherBord.PBordStrGamma.IsClosedMorphism p`: the morphism `p` has empty source and target.
* `HigherBord.PBordStrGamma.morphismSpace p`: the space of the manifold of `p`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat

namespace HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

variable (n F E) in
/-- The 1-morphisms of the `n`-dimensional bordisms with an `(X, E)`-structure that are cut along
`d = m + 1` directions: the vertices of the level `(1, 0, …, 0)` of the `d`-fold Segal space of
embedded bordisms.  Each of them is an embedded manifold with its structure over two intervals in
the first direction, in which 1-morphisms are composed, and over one interval in each of the `m`
other directions.

For `d = n` these are the 1-morphisms of the `(∞, n)`-category of bordisms.  For `d = 1`, which is
meant when `m` is left out, they are those of the `(∞, 1)`-category, the `n`-dimensional bordisms
between closed `(n - 1)`-manifolds.

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
See more: calaque-scheimbauer-infinity-n-cobordisms p.13; calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: morphisms are points, not classes of points, and are embedded bordisms: elements of the level (1, 0, …, 0), as on p.13, with (X, E)-structures as on p.70; those of p.67, where m = 0, are their path components. The number m + 1 of directions is free, as d on p.46, not tied to n; m = 0 if left out. -/
abbrev PBordStrGamma.Morphism (m : ℕ := 0) : Type :=
  ((((PBordStrGamma F E n (m + 1)).obj (1 : ℕ)).obj
    (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex m))))) _⦋0⦌

variable {m : ℕ}

/-- A 1-morphism `p` of `n`-dimensional structured bordisms cut along `m + 1` directions is a
*closed manifold* regarded as an endomorphism of the empty manifold: in the first direction every
point of its manifold lies strictly after the first interval and strictly before the last one, so
that both its source and its target are empty.  For `m = 0` the manifold of `p` is then a closed
`n`-manifold; in general it is a closed `(n - m)`-manifold over each point of the other directions.

See more: ben-zvi-francis-nadler-integral-transforms p.43
See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: morphisms are vertices of the level (1, 0, …, 0), for any number m + 1 of directions; the source's closed surfaces are the case n = 2, m = 0; compactness is not asked again, whatever m is: for m = 0 it follows from properness over the intervals. -/
def PBordStrGamma.IsClosedMorphism (p : PBordStrGamma.Morphism n F E m) : Prop :=
  ∀ y ∈ GraphInf.support F E (p.1.2 0),
    (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
      y.2.1 0 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)

/-- The topological space of the manifold `M` of a 1-morphism `(M, f, triv, I)` of structured
bordisms, the subspace of `ℝ^∞ × ℝ^(m + 1)` of its points.

See more: calaque-scheimbauer-infinity-n-cobordisms p.67
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: the manifold of a vertex is read off the graph of its structure; the topology is the subspace topology. It is all of the embedded manifold M of the tuple, also over the two end intervals; for m = 0 and a closed morphism this is the closed manifold. -/
def PBordStrGamma.morphismSpace (p : PBordStrGamma.Morphism n F E m) : TopCat.{0} :=
  TopCat.of (GraphInf.support F E (p.1.2 0))

end HigherBord

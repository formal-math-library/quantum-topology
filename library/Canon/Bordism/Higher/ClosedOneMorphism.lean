/-
Closed manifolds as 1-morphisms of once-extended structured bordism categories.
-/
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.Structured
import Canon.HigherCat.InvertibleTheory
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed manifolds as 1-morphisms of once-extended structured bordisms

The once-extended category of `(k + 1)`-dimensional bordisms with an `(X, E)`-structure is cut
along two directions.  A closed `k`-manifold with a structure on its tangent bundle stabilised
once is a 1-morphism of it from the empty manifold to itself: a vertex of the level `(1, 0)`
whose manifold is empty over the two intervals of the first direction and is the closed manifold
over the midpoint of the interval of the second.

## Main definitions

* `HigherBord.PBordStrGamma.IsClosedOneMorphism p M`: the 1-morphism `p` is the closed manifold
  `M`, with the structure of `p`, regarded as an endomorphism of the empty manifold.
* `HigherBord.PBordStrGamma.HasInvertibleTorusValues Z`: the once-extended field theory `Z` has
  an invertible value at the torus of dimension `k`, with every structure.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff

namespace HigherBord

variable {k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The 1-morphism `p` of the bordisms of dimension `1 + k` with an `(X, E)`-structure, cut along
two directions, is the closed `k`-manifold `M` regarded as a 1-morphism from the empty manifold
to itself: some embedding identifies `M` with the part of the manifold of `p` over the midpoint
of its interval in the second direction, and in the first direction every point of the manifold
of `p` lies strictly between its two intervals, so that source and target are empty.  The
structure that `p` carries restricts to one on `M` stabilised by one trivial line.

See more: schommer-pries-invertible-tft p.6
See more: calaque-scheimbauer-infinity-n-cobordisms p.67
Convention: 1-morphisms are vertices of the level (1, 0), composed in the first direction; the source's compact (d−1)-manifold, d = 1 + k, is compared up to diffeomorphism with the fibre over the midpoint of the interval in the second direction, on which the manifold of p is submersive. -/
def PBordStrGamma.IsClosedOneMorphism
    (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k) : Prop :=
  (∃ j : M.carrier → TotalInf (1 + 1) 0,
      PBordGamma.IsEmbeddedClosedManifold
        ((((PBordStrGamma.forget (F := F) (E := E) (1 + k) (1 + 1)).app (1 : ℕ)).app _).app
          (op ⦋0⦌) p) M j) ∧
    ∀ y ∈ GraphInf.support F E (p.1.2 0),
      (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
        y.2.1 0 < (p.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)

/-- The once-extended field theory `Z`, a symmetric monoidal functor on the bordisms of dimension
`1 + k` with an `(X, E)`-structure cut along two directions, has **invertible values at the
tori**: at every 1-morphism of the bordisms that is the torus `(S¹)^k`, up to diffeomorphism, with
some structure, regarded as an endomorphism of the empty manifold, the value of `Z` is an
invertible 1-morphism, that is one with an inverse up to invertible 2-morphisms.  All structures
on the torus are taken, so that every component of `X` is seen; the value at a single structure
would not see the components of a disconnected `X`.

See more: schommer-pries-invertible-tft p.8
Convention: p. 8 names no structure; every (X, ξ)-structure on T^(d−1) is asked, as the results do and disconnected X needs, where the detection paper asks only x_*θ₁ × θ_Lie per component, a weaker condition; category number n = 2 only, the page allowing n ≥ 2; k = d − 1 is any number. -/
def PBordStrGamma.HasInvertibleTorusValues {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    (Z : (symmMonoidalFun (PBordStrGamma F E (1 + k) (1 + 1)) C).Obj) : Prop :=
  ∀ (p : ((((PBordStrGamma F E (1 + k) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌)
    (M : Unoriented.BordismB.ClosedManifold k),
    Nonempty (M.carrier ≃ₘ⟮𝓡 k, ModelWithCorners.pi fun _ : Fin k => 𝓡 1⟯ (Fin k → Circle)) →
    PBordStrGamma.IsClosedOneMorphism p M →
      IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt C _ p).app (op ⦋0⦌) Z)

end HigherBord

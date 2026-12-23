import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spaces with the homology of a point or of a sphere

Two predicates on a topological space `X`, for a commutative coefficient ring `R`, both phrased
with Mathlib's singular homology `AlgebraicTopology.singularHomologyFunctor`:

* `AlgebraicTopology.HasHomologyOfPoint R X`: `X` is `R`-acyclic, that is, `H_n(X; R)` is
  isomorphic to `H_n(pt; R)` for every `n`.  A compact manifold with boundary that satisfies this
  for `R = ℤ` is an integral homology ball.
* `AlgebraicTopology.HasHomologyOfSphere R d X`: `H_n(X; R)` is isomorphic to `H_n(S^d; R)` for
  every `n`.  A closed `d`-manifold that satisfies this is an `R`-homology `d`-sphere: an integral
  homology sphere for `R = ℤ`, a rational homology sphere for `R = ℚ`.

Both are conditions on the homology alone and make sense for every topological space; the
manifold hypotheses of the sources are separate and belong to the statements that use them.
-/

universe u v

namespace AlgebraicTopology

/-- The `n`-th singular homology `H_n(X; R)` of a topological space `X` with coefficients in a
commutative ring `R`, as an `R`-module: Mathlib's singular homology functor of the category of
`R`-modules, evaluated at the module `R` (lifted to the universe of `X`) and at the space `X`. -/
noncomputable def singularHomology (R : Type v) [CommRing R] (n : ℕ) (X : Type u)
    [TopologicalSpace X] : ModuleCat.{max u v} R :=
  ((singularHomologyFunctor (ModuleCat.{max u v} R) n).obj (ModuleCat.of R (ULift.{u} R))).obj
    (TopCat.of X)

/-- A topological space `X` **has the `R`-homology of a point** (is `R`-acyclic) when, in every
degree `n`, its singular homology `H_n(X; R)` is isomorphic as an `R`-module to that of the
one-point space.  Concretely `H_0(X; R) ≅ R` and `H_n(X; R) = 0` for `n > 0`.

An integral homology `n`-ball is a compact `n`-manifold with boundary that has the `ℤ`-homology
of a point; the closed unit ball is the model.

See more: fnop-foundations-four-manifolds p.123
Convention: a predicate on arbitrary spaces; a homology ball is a compact manifold with boundary satisfying it, the manifold hypotheses being stated separately. -/
def HasHomologyOfPoint (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, Nonempty (singularHomology R n X ≃ₗ[R] singularHomology R n Unit)

/-- A topological space `X` **has the `R`-homology of the `d`-sphere** when, in every degree `n`,
its singular homology `H_n(X; R)` is isomorphic as an `R`-module to that of the unit sphere
`S^d` of Euclidean space `ℝ^(d+1)`.

An `R`-homology `d`-sphere is a closed `d`-manifold with this property; for `R = ℤ` and `d = 3`
these are the integral homology `3`-spheres, for `R = ℚ` the rational ones.

See more: beke-hayden-tour-dimension-four p.14; habiro-le-unified-simple-lie p.5
Convention: a predicate on arbitrary spaces and for every `d`; the sources' standing hypothesis that `X` is a closed (oriented) `3`-manifold is stated separately. -/
def HasHomologyOfSphere (R : Type v) [CommRing R] (d : ℕ) (X : Type u) [TopologicalSpace X] :
    Prop :=
  ∀ n : ℕ, Nonempty (singularHomology R n X ≃ₗ[R]
    singularHomology R n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))

end AlgebraicTopology

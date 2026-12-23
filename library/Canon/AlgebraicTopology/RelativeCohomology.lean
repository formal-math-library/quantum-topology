import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Relative singular cohomology

For a topological space `X`, a subset `S` of `X` and a module `A` over a commutative ring `R`,
the relative singular cochains of the pair `(X, S)` are the singular cochains of `X` that vanish
on every singular simplex of the subspace `S`: the kernel of the restriction of cochains to `S`,
which is `Hom_R (S_n(X; R) / S_n(S; R), A)`.  They are preserved by the coboundary, and the
relative cohomology of the pair is the cohomology of this subcomplex.

## Main definitions

* `AlgebraicTopology.relativeCochains R X A S n`: the submodule of relative `n`-cochains.
* `AlgebraicTopology.relativeCocycles R X A S n`: the relative cochains that are cocycles.
* `AlgebraicTopology.relativeCoboundaries R X A S n`: the coboundaries of relative cochains.
* `AlgebraicTopology.relativeCohomology R X A S n`: the `R`-module `H^n(X, S; A)`.
-/

universe u v w

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The relative singular `n`-cochains of the pair `(X, S)` with coefficients in `A`: the
singular cochains of `X` whose restriction to the subspace `S` is zero, that is, the cochains
that vanish on every singular simplex of `X` lying in `S`. -/
noncomputable def relativeCochains (S : Set X) (n : ℕ) : Submodule R (singularCochain X A n) :=
  LinearMap.ker (singularCochainMap R A n ((ContinuousMap.id X).restrict S))

/-- The relative singular `n`-cocycles of the pair `(X, S)`: the relative cochains killed by the
coboundary. -/
noncomputable def relativeCocycles (S : Set X) (n : ℕ) : Submodule R (singularCochain X A n) :=
  relativeCochains R X A S n ⊓ singularCocyclesB R X A n

/-- The relative singular `n`-coboundaries of the pair `(X, S)`: the coboundaries of the relative
`(n - 1)`-cochains; in degree `0` only the zero cochain. -/
noncomputable def relativeCoboundaries (S : Set X) (n : ℕ) :
    Submodule R (singularCochain X A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => (relativeCochains R X A S m).map (singularCoboundary R X A m)

/-- The `n`-th **relative singular cohomology** `H^n(X, S; A)` of a topological space `X` modulo
a subset `S`, with coefficients in a module `A` over a commutative ring `R`, as an `R`-module:
the relative `n`-cocycles modulo the relative `n`-coboundaries.  A relative cochain is a singular
cochain of `X` that vanishes on the singular simplices lying in `S`; these cochains are the
`R`-linear maps from the quotient `S_n(X; R) / S_n(S; R)` of singular chains to `A`, and they form
a subcomplex of the singular cochains of `X`.  For `S` empty this is the singular cohomology of
`X`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.29.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §73.4, Definition; Anschütz, Lecture notes on
étale cohomology, Definition 2.14 -/
noncomputable abbrev relativeCohomology (S : Set X) (n : ℕ) : Type (max u v) :=
  relativeCocycles R X A S n ⧸
    (relativeCoboundaries R X A S n).submoduleOf (relativeCocycles R X A S n)

end AlgebraicTopology

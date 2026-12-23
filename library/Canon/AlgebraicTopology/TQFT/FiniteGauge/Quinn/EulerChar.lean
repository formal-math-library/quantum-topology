import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# The relative Euler characteristic

The Euler characteristic of a space is the alternating sum of the dimensions of its rational
singular homology groups. The relative Euler characteristic of a pair `(Σ, Y)`, such as a
two-dimensional bordism `Σ` and its source `Y`, is the integer `e(Σ, Y) = χ(Σ) - χ(Y)`.

## Main definitions

* `AlgebraicTopology.eulerChar X`: the Euler characteristic of the space `X`.
* `AlgebraicTopology.relativeEulerChar Y`: the relative Euler characteristic of a space and its
  subspace `Y`.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

/-- The Euler characteristic `χ(X)` of a topological space `X`: the alternating sum
`∑ (-1)^k dim H_k(X; ℚ)` of the dimensions of its rational singular homology groups.

Convention: every space is allowed. Outside the source's domain (spaces with finitely many nonzero homology groups, each of finite rank, such as compact manifolds) a default is taken: a group of infinite dimension counts as `0`, and the sum is `0` when infinitely many terms are not zero. -/
def eulerChar (X : Type u) [TopologicalSpace X] : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ) fun k =>
    ((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj
      (TopCat.of X)

/-- The relative Euler characteristic `e(Σ, Y) = χ(Σ) - χ(Y)` of a space `Σ` and a subspace
`Y` of it, such as a two-dimensional bordism and its source: the Euler characteristic of `Σ`
with the Euler characteristic of `Y` subtracted from it.

See more: schommer-pries-invertible-tft p.10
Convention: every space and every subset of it are allowed; the Euler characteristic is that of rational singular homology, read as `0` where a homology group has infinite dimension or infinitely many of them are not zero, which does not happen for a compact bordism and its source. -/
def relativeEulerChar {X : Type u} [TopologicalSpace X] (Y : Set X) : ℤ :=
  eulerChar X - eulerChar Y

end AlgebraicTopology

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Betti numbers of topological spaces

The `n`-th Betti number `β_n(X)` of a topological space `X` is the rank of its `n`-th singular
homology group with integer coefficients, a cardinal.  Singular homology is Mathlib's
`AlgebraicTopology.singularHomologyFunctor`, taken in the category of `ℤ`-modules.

## Main definition

* `AlgebraicTopology.bettiNumber n X`: the cardinal `β_n(X)`.
-/

universe u

namespace AlgebraicTopology

/-- The `n`-th **Betti number** `β_n(X)` of a topological space `X`: the rank of the abelian
group `H_n(X; ℤ)`, the `n`-th singular homology of `X` with integer coefficients.  The rank of
an abelian group `G` is the dimension of the rational vector space `ℚ ⊗ G`, so torsion does
not count.  It is a cardinal, finite or infinite; `Cardinal.toNat` turns it into a natural
number where it is finite.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.62.
See more: Friedl, Algebraic Topology I–VI, Ch. 57, p. 1422, item (2); also Ch. 55, p. 1367; Poonen,
Lectures on rational points on curves -/
noncomputable def bettiNumber (n : ℕ) (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  Module.rank ℚ (TensorProduct ℤ ℚ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))

end AlgebraicTopology

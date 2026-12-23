/-
Sums and tensor products of field theories of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.ConnectedValues

/-!
# Sums and products of field theories of dimension `0|1`

Field theories of dimension `0|1` over a manifold can be added, if they have the same degree, and
multiplied.  On a connected family the value of the sum is the sum of the values, and that of the
product is their product.

## Main definitions

* `FurtherTheorems.StolzTeichner.sum Φ Ψ`: the sum of two theories of one degree.
* `FurtherTheorems.StolzTeichner.tensorProduct Φ Ψ`: the tensor product of two theories.
-/

open Supermanifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheorems.StolzTeichner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {m n : ℤ}

/-- The **sum** of two field theories `Φ` and `Ψ` of degree `n` over `X`: the theory of degree `n`
whose value on a connected family is the sum of the values of `Φ` and `Ψ`.  As every theory does, it
takes a family with several components to the product, in order, of its values on them.

See more: standard textbooks
Convention: a theory is determined by its values on connected families up to a unique isomorphism, and one with these values is chosen. -/
def sum (Φ Ψ : EuclideanFieldTheory n I X) : EuclideanFieldTheory n I X :=
  (Φ.exists_onPath_eq_add Ψ : ∃ Θ : EuclideanFieldTheory n I X,
    ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P + Ψ.onPath P).choose

/-- The **tensor product** of field theories of degrees `m` and `n` over `X`, a theory of degree
`m + n`.  Its value on a connected family is the product of the two values.  On a family with
several components the product of the values has a sign, because the lines of the two twists on the
components are moved past one another.

See more: stolz-teichner-supersymmetric-field-theories p.53
See more: stolz-teichner-supersymmetric-field-theories p.10
Convention: the factor of degree `m` comes first, and on `k` components the sign is `(-1) ^ (m n k (k - 1) / 2)`; the theory is determined by its values on connected families up to a unique isomorphism, and one with these values is chosen. -/
def tensorProduct (Φ : EuclideanFieldTheory m I X) (Ψ : EuclideanFieldTheory n I X) :
    EuclideanFieldTheory (m + n) I X :=
  (Φ.exists_onPath_eq_mul Ψ : ∃ Θ : EuclideanFieldTheory (m + n) I X,
    ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P * Ψ.onPath P).choose

end FurtherTheorems.StolzTeichner

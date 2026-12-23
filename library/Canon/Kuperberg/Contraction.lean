/-
Kuperberg's tensor contraction attached to a Heegaard diagram and a Hopf algebra.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Kuperberg's contraction for a Heegaard diagram

A Heegaard diagram consists of lower circles and upper circles on a surface, meeting in finitely
many crossings. Once the circles are oriented and carry base points, the diagram is recorded by
a *code*: a finite type `X` of crossings, for every lower circle the list of the crossings on
it, the same for every upper circle, and a sign `ε x = ±1` for every crossing `x`.

Let `H` be a Hopf algebra over `k` with a finite basis `b`. Kuperberg's rule turns a code into a
scalar, once every lower circle is given a vector of `H`, every upper circle a linear form on
`H` and every crossing a linear endomorphism of `H`:

* a lower circle with vector `v` and crossings `x₁, …, xₙ` becomes the `n`-fold coproduct of
  `v`, one tensor factor for each crossing, in order;
* an upper circle with form `φ` and crossings `y₁, …, yₘ` becomes the form `φ (h₁ * ⋯ * hₘ)`
  of `m` vectors, one for each crossing, in order;
* every crossing becomes its endomorphism;
* all these tensors are contracted along the crossings.

## Main definitions

* `Kuperberg.circleWeight φ circles m`: the product over the circles of the form of each circle
  applied to the ordered product of the elements `m x` along it.
* `Kuperberg.contraction b lower upper f`: the contraction, written in the basis `b`.

Both serve `Kuperberg.IsValue` and `Kuperberg.IsFramedValue`, which put the integrals of the
Hopf algebra on the circles and powers of the antipode on the crossings.
-/

open WithConv

namespace Kuperberg

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The weight of a family of decorated circles whose crossings carry elements of a monoid `A`.
Every circle is a pair `(d, c)` of a decoration `d` and the list `c` of its crossings; the
crossing `x` carries `m x`; the circle contributes `φ d` of the product of its elements, taken
in the order of the list; the weight is the product of the contributions of all circles. A
circle without crossings contributes `φ d 1`. -/
def circleWeight {A D : Type*} [Monoid A] (φ : D → A → k) (circles : List (D × List X))
    (m : X → A) : k :=
  (circles.map fun c => φ c.1 (c.2.map m).prod).prod

/-- Kuperberg's contraction for a Hopf algebra `H` with basis `b`: the lower circles of a
Heegaard diagram carry vectors of `H`, the upper circles linear forms on `H`, and every crossing
`x` a linear endomorphism `f x` of `H`.

The sum runs over all ways `a` of attaching a basis index to every crossing. A lower circle with
vector `v` and crossings `x₁, …, xₙ` contributes the value at `v` of the convolution product of
the coordinate forms `b.coord (a x₁), …, b.coord (a xₙ)`; this is the coefficient of
`b (a x₁) ⊗ ⋯ ⊗ b (a xₙ)` in the `n`-fold coproduct of `v`, and it is the counit of `v` when
`n = 0`. An upper circle with form `φ` and crossings `y₁, …, yₘ` contributes `φ` of the product,
in order, of the vectors `f y₁ (b (a y₁)), …, f yₘ (b (a yₘ))`; this is `φ 1` when `m = 0`. The
contributions of all circles are multiplied.

Both the tensor factors of a coproduct and the factors of a product follow the order of the
list of crossings of their circle. The definition makes sense for arbitrary lists; when every
crossing lies on exactly one lower circle and on exactly one upper circle, and only once on
each, the value does not depend on the basis. -/
noncomputable def contraction (b : Module.Basis ι k H) (lower : List (H × List X))
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H) : k :=
  ∑ a : X → ι,
    circleWeight (fun (v : H) (F : WithConv (H →ₗ[k] k)) => F v) lower
        (fun x => toConv (b.coord (a x))) *
      circleWeight (fun (φ : H →ₗ[k] k) (h : H) => φ h) upper (fun x => f x (b (a x)))

end Kuperberg

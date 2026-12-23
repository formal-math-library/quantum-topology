/-
Normalised quandle cocycles of degree two and three with values in an abelian group.
-/
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Group.Defs

/-!
# Quandle cocycles

Carter, Jelsovsky, Kamada, Langford and Saito attach state sums of knots and knotted surfaces to
cocycles of a finite quandle with values in an abelian group, written multiplicatively.  The
quandle operation of the sources, `x * y`, is `y ◃ x` here.

## Main definitions

* `Quandle.IsTwoCocycle`: normalised `2`-cocycles.
* `Quandle.AreCohomologous`: two functions of two variables differ by the coboundary of a function
  of one variable.
* `Quandle.IsThreeCocycle`: normalised `3`-cocycles.
-/

open Quandles

namespace Quandle

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- A quandle `2`-cocycle of `X` with values in `G`: `φ` is `1` on the diagonal and, writing
`x * y` for `y ◃ x`, it satisfies `φ(x, z) φ(x * z, y * z) = φ(x, y) φ(x * y, z)`.

See more: cjkls-quandle-cohomology-state p.6
See more: cjkls-quandle-cohomology-state p.5 -/
def IsTwoCocycle (φ : X → X → G) : Prop :=
  (∀ x, φ x x = 1) ∧ ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z

/-- The functions `φ` and `φ'` are cohomologous: for some `ψ : X → G`, writing `x * y` for
`y ◃ x`, `φ'(x, y) = φ(x, y) ψ(x * y) ψ(x)⁻¹`.  For two cocycles this says that they have the
same class in the second quandle cohomology group.

See more: cjkls-quandle-cohomology-state p.8
See more: cjkls-quandle-cohomology-state p.5 -/
def AreCohomologous (φ φ' : X → X → G) : Prop :=
  ∃ ψ : X → G, ∀ x y, φ' x y = φ x y * ψ (y ◃ x) * (ψ x)⁻¹

/-- A quandle `3`-cocycle of `X` with values in `G`: `θ` is `1` when two neighbouring arguments
are equal and, writing `x * y` for `y ◃ x`, it satisfies
`θ(p, q, r) θ(p * r, q * r, s) θ(p, r, s) = θ(p * q, r, s) θ(p, q, s) θ(p * s, q * s, r * s)`.

See more: cjkls-quandle-cohomology-state p.6
See more: cjkls-quandle-cohomology-state p.5 -/
def IsThreeCocycle (θ : X → X → X → G) : Prop :=
  (∀ a b, θ a a b = 1 ∧ θ a b b = 1) ∧
    ∀ p q r s, θ p q r * θ (r ◃ p) (r ◃ q) s * θ p r s =
      θ (q ◃ p) r s * θ p q s * θ (s ◃ p) (s ◃ q) (s ◃ r)

end Quandle

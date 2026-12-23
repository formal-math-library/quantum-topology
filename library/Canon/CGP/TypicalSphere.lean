/-
The decorated spheres `S_α`: the sphere with two marked points of opposite signs coloured by
the module `V_α`.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.CGP.SphereFrame
import Canon.QuantumGroup.UnrolledSimple

/-!
# The decorated spheres `S_α`

For a typical colour `α`, the decorated sphere `S_α` of Blanchet, Costantino, Geer and
Patureau-Mirand is the sphere with two framed points coloured by the module `V_α` of highest
weight `α + r - 1`, the first with the sign `+` and the second with the sign `-`, with the zero
Lagrangian subspace and the class compatible with the colours.  The state space of `S_α` is
spanned by a strand coloured by `V_α` in the ball.

## Main definitions

* `CGP.DecoratedSurface.IsTypicalSphere α S`: the decorated surface `S` is a sphere `S_α`.
-/

open BordismB QuantumGroup.UnrolledSl2

namespace CGP

namespace DecoratedSurface

variable {r : ℕ}

/-- The decorated surface `S` at level `r` is a **decorated sphere `S_α`**, for a complex number
`α`: its surface is the sphere `S²` with the zero Lagrangian subspace, and its marked points are
exactly two points `p₁` and `p₂`, both coloured by the module `V_α` of highest weight
`α + r - 1`, the point `p₁` with the sign `+` and the point `p₂` with the sign `-`.

As in every decorated surface, the sphere has a base point, the two points are framed, at
distinct positions other than the base point, and the class takes on the meridian of each of
them the degree of `V_α`, the class of `α + r - 1` modulo `2ℤ`: the meridian is the boundary of
a disc around the point, run in the negative sense around `p₁` and in the positive sense around
`p₂`.

See more: bcgp-non-semisimple-tqft p.22
Convention: a relation: the positions and framings of the two points and the base point are free, as in the source; `α` may be any complex number, the source's being typical; the base point, the framings and the class with its values on the meridians are those of `CGP.DecoratedSurface`. -/
def IsTypicalSphere (α : ℂ) (S : DecoratedSurface r) : Prop :=
  S.toExtendedSurface = extendedSphere ∧
    ∃ p₁ p₂ : MarkedPoint r S.surface, S.marks = {p₁, p₂} ∧
      p₁.colour = typicalModule r α ∧ p₁.positive = true ∧
      p₂.colour = typicalModule r α ∧ p₂.positive = false

end DecoratedSurface

end CGP

/-
The handle operator of a two-dimensional topological quantum field theory.
-/
import Canon.Bordism.TQFT
import Canon.Bordism.TwoDim
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The handle operator of a two-dimensional theory

Let `Z` be a two-dimensional topological quantum field theory with values in `k`-modules and
`H = Z(S¹)` its space of states.  Gluing two copies of the sphere with three holes along two
of their boundary circles gives the surface of genus one with two boundary circles.  Read as a
bordism from the circle to the circle, it is sent by `Z` to an endomorphism of `H`, the handle
operator: composing a bordism with this surface adds a handle to it.

## Main definition

* `BordismB.TQFT.handleOperator Z`: the handle operator of `Z`, an endomorphism of `Z(S¹)`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k]

/-- The **handle operator** of a two-dimensional topological quantum field theory `Z` with
space of states `H = Z(S¹)`: the endomorphism of `H` that `Z` assigns to the surface of genus
one with two boundary circles, one of them incoming and one outgoing.  This surface is glued
from two copies of the sphere with three holes along two of their boundary circles: it is the
reversed pair of pants, from one circle to two, followed by the pair of pants, from two circles
to one.

See more: durhuus-jonsson-unitary-2d-tft p.6
See more: durhuus-jonsson-unitary-2d-tft p.7
Convention: the theory is a symmetric monoidal functor on the bordism category with values in the modules over a commutative ring, the source's case being a unitary theory over the complex numbers; the surface is read with one incoming and one outgoing circle, so no inner product is needed to make its value an endomorphism. -/
def handleOperator (Z : TQFT 1 (ModuleCat.{u} k)) : Module.End k (Z.obj circle) :=
  (Z.map (Hom.mk copants ≫ Hom.mk pants)).hom

end TQFT

end BordismB

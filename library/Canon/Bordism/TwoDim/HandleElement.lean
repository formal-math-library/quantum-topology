/-
The handle element of a two-dimensional topological quantum field theory.
-/
import Canon.Bordism.TQFT
import Canon.Bordism.TwoDim
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The handle element of a two-dimensional theory

Let `Z` be a two-dimensional topological quantum field theory with values in `k`-modules and
let `T` be the torus with one boundary circle, read as a bordism from the empty one-manifold to
the circle.  Through the identification of `k` with `Z(∅)` which belongs to `Z`, the theory
sends `T` to a linear map `k → Z(S¹)`; the image of `1` is the handle element of `Z`, also
called its Euler class.

## Main definitions

* `BordismB.handleBordism`: the torus with one boundary circle, as a morphism of the bordism
  category from the empty one-manifold to the circle.
* `BordismB.TQFT.handleElement Z`: the handle element of `Z`, an element of `Z(S¹)`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

universe u

namespace BordismB

/-- The torus with one boundary circle, as a morphism of the bordism category from the empty
one-manifold to the circle: the class of the surface which is glued from the disc, the reversed
pair of pants and the pair of pants, in this order.  The disc closes the incoming circle of the
reversed pair of pants, and the pair of pants joins its two outgoing circles again, which
makes the handle. -/
def handleBordism : ClosedOrientedManifold.empty 1 ⟶ circle :=
  Hom.mk disc ≫ Hom.mk copants ≫ Hom.mk pants

namespace TQFT

variable {k : Type u} [CommRing k]

/-- The **handle element**, or Euler class, of a two-dimensional topological quantum field
theory `Z` with values in `k`-modules: the element `Z(T)(1)` of `Z(S¹)`, where `T` is the torus
with one boundary circle, a bordism from the empty one-manifold to the circle, and `Z(T)` is
read as a linear map `k → Z(S¹)` through the identification of `k` with `Z(∅)` which belongs to
`Z`.

See more: teleman-five-lectures-tft p.3
See more: teleman-five-lectures-tft p.25
Convention: the torus with one boundary circle is given as the composite of the disc, the reversed pair of pants and the pair of pants; the ground ring is any commutative ring, the source's case being the complex numbers. -/
def handleElement (Z : TQFT 1 (ModuleCat.{u} k)) : Z.obj circle :=
  (ε Z.toFunctor ≫ Z.map handleBordism).hom 1

end TQFT

end BordismB

/-
Three-dimensional topological quantum field theories.
-/
import Canon.Bordism.TQFT
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Three-dimensional topological quantum field theories

A three-dimensional topological quantum field theory gives a complex vector space for every
closed oriented surface and a linear map for every compact oriented three-manifold between two
surfaces, so that gluing is composition and disjoint union is tensor product.

## Main definitions

* `BordismB.ThreeDimTQFT`: the three-dimensional topological quantum field theories.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

/-- A **three-dimensional topological quantum field theory** `Z`: a symmetric monoidal functor
from the category of closed oriented surfaces, whose morphisms are the classes of compact oriented
three-dimensional bordisms and whose tensor product is the disjoint union, to the category of
complex vector spaces with the tensor product over `ℂ`.

The vector space of a surface `S` is `Z.obj S`.  A compact oriented three-manifold whose boundary
is the surface `S₂` together with the surface `S₁` with the opposite orientation is a bordism `W`
from `S₁` to `S₂`, and its linear map is `Z.map (Hom.mk W)`; a three-manifold with boundary `S` is
a bordism from the empty surface to `S`, and its vector in `Z.obj S` is the image of `1` under its
linear map, the value on the empty surface being `ℂ`.  An orientation-preserving diffeomorphism
of surfaces acts by the linear map of the class attached to it, `Hom.ofDiffeo`.  That `Z` is a
functor says that gluing goes to composition and the cylinder to the identity; that it is
monoidal says that disjoint unions go to tensor products and the empty surface to `ℂ`.  The
values have finite dimension and the value on a surface with the opposite orientation is the
dual space: this is not asked, it follows.

See more: ohtsuki-problems-invariants p.121
See more: egno-tensor-categories p.288
Convention: the target is the category of all complex vector spaces; finite dimension of the values and duality under orientation reversal are consequences; the manifolds are plain oriented manifolds, and a bordism is taken up to the diffeomorphisms which respect the collars of its ends. -/
structure ThreeDimTQFT extends TQFT 2 (ModuleCat.{0} ℂ)

end BordismB

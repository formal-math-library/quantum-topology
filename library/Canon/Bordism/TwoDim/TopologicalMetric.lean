/-
The topological metric of a two-dimensional topological quantum field theory and its inverse.
-/
import Canon.Bordism.TwoDim.CircleAlgebra
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The topological metric and its inverse

A two-dimensional topological quantum field theory `Z` with values in `k`-modules assigns to the
sphere with two punctures a bilinear form on `H = Z(S¹)` when both boundary circles are incoming,
and an element of `H ⊗ H` when both are outgoing.  The first is the topological metric; the
coordinates of the second in a basis of `H` are the inverse topological metric.

## Main definitions

* `BordismB.TQFT.metric Z`: the bilinear form `g` on `Z(S¹)`, the image of the pair of pants
  closed by a disc.
* `BordismB.TQFT.inverseMetric Z φ`: the matrix `g^{ij}` of the coordinates in the basis
  `φ i ⊗ φ j` of the image of the disc followed by the reversed pair of pants.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The topological metric of a two-dimensional theory `Z`: the bilinear form `g` on
`H = Z(S¹)` which `Z` assigns to the sphere with two punctures, read as a bordism whose two
boundary circles are both incoming.  This bordism is the pair of pants closed by a disc, and
`g (x, y)` is the image of `x ⊗ y` under the value of `Z` on it, read through the
identifications of `H ⊗ H` with `Z(S¹ ⊔ S¹)` and of `Z(∅)` with `k` which belong to `Z`.  In a
basis `φ` of `H` its entries are `g_ij = g (φ i, φ j)`, the two-point functions on the sphere.

See more: standard textbooks
Convention: the theory takes values in the modules over any commutative ring `k`, the source's case being `k = ℂ`; the form needs no basis and no finiteness of `H`. -/
def metric : LinearMap.BilinForm k (Z.obj circle) :=
  TensorProduct.curry
    (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants ≫ Hom.mk cap) ≫ η Z.toFunctor).hom

/-- The inverse topological metric of a two-dimensional theory `Z` in a basis `φ` of
`H = Z(S¹)`: the matrix `g^{ij}` of the coordinates, in the basis `φ i ⊗ φ j` of `H ⊗ H`, of the
element which `Z` assigns to the sphere with two punctures, read as a bordism whose two boundary
circles are both outgoing.  This bordism is a disc followed by the reversed pair of pants, and
the element is the image of `1` under the value of `Z` on it, read through the identifications
of `k` with `Z(∅)` and of `Z(S¹ ⊔ S¹)` with `H ⊗ H` which belong to `Z`.  Equivalently,
`g^{ij}` is the value at the dual basis vectors `(ψ^i, ψ^j)` of the bilinear form on the dual of
`H` that this element defines.

See more: lazaroiu-open-closed-tft-2d p.13
Convention: the theory takes values in the modules over any commutative ring `k`, the source's case being `k = ℂ`; the basis may be indexed by any type. -/
def inverseMetric {ι : Type*} (φ : Module.Basis ι k (Z.obj circle)) : Matrix ι ι k :=
  fun i j => (φ.tensorProduct φ).repr
    ((ε Z.toFunctor ≫ Z.map (Hom.mk disc ≫ Hom.mk copants) ≫
      δ Z.toFunctor circle circle).hom 1) (i, j)

end TQFT

end BordismB

/-
The Grassmannian scheme over the base, as an object over the base.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The Grassmannian scheme

For a commutative ring `k`, a type `ι` and `d : ℕ`, the Grassmannian `Gr(d, k^ι)` of
`d`-dimensional subspaces of `k^ι` over `Spec k`: the projective spectrum of the Plücker coordinate
ring.  A `d × ι` matrix with an invertible maximal minor gives the point `Grassmannian.chartPoint`,
the span of its rows (or, dually, the quotient by its kernel).

## Main definitions

* `AlgebraicGeometry.grassmannianScheme k ι d`, over `Spec k`.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (ι : Type u) (d : ℕ)

/-- The **Grassmannian** of `d`-dimensional subspaces of `k^ι` as a scheme over `k`: the image of
the Plücker embedding, that is, the projective spectrum of the algebra generated in degree one by
the maximal minors of the generic `d × ι` matrix, a subspace being the span of the rows.

See more: standard textbooks
Convention: subspaces (direct summands) of rank `d`, which are locally the row spans of `d × ι` matrices; the kernels of the same matrices identify it with the Grassmannian of rank `d` quotients; `k` is any commutative ring and `ι` any type, finite in use. -/
def grassmannianScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Grassmannian.toBase k ι d)

end AlgebraicGeometry

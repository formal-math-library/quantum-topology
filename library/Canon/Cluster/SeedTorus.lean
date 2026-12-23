import Canon.Cluster.Seed
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The seed X-torus and the seed A-torus

A seed `i = (I, J, ε, d)` in the sense of Fock and Goncharov gives two split algebraic tori: the
seed X-torus `(G_m)^J`, with one factor of the multiplicative group for each element of `J`, and
the seed A-torus `(G_m)^I`, with one factor for each element of `I`.

The split torus `(G_m)^K` over a commutative ring `R` is the spectrum of the group algebra of the
lattice `ℤ^K`, a group scheme over `Spec R` by the Hopf algebra structure of the group algebra.
Its coordinate functions are the characters of the basis vectors of the lattice: the coordinate
of `k` is the element `AddMonoidAlgebra.single (Pi.single k 1) 1` of the group algebra. The
coordinates of the X-torus are written `X_j`, for `j` in `J`, and those of the A-torus `A_k`,
for `k` in `I`; the coordinates `A_k` with `k` outside `J` are the frozen A-coordinates.

## Main definitions

* `Cluster.Seed.xTorus i R`: the seed X-torus of the seed `i` over `R`.
* `Cluster.Seed.aTorus i R`: the seed A-torus of the seed `i` over `R`.
* `Cluster.Seed.tori i R`: the two tori of the seed `i` over `R`, the X-torus first.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace Cluster.Seed

variable {I : Type u} [Finite I]

/-- The seed X-torus `(G_m)^J` of the seed `i = (I, J, ε, d)` over the commutative ring `R`: the
split torus with one factor of the multiplicative group for each element of the subset `J`, as a
group scheme over `Spec R`. It is the spectrum of the group algebra over `R` of the lattice
`ℤ^J`, with the group structure of this Hopf algebra; the coordinate function `X_j`, for `j` in
`J`, is the character of the basis vector `e_j` of the lattice. The elements of `I` outside `J`
give no coordinates.

See more: fock-goncharov-moduli-local-systems p.153
Convention: the torus is taken over any commutative base ring of the universe of the index set, as the spectrum of the group algebra of the lattice of exponents of the coordinates; the source does not name a base. -/
def xTorus (i : Seed I) (R : Type u) [CommRing R] : Grp (Over (Spec (.of R))) :=
  .mk ((Spec (.of (AddMonoidAlgebra R (i.J → ℤ)))).asOver (Spec (.of R)))

/-- The seed A-torus `(G_m)^I` of a seed `i = (I, J, ε, d)` over the commutative ring `R`: the
split torus with one factor of the multiplicative group for each element of `I`, as a group
scheme over `Spec R`. It is the spectrum of the group algebra over `R` of the lattice `ℤ^I`, with
the group structure of this Hopf algebra; the coordinate function `A_k`, for `k` in `I`, is the
character of the basis vector `e_k` of the lattice, and it is a frozen coordinate when `k` is
outside `J`. The torus depends on the seed through the set `I` only.

See more: fock-goncharov-moduli-local-systems p.153
Convention: the torus is taken over any commutative base ring of the universe of the index set, as the spectrum of the group algebra of the lattice of exponents of the coordinates; the source does not name a base. -/
def aTorus (_i : Seed I) (R : Type u) [CommRing R] : Grp (Over (Spec (.of R))) :=
  .mk ((Spec (.of (AddMonoidAlgebra R (I → ℤ)))).asOver (Spec (.of R)))

/-- The two split tori attached to the seed `i = (I, J, ε, d)` over the commutative ring `R`, as
group schemes over `Spec R`: first the seed X-torus `(G_m)^J`, with one factor of the
multiplicative group and one coordinate `X_j` for each element `j` of `J`, then the seed A-torus
`(G_m)^I`, with one factor and one coordinate `A_k` for each element `k` of `I`. The coordinates
`A_k` with `k` outside `J` are the frozen A-coordinates, and the X-torus has no coordinate for
such `k`.

See more: fock-goncharov-moduli-local-systems p.153
Convention: the tori are taken over any commutative base ring of the universe of the index set, each as the spectrum of the group algebra of the lattice of exponents of its coordinates; the source does not name a base. -/
def tori (i : Seed I) (R : Type u) [CommRing R] :
    Grp (Over (Spec (.of R))) × Grp (Over (Spec (.of R))) :=
  (i.xTorus R, i.aTorus R)

end Cluster.Seed

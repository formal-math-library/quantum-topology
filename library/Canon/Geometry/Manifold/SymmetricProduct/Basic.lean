/-
The symmetric product of a space, as a space.
-/
import Canon.Topology.SymmetricProductSpace
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The symmetric product as a space

The `d`-fold symmetric product of a space `S` is the space of the unordered `d`-tuples of points
of `S`, the quotient of the `d`-fold product of `S` by the symmetric group.  Here it is the
topological space `SymmetricProductSpace S d`, with the quotient topology and the quotient map
of `Topology.symmetricProduct`.

## Main definitions

* `SymmetricProductSpace S d`: the space `Sym^d(S)`.
* `SymmetricProductSpace.mk`: the quotient map from the `d`-fold product.
-/

universe u

/-- The `d`-fold *symmetric product* `Sym^d(S)` of the space `S`: the quotient of the `d`-fold
product of `S` by the action of the symmetric group on `d` letters, which permutes the entries.
Its points are the unordered `d`-tuples of points of `S`, repetitions allowed, that is, the
multisets of `d` points of `S`, and its topology is the quotient topology, for which the map
`SymmetricProductSpace.mk` from the product is the quotient map.

For a Riemann surface `S` it is a complex manifold of dimension `d`, and the quotient map is
holomorphic.

See more: ozsvath-szabo-holomorphic-disks p.1
Convention: the points are the multisets of `d` points (Mathlib's `Sym S d`), with which the orbits of the symmetric group on the `d`-tuples are identified; the space is taken for every topological space, and for a Riemann surface its complex structure is the instance on this space. -/
def SymmetricProductSpace (S : Type u) [TopologicalSpace S] (d : ℕ) : TopCat.{u} :=
  @TopCat.of (Sym S d) (Topology.symmetricProduct S d).1

namespace SymmetricProductSpace

variable {S : Type u} [TopologicalSpace S] {d : ℕ}

/-- The quotient map from the `d`-fold product of `S` onto its symmetric product, which sends a
`d`-tuple of points to the unordered tuple of its entries. -/
def mk : C(Fin d → S, SymmetricProductSpace S d) :=
  (Topology.symmetricProduct S d).2

end SymmetricProductSpace

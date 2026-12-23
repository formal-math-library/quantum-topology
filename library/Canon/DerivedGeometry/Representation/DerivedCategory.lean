import Canon.DerivedGeometry.Representation.Tuple
import Canon.InfinityCat.Localization

/-!
# The derived category of representations

The unbounded derived infinity-category of comodules over a bialgebra `H` over a field is the
localisation of the complexes of comodules at the quasi-isomorphisms.  For the functions on an
affine algebraic group `G` it is the derived category of all representations of `G`, not only
the finite-dimensional ones.  Its tensor product, over the field, is a symmetric monoidal
structure for which the localisation is a symmetric monoidal functor from the operator category
of complexes.

## Main definitions

* `DerivedGeometry.IsDerivedRepresentationCategory k H p l`: the underlying infinity-category of
  `p` is the derived category, through `l`.
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

/-- A map `l` from the operator category of complexes of comodules over `H` to a simplicial set
over pointed finite sets by `p` exhibits the underlying infinity-category of `p` as the
*unbounded derived infinity-category of comodules* if on the complexes, the fibre over the set
with one point, it is the localisation at the quasi-isomorphisms.

See more: standard textbooks
Convention: the derived category of the Grothendieck abelian category of all comodules is presented as the localisation of all its complexes; nothing is asked outside the fibre over one point, so for the tensor product one asks besides that p and l be symmetric monoidal. -/
def IsDerivedRepresentationCategory (k : Type u) [Field k] (H : Type u) [CommRing H]
    [Bialgebra k H] {L : SSet.{u + 1}} (p : L ⟶ NFin.{u + 1})
    (l : nerve (ComoduleTuple k H) ⟶ L) : Prop :=
  ∃ l₀ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}),
    l₀ ≫ (underlying p).ι = (underlying (ComoduleTuple.proj k H)).ι ≫ l ∧
      IsLocalization l₀ ComoduleTuple.quasiIsoEdges

end DerivedGeometry

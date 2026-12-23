import Canon.DerivedGeometry.DGCategory
import Canon.InfinityCat.AlgebraObjects

/-!
# Connective complexes

The connective part of `Vect` consists of the complexes whose homology vanishes in negative
degrees.  It is closed under the tensor product and contains the unit, so it is again symmetric
monoidal; its commutative algebra objects are the connective commutative algebras of `Vect`.

## Main definitions

* `DerivedGeometry.connectiveVect k`: the connective part of `Vect k`, with
  `DerivedGeometry.connectiveVectProj k` to pointed finite sets.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The connective part of `Vect`: the full simplicial subset on the tuples of complexes all of
whose members have vanishing homology in negative degrees. Like `Vect` it is given with its tensor
product, by the total space over pointed finite sets; the infinity-category of single connective
complexes is the fibre over the set with one point besides the base point. Here `k` is any
commutative ring; in the source it is a field of characteristic zero.

See more: gaitsgory-rozenblyum-vol1 p.53
Convention: homological degrees; connective is read up to quasi-isomorphism, the complexes themselves may be nonzero in negative degrees. -/
noncomputable def connectiveVect : (Vect k).Subcomplex :=
  InfinityCat.fullSubcomplex (Vect k)
    {x | ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes i}

/-- The map of the connective part of `Vect` to pointed finite sets, which gives its tensor
product.

See more: gaitsgory-rozenblyum-vol1 p.53 -/
noncomputable def connectiveVectProj :
    (connectiveVect k : SSet.{u + 1}) ⟶ InfinityCat.NFin.{u + 1} :=
  (connectiveVect k).ι ≫ vectProj k

end DerivedGeometry

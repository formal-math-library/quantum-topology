import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The group scheme of a Hopf algebra

The spectrum of a commutative Hopf algebra is a group scheme over the spectrum of the base ring.

## Main definitions

* `LanglandsStatement.hopfGroupScheme`: the group scheme of a Hopf algebra.
* `LanglandsStatement.hopfGroup`: the scheme underlying it, over a field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement

/-- The affine group scheme of a commutative Hopf algebra over a ring: the spectrum of the algebra
over that of the ring, with the multiplication, the unit and the inverse that the comultiplication,
the counit and the antipode give. The structure maps are the spectra of these three maps
(`LanglandsStatement.hopfGroupScheme_structure`).

Original citation: Poonen (2017), Rational points on varieties, p.131.
See more: lurie-ec1 p.41 ; Gille, Introduction to reductive group schemes over rings, §2.4; Edixhoven,
van der Geer, Moonen, Abelian Varieties; Bhatt, Abelian varieties, Remark 1.2.4 -/
abbrev hopfGroupScheme (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H] :
    Grp (Over (Spec (CommRingCat.of R))) :=
  Grp.mk ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))

/-- The scheme underlying the group scheme of a Hopf algebra over a field.

See more: standard notion (the affine group scheme of a Hopf algebra, its spectrum)
Convention: the ground ring is a field, as for the groups of the sources; as in Mathlib, a group scheme is written as its scheme, and the group structure is an instance; here it is that of `hopfGroupScheme`. -/
abbrev hopfGroup (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Over (Spec (CommRingCat.of k)) :=
  (hopfGroupScheme k H).X

end LanglandsStatement

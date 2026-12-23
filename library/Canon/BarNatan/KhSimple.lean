/-
Kh-simple tangle diagrams.
-/
import Canon.BarNatan.MovieEntry

/-!
# Kh-simple tangle diagrams

In the proof that Khovanov homology is functorial up to sign, Bar-Natan compares two chain maps
between the complexes of two tangle diagrams by composing one with an inverse of the other: the
result is an automorphism of the complex of one diagram, and for many diagrams such an
automorphism can only be the identity or its negative, up to homotopy.  Diagrams with this
property are called Kh-simple.

## Main definition

* `BarNatan.OrientedTangleDiagram.IsKhSimple`: every automorphism of degree `0` of the formal
  Khovanov complex of the diagram is homotopic to the identity or to minus the identity.
-/

open CategoryTheory

namespace BarNatan

/-- An oriented tangle diagram `T` is **Kh-simple** when every automorphism of degree `0` of its
formal Khovanov complex is the identity or minus the identity, up to homotopy.

An automorphism of degree `0` is a `BarNatan.LocalEquiv T T`: a chain map from the bracket of
`T` to itself, given by its entries between the smoothings of `T`, whose entries have degree `0`
once the degree shifts of the smoothings are counted, and which is invertible up to homotopy.
For every such `φ`, and for every order `so` in which the states of `T` are listed, the class
modulo homotopy of the chain map with the entries of `φ` has to be the identity of the bracket
or the negative of the identity.

See more: bar-natan-tangles-cobordisms p.35
See more: bar-natan-tangles-cobordisms p.35
Convention: Kh(T) is the bracket of T within `Kob`, its degree shifts read on the entries of a chain map (`BarNatan.LocalEquiv`); T is oriented, the shifts counting the signs of the crossings; `so` only lists the states. -/
def OrientedTangleDiagram.IsKhSimple {s : List Bool} (T : OrientedTangleDiagram s) : Prop :=
  ∀ (φ : LocalEquiv T T) (so : LinearOrder T.State),
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T so so φ.entry) = 𝟙 _ ∨
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom T T so so φ.entry) = -𝟙 _

end BarNatan

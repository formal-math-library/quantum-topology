import Canon.BarNatan.MovieMap
import Canon.BarNatan.MovieCode
import Canon.BarNatan.Projectivization
import Canon.Knot.Movie

/-!
# Invariance of Bar-Natan's cobordism maps up to sign

Movies that present isotopic link cobordisms between two drawn link diagrams induce, between the
formal Khovanov complexes of the diagrams, chain maps that agree up to sign and homotopy.
-/

open CategoryTheory BarNatan

namespace Export

/-- **Bar-Natan's invariance of cobordism maps up to sign.**  The link diagrams `X` and `Y` are
planar diagrams without virtual crossings, each drawn by a frame: `F₀` is a link in general
position with the code of `X` on its projection, and `F₁` one for `Y`.  Let `S` and `S'` be link
cobordisms between these two links that are isotopic relative to the boundary, and let the movies
`m` and `m'` from `X` to `Y` present them, the intermediate drawings being `J` and `J'`.  Then
the chain maps of the two movies between the formal Khovanov complexes over `Cob3l 0` satisfy
both of the following, which say the same thing:

* one is chain homotopic to the other or to its negative;
* they have the same image in the category of complexes modulo homotopy and sign.

The states of every diagram are ordered by `so`.

Catalogue: qt-thm-w-export-tokobuptosign-map-eq-of-isisotopicrelboundary
Convention: a diagram of a link is an oriented tangle diagram without ends, which carries the regions of the plane and is therefore planar and free of virtual crossings, together with a frame that places its code on the projection of the link. -/
theorem movieMap_eq_up_to_sign_of_isotopicB
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
    (S S' : Knot.LinkCobordism F₀.link F₁.link) (hS : S.IsotopicB S')
    (m m' : Movie X Y) (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z))
    (hm : m.toKnot.Represents F₀ J F₁ S) (hm' : m'.toKnot.Represents F₀ J' F₁ S') :
    (Nonempty (Homotopy (m.map so).hom (m'.map so).hom) ∨
        Nonempty (Homotopy (m.map so).hom (-(m'.map so).hom))) ∧
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) =
        (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m'.map so)) :=
  sorry

end Export

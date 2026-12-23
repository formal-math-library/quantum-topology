/-
Bar-Natan's invariance of cobordism maps up to sign, proved.
-/
import Canon.BarNatan.MovieMap.Proofs.Theorem
import Canon.Export.LinkHom.MovieIsotopyInvariance.Statements

/-!
# Invariance of Bar-Natan's cobordism maps up to sign: proof

`Export.movieMap_eq_up_to_sign_of_isotopicB_proved` proves
`Export.movieMap_eq_up_to_sign_of_isotopicB`.
-/

open CategoryTheory BarNatan

namespace Export

/-- Movies of isotopic cobordisms have one chain map up to sign and homotopy.

Route: the functoriality of the bracket up to sign, `BarNatan.movie_map_eq_of_represents_proved`,
whose second clause is the equality in the category modulo homotopy and sign; that theorem is
proved there from `Canon.LinkHomology` value lemmas as its own route says.  Departure from the
cited proof: none beyond that of the quoted theorem; the equality is unfolded to a homotopy to
the map or its negative by `BarNatan.projectivization_quotient_map_eq_iff`. -/
theorem movieMap_eq_up_to_sign_of_isotopicB_proved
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
  have key := (movie_map_eq_of_represents_proved so).2.1 X Y F₀ F₁ S S' m m' J J' hS hm hm'
  ⟨(projectivization_quotient_map_eq_iff _ _).1 key, key⟩

end Export

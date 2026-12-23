/-
The moves on words of cups and caps generate the isotopies of annular Temperley–Lieb tangles.
-/
import Canon.FurtherNotions.AnnularIsotopy.Proofs

/-!
# The moves generate the isotopies

An annular Temperley–Lieb tangle is drawn by a word of cups and caps.  The moves on words remove a
zigzag or exchange the heights of two distant slices.  Together with their inverses they join
exactly the words of isotopic tangles.

## Main results

* `ComparisonTheorems.AnnularIsotopy.eqvGen_isIsotopyMove_iff`
-/

open AnnularTL PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

/-- **The moves generate the isotopies**: two words of cups and caps are joined by isotopy moves, in
either direction, exactly when the annular tangles that they draw are isotopic by an isotopy of the
annulus that fixes its boundary. -/
theorem eqvGen_isIsotopyMove_iff {a b : ShadedObj} {w w' : AnnularTLTangle a b}
    {T T' : GeometricTangle a b} (hT : T.Realizes w) (hT' : T'.Realizes w') :
    Relation.EqvGen AnnularTLTangle.IsIsotopyMove w w' ↔ T.IsIsotopic T' :=
  (isIsotopic_iff_isIsotopic_of_realizes_proved a b).2 w w' T T' hT hT'

end ComparisonTheorems.AnnularIsotopy

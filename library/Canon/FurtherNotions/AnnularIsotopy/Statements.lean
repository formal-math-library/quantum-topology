import Canon.FurtherNotions.AnnularIsotopy.Realization

/-!
# Statement: moves on words and isotopies of annular Temperley–Lieb tangles agree
-/

open AnnularTL PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

/-- **Moves on words of cups and caps are isotopies of annular tangles.**  For all boundaries `a`
and `b`, with any numbers of marked points and any shadings: every word is realized by an annular
Temperley–Lieb tangle in the plane, and two words are connected by zigzag moves and height
exchanges, the hole counting as a slice, if and only if the tangles that realize them are isotopic
by an isotopy of the annulus that fixes both boundary rectangles.

Catalogue: qt-thm-w-std-bridge-2-42-is-isotopic
First proved or stated (we believe): This library. -/
theorem isIsotopic_iff_isIsotopic_of_realizes (a b : ShadedObj) :
    (∀ w : AnnularTLTangle a b, ∃ T : GeometricTangle a b, T.Realizes w) ∧
      ∀ (w w' : AnnularTLTangle a b) (T T' : GeometricTangle a b),
        T.Realizes w → T'.Realizes w' → (w.IsIsotopic w' ↔ T.IsIsotopic T') :=
  sorry

end ComparisonTheorems.AnnularIsotopy

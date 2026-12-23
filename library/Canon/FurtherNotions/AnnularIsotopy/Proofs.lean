/-
Moves on words of cups and caps and isotopies of annular Temperley–Lieb tangles: the proof.
-/
import Canon.FurtherNotions.AnnularIsotopy.Realization.Witnesses.Isotopy
import Canon.FurtherNotions.AnnularIsotopy.Realization.Witnesses.Moves
import Canon.FurtherNotions.AnnularIsotopy.Statements

/-!
# Moves on words and isotopies of annular Temperley–Lieb tangles agree: proof

Every word is realized by a curve that is drawn band by band.  If two words differ by a move, the
curve that realizes one of them is carried by an isotopy to a curve that realizes the other.
Conversely an isotopy carries an inscribed polygon along, and the word that is read from the moving
polygon changes by moves.
-/

open AnnularTL PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

/-- **Moves on words of cups and caps are isotopies of annular tangles.**

Route: the sources have no proof.  That every word is realized is
`ComparisonTheorems.AnnularIsotopy.exists_realizes`.  A zigzag is made by
`ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_snake`, heights are exchanged by
`ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_of_exchange`, and curves with the same word are
isotopic by `ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_isAmbientIsotopyRel`.  Conversely, the
polygon that moves with an isotopy is `ComparisonTheorems.AnnularIsotopy.exists_movingPolygon_annulus`,
and `ComparisonTheorems.AnnularIsotopy.isIsotopic_of_polygons` reads isotopic words from it. -/
theorem isIsotopic_iff_isIsotopic_of_realizes_proved (a b : ShadedObj) :
    (∀ w : AnnularTLTangle a b, ∃ T : GeometricTangle a b, T.Realizes w) ∧
      ∀ (w w' : AnnularTLTangle a b) (T T' : GeometricTangle a b),
        T.Realizes w → T'.Realizes w' → (w.IsIsotopic w' ↔ T.IsIsotopic T') :=
  ⟨exists_realizes, fun _ _ _ _ hT hT' =>
    ⟨fun h => isIsotopic_of_isIsotopic h hT hT', fun h => h.isIsotopic hT hT'⟩⟩

end ComparisonTheorems.AnnularIsotopy

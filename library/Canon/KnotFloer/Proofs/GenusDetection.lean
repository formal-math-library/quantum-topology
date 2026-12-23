/-
Knot Floer homology detects the genus: proof.
-/
import Canon.KnotFloer.Statements
import Canon.Lemmas.Grid.TileSurface.GreatestModTwo
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.Genus

/-!
# Knot Floer homology detects the genus: proof

## Main results

* `KnotFloer.isGreatest_genus_proved`
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- Knot Floer homology detects the genus.

Route: the upper bound, for which the source quotes the adjunction inequality of knot Floer
homology, is `Grid.Diagram.le_genus_of_nontrivial` (surfaces from tiles).  Departure: the lower
bound is proved as by Juhász.  A sutured hierarchy of the complement of a least Seifert surface
(`Canon.Sutured.property_of_hierarchy`) carries a flow with an isolated state back to a doubly
pointed diagram (`FloerAnalysis.Grid.nontrivial_gridHomology_genus`); from the field with two
elements to the integers by `Grid.Diagram.isGreatest_genus_of_nontrivial_gridHomology_zmod_two`.
None of the results that the source cites for the lower bound is used: the comparison with the
Floer homology of the zero surgery, Gabai's taut foliation of that manifold, Eliashberg's closed
symplectic four-manifold around it, the product formula, the value of the four-dimensional invariant
at the canonical structure and, for genus one, the Künneth formula for connected sums. -/
theorem isGreatest_genus_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    IsGreatest {s : ℤ | Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ))}
      (Knot.genus K : ℤ) :=
  G.isGreatest_genus_of_nontrivial_gridHomology_zmod_two hG S i
    (FloerAnalysis.Grid.nontrivial_gridHomology_genus K n G hG i)

end KnotFloer

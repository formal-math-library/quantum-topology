/-
Knot Floer homology detects genus one fibred knots.
-/
import Canon.KnotFloer.Proofs.Fibred.TopGroup
import Canon.KnotFloer.Proofs.GenusOne.Fibred
import Canon.KnotFloer.Statements

/-!
# Knot Floer homology detects genus one fibred knots

An infinite cyclic group at the genus makes a knot fibred, and a fibred knot of genus one is a
trefoil or the figure-eight knot, whose group in grading one is infinite cyclic.

## Main results

* `KnotFloer.isFibred_iff_top_addEquiv_int_of_genus_eq_one_proved`
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- A knot of genus one is fibred exactly when its group in Alexander grading one is infinite
cyclic.

Route: that the group detects fibred knots is `KnotFloer.isFibred_of_top`, the theorem for every
genus.  It takes the place of Ghiggini's argument, so none of what he cites is used: neither Gabai's
theorems on sums with a fibred knot, on zero surgeries and on taut foliations from hierarchies, nor
the Künneth formula, the Floer homology of the zero surgery, or the contact classes of perturbed
foliations.  The group of a fibred knot is `KnotFloer.GenusOne.top_addEquiv_int_of_isFibred`,
through the classification of these knots (`Knot.GenusOneFibred.isotopicB_trefoil_or_figureEight`)
and a diagram with one top state for each, instead of the theorem of Ozsváth and Szabó on all fibred
knots. -/
theorem isFibred_iff_top_addEquiv_int_of_genus_eq_one_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.genus K = 1)
    {n : ℕ} (G : Grid.Diagram n) (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n) :
    Knot.IsFibred K ↔
      Nonempty ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (1 : ℚ)) ≃+ ℤ) :=
  ⟨fun h => GenusOne.top_addEquiv_int_of_isFibred K h hK G hG S i, fun h =>
    isFibred_of_top hG S i (by rwa [hK, Nat.cast_one])⟩

end KnotFloer

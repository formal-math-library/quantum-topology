import Canon.Diagram.ClosedBraidDiagram
import Canon.Diagram.PlaneMoves
import Canon.Diagram.Presents
import Canon.Diagram.SeifertCircles
import Canon.Diagram.SeifertSmoothing
import Canon.Diagram.SphereIsotopy
import Canon.Knot.BraidIndex

/-!
# Seifert circles and the braid index: statements

A closed `n`-braid diagram has `n` Seifert circles; conversely, a diagram with `s` Seifert circles
can be turned into a closed braid on `s` strands.  So the braid index is the least number of
Seifert circles.
-/

namespace Braid

open scoped Manifold

/-- A closed `n`-braid diagram `D` about `O` has `n` Seifert circles.  They exist, and drawn
inside discs that miss `O` they are `n` nested simple closed curves, each winding once
counterclockwise around `O`.  Consequently every oriented link has a diagram with at most as many
Seifert circles as its braid index.

Catalogue: qt-thm-w-a-closed-n-braid-diagram-has-n-seifert-circles-s
First proved or stated (we believe): Standard. -/
theorem seifertCircles_of_isClosedBraidDiagram :
    (∀ (k n : ℕ) (D : Diagram.PlaneDiagram k) (O : EuclideanSpace ℝ (Fin 2)),
      D.IsClosedBraidDiagram O n →
        (∀ (P : Diagram.PD) (o : P.Orientation), P.Presents o D → P.numSeifertCircles o = n) ∧
        (∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Diagram.PlaneDiagram n),
          D.IsSeifertSmoothing r S ∧ ∀ p ∈ D.crossings, O ∉ Metric.closedBall p (r p)) ∧
        ∀ (m : ℕ) (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Diagram.PlaneDiagram m),
          D.IsSeifertSmoothing r S → (∀ p ∈ D.crossings, O ∉ Metric.closedBall p (r p)) →
            m = n ∧ (∀ i, Diagram.WindsOnceAround (S i) O) ∧ Diagram.IsNestedFamily S.toFun) ∧
    ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      ∃ (P : Diagram.PD) (o : P.Orientation),
        P.IsDiagramOf o L ∧ P.numSeifertCircles o ≤ Knot.braidIndex L := sorry

/-- Yamada's bound: if a diagram of the oriented link `L` has `s` Seifert circles then `L` is the
closure of a braid on `s` strands, so that the braid index of `L` is at most `s`.

Catalogue: qt-thm-w-yamada-s-bound-braid-index-at-most-the-seifert-c
First proved or stated (we believe): Yamada (1987), The minimal number of Seifert circles equals the braid index of a link. -/
theorem exists_isClosure_numSeifertCircles {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOf o L) :
    (∃ β : BraidGroup (P.numSeifertCircles o), IsClosure β L) ∧
      Knot.braidIndex L ≤ P.numSeifertCircles o := sorry

/-- Yamada's theorem: the braid index of an oriented link of the 3-sphere is the least number of
Seifert circles of its diagrams.  Every link of the 3-sphere is isotopic to a link of `ℝ³`, by
which the braid index is read.

Catalogue: qt-thm-w-yamada-s-theorem-braid-index-equals-the-minimal
First proved or stated (we believe): Yamada (1987), The minimal number of Seifert circles equals the braid index of a link. -/
theorem isLeast_numSeifertCircles_braidIndex {m : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
        K.IsotopicB L.toSphere) ∧
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
        K.IsotopicB L.toSphere →
          IsLeast {s : ℕ | ∃ (P : Diagram.PD) (o : P.Orientation),
            P.IsDiagramOfSphere o K ∧ P.numSeifertCircles o = s} (Knot.braidIndex L) := sorry

/-- Vogel's algorithm: an oriented diagram on the 2-sphere is turned into a closed braid diagram
by finitely many isotopies of the sphere and second Reidemeister moves, each creating two
crossings; neither the oriented link nor the number of Seifert circles changes.  The closed braid
diagram is seen in the plane with its second axis point at infinity.

Catalogue: qt-thm-w-vogel-s-algorithm-braiding-a-diagram-without-cha
First proved or stated (we believe): Vogel (1990), Representation of links by braids: a new algorithm. -/
theorem exists_vogel_braiding {k : ℕ} (D : Diagram.PlaneDiagram k) :
    ∃ E : Diagram.PlaneDiagram k,
      Relation.ReflTransGen (fun X Y : Diagram.PlaneDiagram k => X.SphereIsotopic Y ∨
          (X.IsOmega2 Y ∧ Y.crossingNumber = X.crossingNumber + 2)) D E ∧
      (∃ (O : EuclideanSpace ℝ (Fin 2)) (n : ℕ), E.IsClosedBraidDiagram O n) ∧
      (∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        D.IsDiagramOf L → E.IsDiagramOf L' → L.toSphere.Equivalent L'.toSphere) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD) (o' : P'.Orientation),
        P.Presents o D → P'.Presents o' E → P'.numSeifertCircles o' = P.numSeifertCircles o := sorry

end Braid

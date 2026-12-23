import Canon.Export.Knot.CodeDrawing
import Canon.Tangle.Presents
import Canon.Tangle.PlaneDiagram

/-!
# The projection of a tangle draws its code

If a code is read off a tangle in generic position, the projected image of the tangle is a drawing
of the code together with one simple closed curve for each free circle of the code.
-/

open Set

namespace Export

/-- If the code `P` is read off the generic projection of the tangle `T`, the projected image is
`A ∪ ⋃ i, f i`, where `A` carries a drawing of `P` in the strip of the box, with crossings at the
double points of the image and with the crossing data of `T`, and `f` is a family of as many loops, relative to `A`
and the double points, as `P` has free circles.  The bottom ends of `P` are drawn at the projected
end points of `T` on the bottom line and the top ends at those on the top line, each from left to
right, so that the `i`th end sits at the `i`th one.

Catalogue: qt-thm-w-export-isprojectionof-exists-picture
Convention: the box has its end points anywhere on two lines, so the `i`th standard boundary point is the `i`th end point from the left; the projection is `(x, y, z) ↦ (x, z)`; the code of a projection is planar, so allowing virtual crossings would add nothing. -/
theorem exists_picture_of_presents {a b k l : ℕ} {P : TangleB.PD a b} {o : P.Orientation}
    {T : TangleB k l} (hT : T.HasGenericProjection) (h : P.Presents o T) :
    ∃ (A : Set (ℝ × ℝ)) (pos : (Fin P.numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ℝ × ℝ) (f : Fin P.loops → Set (ℝ × ℝ)),
      IsPlaneDrawing P 0 T.height A T.crossings (T.planeDiagram hT).2 pos ∧
      IsLoopFamily A T.crossings f ∧
      A ∪ (⋃ i, f i) = (T.planeDiagram hT).1 ∧
      ∀ q : ℝ × ℝ, (∃ p, pos (Sum.inr p) = q) ↔
        ∃ (i : Fin k) (t : ℝ), (t = 0 ∨ t = 1) ∧ ((T.arc i t).1, (T.arc i t).2.2) = q := sorry

end Export

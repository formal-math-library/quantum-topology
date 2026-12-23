/-
The closed loop of a side of the two-point sphere in the coordinates of the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterEnds
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.InnerPoint
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# The loop of a side

The pushed diameter of the ball of a side and the two columns outside with their square form one
closed loop, read in the coordinates of the drawing.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sideFigure`: the ribbons off the two marks, and the squares.
* `DefectTQFT.FRS.SphereSketch.sidePoints`: the points of the loop with its squares.
* `DefectTQFT.FRS.SphereSketch.sideMarks`: the two marks.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The loop of a side**: inside the sphere the two halves of the pushed diameter, directed
inwards, outside the two columns, and the two squares. -/
def sideFigure (above : Bool) (δ : ℝ) (col : Bool → C) (a : 𝟙_ C ⟶ col true ⊗ col false)
    (e : col true ⟶ (col false)ᘁ) : Figure C :=
  ((curveFigureOn (Ico (51 / 100) 1) (innerPoint above) (fun _ => innerFrame above) (-1)
        (col true)).1 ∪
      (curveFigureOn (Ioc (-1) (49 / 100)) (innerPoint above) (fun _ => innerFrame above) 1
        (col false)).1 ∪
      ⋃ b, (curveFigureOn (Ico 0 1) (outerCurve b above) (outerFrame b above) (outward true)
        (col b)).1,
    {(unitSquare.domRestrict (capSquare above), Arrow.mk a),
      (unitSquare.domRestrict (innerSquare above δ), Arrow.mk e)})

/-- The points of the loop of a side with its squares and marks. -/
def sidePoints (above : Bool) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  innerPoint above '' (Icc (-1) (49 / 100) ∪ Icc (51 / 100) 1) ∪
    (⋃ b, outerCurve b above '' Icc 0 1) ∪
    (capSquare above '' unitSquare ∪ innerSquare above δ '' unitSquare)

/-- The two marks of a side. -/
def sideMarks (above : Bool) : Set (ℝ × ℝ × ℝ) :=
  range fun b => outerCurve b above 1

end DefectTQFT.FRS.SphereSketch

end

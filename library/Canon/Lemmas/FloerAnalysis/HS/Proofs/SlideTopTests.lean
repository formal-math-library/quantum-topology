/-
Sets that avoid the test points of the classes at the tops of a slide.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild

/-!
# The test points at the tops of a slide

The small triangles at the tops of the cores, the slid family and the translates lie in the bands
and on the pants.  In each band they leave free two opposite fibres, on the axis of the pants all
but the segments between the left ends of the translates and of the slid circles, and near the
crossing of each core on the pants with its translate a point inside the translate and outside the
two other circles.  These points suffice to recognise their class.

## Main results

* `FloerAnalysis.HS.SlideBase.AvoidsTopTests`: the property of the union of the triangles.
-/

noncomputable section

open Set Function
open scoped Real

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- A set in the skeleton that leaves free the test points of the classes at the tops. -/
structure AvoidsTopTests (η : ℝ) (X : Set D.Surface) : Prop where
  /-- It lies in the skeleton. -/
  subset_skeleton : X ⊆ B.skeleton
  /-- In each band it misses two opposite fibres on which the graphs are apart. -/
  exists_angle : ∀ l, l ≠ B.kept → l ≠ B.slid → ∃ α : ℝ,
    Injective (fun c => modelHeight η c α) ∧
      ∀ θ ∈ ({α, α + π} : Set ℝ), ∀ y ∈ Ioo (-1 : ℝ) 1, B.band l (θ, y) ∉ X
  /-- On the axis it lies between the left ends of translates and slid circles. -/
  axis : ∀ x : ℝ, (x : ℂ) ∈ B.window → B.chart x ∈ X → ∃ l, (l = B.kept ∨ l = B.slid) ∧
    x ∈ Icc (B.modelLeft η 3 l) (B.modelLeft η 2 l)
  /-- It misses a point inside the translate and outside the two other circles. -/
  exists_point : ∀ l, (l = B.kept ∨ l = B.slid) → ∃ z ∈ B.window, B.chart z ∉ X ∧
    roundForm (B.modelLeft η 3 l) (B.modelRight η 3 l) z < 0 ∧
    0 < roundForm (B.modelLeft η 1 l) (B.modelRight η 1 l) z ∧
    0 < roundForm (B.modelLeft η 2 l) (B.modelRight η 2 l) z

end FloerAnalysis.HS.SlideBase

end

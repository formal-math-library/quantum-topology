/-
The regions of the column over the root of a squeezed tree clasper.
-/
import Canon.Lemmas.Clasper.TreeSurgery.EdgeModel

/-!
# The column of a rooted tree

In the model space of the chart at a root the squeezed tree lives over the disc of the root and
over the strip of its band.

## Main definitions

* `Clasper.RootedSlab.band`, `hole`, `outer`, `column`: the regions.
-/

noncomputable section

namespace Clasper.RootedSlab

/-- The strip of the band at the root. -/
def band : Set ℂ := {ζ | 17 / 10 < ζ.re ∧ ζ.re < 7 / 2 ∧ |ζ.im| < 11 / 5}

/-- The hole of the root, clear of its band. -/
def hole : Set ℂ := {ζ | ‖ζ - 1‖ ≤ 19 / 10 ∧ ζ.re ≤ 17 / 10}

/-- The points of the plane outside the disc and the band of the root. -/
def outer : Set ℂ := {ζ | 21 / 10 < ‖ζ - 1‖ ∧ ζ ∉ band}

/-- The column over the disc and the band of the root, in the heights less than `95/100`. -/
def column : Set (ℝ × ℂ) :=
  {p | |p.1| < 95 / 100 ∧ (‖p.2 - 1‖ ≤ 21 / 10 ∨ p.2 ∈ band)}

end Clasper.RootedSlab

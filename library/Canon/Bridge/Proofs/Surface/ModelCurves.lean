/-
Curves of the standard surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StandardNecklace
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# Curves of the standard surface

## Main results

* `Canon.StandardSurface.gapOval`, `Canon.StandardSurface.rimCircle`,
  `Canon.StandardSurface.roundCircle`: the circles.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j k l : ℕ}

variable (g) in
/-- The circle in the vertical plane of symmetry over a gap. -/
def gapOval (k : ℕ) : Set (Surface g) := gap g k ∩ {p | incl p 1 = 0}

variable (g) in
/-- The circle of height zero round a hole. -/
def rimCircle (k : ℕ) : Set (Surface g) :=
  {p | incl p 2 = 0 ∧ factor g (holeAt g k) (incl p) = 0}

variable (g) in
/-- The circle of the upper sheet round consecutive holes in the middle of its band. -/
def roundCircle (i j : ℕ) : Set (Surface g) := range fun x : ℝ => holesBand g i j (x, 0)

/-- The radius of a round circle. -/
theorem roundRadius_zero (i j : ℕ) : roundRadius i j 0 = middleRadius i j := by
  simp [roundRadius, ringRadius]

end Canon.StandardSurface

end

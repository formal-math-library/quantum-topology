/-
The picture of the handle in the coordinates of the two caps.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Handle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Radius

/-!
# The picture of the two caps

The caps of a cut along an interval are scaled into the two halves of the column, the two poles
meeting at the coupon of the handle.  Each shows the line of depth one, the leg of the field,
which is a graph over the depth, and the coupon of the field beside the chord.

## Main definitions

* `DefectTQFT.FRS.legPoint r q t`: the point of a leg.
* `DefectTQFT.FRS.capGrid b p`: a point of a cap in units of a fortieth of the column.
* `DefectTQFT.FRS.IsLegCot b q`: the directions which a leg may have.
* `DefectTQFT.FRS.pictureCurves r q a τ`: the curves and rectangles.
-/

open Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- The angle of a direction with cotangent `q`. -/
def cotAngle (q : ℝ) : ℝ :=
  π / 2 - arctan q

/-- The point of depth `t` of the band under the line `ρ = r φ` in the direction with cotangent
`q`: the first coordinate and the height over the chord. -/
def legPoint (r : ℝ → ℝ) (q t : ℝ) : ℝ × ℝ :=
  ((1 - t * (1 - r (cotAngle q))) * cos (cotAngle q),
    (1 - t * (1 - r (cotAngle q))) * sin (cotAngle q))

/-- The point of the line at an angle. -/
def capArchPoint (r : ℝ → ℝ) (φ : ℝ) : ℝ × ℝ :=
  (r φ * cos φ, r φ * sin φ)

/-- The point of the cap `b` with first coordinate `p.1` and height `p.2` over the chord, in units
of a fortieth of the column. -/
def capGrid (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (20 + 25 * p.1, 20 + side b * (40 / 3 * (1 - p.2)))

/-- The depth at which a leg ends at its coupon. -/
def legEnd (b : Bool) : ℝ :=
  if b then 3 / 4 else 4 / 5

/-- The cotangent of the direction of a leg, by the depth: upright near the pole, it enters the
bottom base of its coupon, the upper one from above, the lower one from beside it. -/
structure IsLegCot (b : Bool) (q : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  vertical : ∀ t, t ≤ 1 / 4 → q t = 0
  nonneg : ∀ t ∈ Icc (0 : ℝ) (legEnd b), 0 ≤ q t
  upper : b = true → q (3 / 4) = 4 / 3 ∧ ∀ t ∈ Icc (0 : ℝ) (3 / 4), q t ≤ 4 / 3
  lower : b = false → q (4 / 5) = 12 / 5 ∧ (∀ t ∈ Icc (11 / 20 : ℝ) (2 / 3), 5 ≤ q t) ∧
    ∀ t ∈ Icc (2 / 3 : ℝ) (4 / 5), 1 ≤ q t * (3 / 4 - 5 / 3 * (1 - t))
  early : b = false → ∀ t ∈ Icc (0 : ℝ) (1 / 3), q t ≤ 2

/-- The angle at which the line enters the coupons. -/
def archStart : ℝ :=
  arctan (15 / 16)

/-- The angle at which the line leaves the picture. -/
def archFinish : ℝ :=
  π + arctan (5 / 4)

/-- The depth along a leg that starts at the depth `τ`. -/
def legDepth (b : Bool) (τ s : ℝ) : ℝ :=
  τ + (legEnd b - τ) * s

/-- The half height of the coupon of the handle whose legs start at the depth `τ`. -/
def handleHalf (r : ℝ → ℝ) (τ : ℝ) : ℝ :=
  40 / 3 * (τ * (1 - r (π / 2)))

/-- The points along the ribbons of the picture, in units of a fortieth. -/
def picturePoint (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (τ : ℝ) : Fin 6 → ℝ → ℝ × ℝ
  | 0 => fun s => (30, s * (20 - 40 / 3 * (1 - 41 / 195)))
  | 1 => fun s => capGrid false (legPoint r (q false (legDepth false τ s)) (legDepth false τ s))
  | 2 => fun s => capGrid false (capArchPoint r (archStart + (archFinish - archStart) * s))
  | 3 => fun s => capGrid true (legPoint r (q true (legDepth true τ s)) (legDepth true τ s))
  | 4 => fun s => capGrid true (capArchPoint r (archFinish + (archStart - archFinish) * s))
  | 5 => fun s => (30, (20 + 40 / 3 * (1 - 3 / 20)) * (1 - s) + 40 * s)

/-- The rectangles of the picture, the middle one of width `25 a`. -/
def pictureBox (r : ℝ → ℝ) (a τ : ℝ) : Fin 3 → GridBox
  | 0 => ⟨55 / 2, 20 - 40 / 3 * (1 - 41 / 195), 6,
      40 / 3 * (3 / 8 - 41 / 195)⟩
  | 1 => ⟨20 - 25 / 2 * a, 20 - handleHalf r τ, 25 * a, 2 * handleHalf r τ⟩
  | 2 => ⟨55 / 2, 20 + 40 / 3 * (1 - 3 / 8), 11 / 2, 40 / 3 * (3 / 8 - 3 / 20)⟩

/-- **The curves and rectangles of the picture.** -/
def pictureCurves (r : ℝ → ℝ) (q : Bool → ℝ → ℝ) (a τ : ℝ) : PlanarCurves handleGraph :=
  gridCurves handleGraph (fun i s => (picturePoint r q τ i s).1)
    (fun i s => (picturePoint r q τ i s).2) (pictureBox r a τ)

end DefectTQFT.FRS

end

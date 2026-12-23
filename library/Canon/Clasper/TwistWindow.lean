/-
The pictures of a straight and of a half-twisted band, after Habiro, Claspers and finite type
invariants of links, §4.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The window of a half-twist

## Main definitions

* `Clasper.twistWindow`: the open cylinder in which a half-twist takes place.
* `Clasper.straightStrip`, `Clasper.twistedStrip`: the band in the window before and after the
  half-twist.
-/

noncomputable section

namespace Clasper

/-- The open cylinder of the points of height less than `1` in absolute value over the open unit
disc. -/
def twistWindow : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ ‖p.2‖ < 1}

/-- The straight strip along the axis of the window: at every height the segment from `-1/2` to
`1/2` of the real axis. -/
def straightStrip : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ p.2.im = 0 ∧ |p.2.re| ≤ 1 / 2}

/-- The half-twisted strip: at the height `t` the segment of the straight strip turned through
the angle `π · σ(t)`, where the smooth step `σ` is `0` up to `t = -1/2` and `1` from `t = 1/2`
on.  Near both ends of the window it is the straight strip. -/
def twistedStrip : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ ∃ r : ℝ, |r| ≤ 1 / 2 ∧ p.2 = (r : ℂ) *
    Complex.exp ((Real.pi * Real.smoothTransition (p.1 + 1 / 2) : ℝ) * Complex.I)}

end Clasper

/-
The rounded drawn closure, read along and across the braid.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DrawnClosure
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints

/-!
# Rounded closures

The closure of a braid word on `r` strands, drawn downwards and rounded, seen along the braid
(`alongBraid`, centred) and across it (the first coordinate): the braid runs forwards no steeper
than the diagonal, the returns run backwards, the sides run up on the right and down on the left,
and the two upper corners of each return are monotone turns.  The return of the slot `p₀` is the
only part higher than `2 r - 7 / 8`.

## Main definitions

* `FloerLinks.Sweep.alongBraid`: the place along the braid.
* `FloerLinks.Sweep.IsTopTurn`: an upper corner of a return.
* `FloerLinks.Sweep.IsRoundedClosure`: rounded closures.

This file contains helper definitions only.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ} (w : List (Fin (r - 1) × Bool)) (K : Link (𝓡 3) Space n)

/-- The place of a point along the braid, from its middle. -/
def alongBraid (j : Fin n) (θ : ℝ) : ℝ := -(K j θ 1) - w.length

/-- Half the length of the drawn closure. -/
def halfLength : ℝ := w.length + r

/-- The side of a corner: one on the right, minus one on the left. -/
def sideSign (right : Bool) : ℝ := if right then 1 else -1

/-- On `[a, b]` the component turns over the upper corner of the return `p` on a side: on the
right from upwards to backwards, on the left from backwards to downwards, bending one way. -/
structure IsTopTurn (right : Bool) (p : Fin r) (j : Fin n) (a b : ℝ) : Prop where
  /-- The interval is one. -/
  lt : a < b
  /-- It lies near the corner along the braid. -/
  near_along : ∀ θ ∈ Icc a b,
    |alongBraid w K j θ - sideSign right * (halfLength w - (p : ℕ))| ≤ 1 / 4
  /-- It lies near the corner across. -/
  near_across : ∀ θ ∈ Icc a b, |K j θ 0 - (2 * (r : ℝ) - (p : ℕ))| ≤ 1 / 8
  /-- It does not run forwards. -/
  backwards : ∀ θ ∈ Icc a b, deriv (alongBraid w K j) θ ≤ 0
  /-- It rises on the right and falls on the left. -/
  vertical : ∀ θ ∈ Icc a b, 0 ≤ sideSign right * deriv (fun t => K j t 0) θ
  /-- It moves. -/
  moves : ∀ θ ∈ Icc a b, deriv (alongBraid w K j) θ ≠ 0 ∨ deriv (fun t => K j t 0) θ ≠ 0
  /-- It bends towards the braid along it, on either side. -/
  bend_along : ∀ θ ∈ Icc a b, sideSign right * deriv (deriv (alongBraid w K j)) θ ≤ 0
  /-- It bends down. -/
  bend_across : ∀ θ ∈ Icc a b, deriv (deriv fun t => K j t 0) θ ≤ 0
  /-- Its ends are straight. -/
  ends : if right then deriv (alongBraid w K j) a = 0 ∧ deriv (fun t => K j t 0) b = 0
    else deriv (fun t => K j t 0) a = 0 ∧ deriv (alongBraid w K j) b = 0

/-- The rounded closure with the component `c₀` through the slot `p₀`, the turns `turnOf` at the
upper corners, and the parameters `T` of the side, turn, top, turn, side of that slot. -/
structure IsRoundedClosure (p₀ : Fin r) (c₀ : Fin n) (turnOf : Bool → Fin r → Fin n × ℝ × ℝ)
    (T : Fin 6 → ℝ) : Prop where
  /-- The slot is the outermost. -/
  slot_zero : (p₀ : ℕ) = 0
  /-- The point is within the closure along it. -/
  along_le : ∀ j θ, |alongBraid w K j θ| ≤ halfLength w
  /-- It is within the closure across. -/
  across_mem : ∀ j θ, 0 ≤ K j θ 0 ∧ K j θ 0 ≤ 2 * r
  /-- The heights are small. -/
  height_le : ∀ j θ, |K j θ 2| ≤ 1
  /-- The double points are the crossings, at their places. -/
  double : ∀ j θ, IsDouble K (K j θ) → ∃ c : Fin w.length,
    K j θ 1 = -(2 * ((c : ℕ) : ℝ) + 1 / 2) ∧ K j θ 0 = ((w.get c).1.1 : ℝ) + 1 / 2
  /-- The ways to run. -/
  runs : ∀ j θ,
    (0 < deriv (alongBraid w K j) θ ∧
      |deriv (fun t => K j t 0) θ| ≤ deriv (alongBraid w K j) θ) ∨
    (1 / 2 ≤ alongBraid w K j θ ∧ 0 ≤ deriv (alongBraid w K j) θ ∧
      0 ≤ deriv (fun t => K j t 0) θ ∧
      (deriv (alongBraid w K j) θ ≠ 0 ∨ deriv (fun t => K j t 0) θ ≠ 0)) ∨
    (alongBraid w K j θ ≤ -(1 / 2) ∧ 0 ≤ deriv (alongBraid w K j) θ ∧
      deriv (fun t => K j t 0) θ ≤ 0 ∧
      (deriv (alongBraid w K j) θ ≠ 0 ∨ deriv (fun t => K j t 0) θ ≠ 0)) ∨
    ((r : ℝ) ≤ K j θ 0 ∧ deriv (alongBraid w K j) θ < 0 ∧ deriv (fun t => K j t 0) θ = 0) ∨
    ∃ right p, (turnOf right p).1 = j ∧ ∃ z : ℤ,
      θ + z * (2 * Real.pi) ∈ Icc (turnOf right p).2.1 (turnOf right p).2.2
  /-- The turns. -/
  turn : ∀ right p,
    IsTopTurn w K right p (turnOf right p).1 (turnOf right p).2.1 (turnOf right p).2.2
  /-- The right turn of the slot. -/
  turn_right : turnOf true p₀ = (c₀, T 1, T 2)
  /-- The left turn of the slot. -/
  turn_left : turnOf false p₀ = (c₀, T 3, T 4)
  /-- The stretches of the slot are in order, in one period. -/
  ordered : T 0 < T 1 ∧ T 1 < T 2 ∧ T 2 < T 3 ∧ T 3 < T 4 ∧ T 4 < T 5 ∧ T 5 < T 0 + 2 * Real.pi
  /-- The right side runs up at the end of the closure. -/
  right_side : ∀ θ ∈ Icc (T 0) (T 1),
    alongBraid w K c₀ θ = halfLength w ∧ 0 < deriv (fun t => K c₀ t 0) θ
  /-- It reaches from low to high. -/
  right_ends : K c₀ (T 0) 0 ≤ 1 / 4 ∧ 2 * (r : ℝ) - 1 / 8 ≤ K c₀ (T 1) 0
  /-- The top is straight and runs backwards. -/
  top : ∀ θ ∈ Icc (T 2) (T 3), K c₀ θ 0 = 2 * r ∧ deriv (alongBraid w K c₀) θ < 0
  /-- The left side runs down at the start of the closure. -/
  left_side : ∀ θ ∈ Icc (T 4) (T 5),
    alongBraid w K c₀ θ = -halfLength w ∧ deriv (fun t => K c₀ t 0) θ < 0
  /-- It reaches from high to low. -/
  left_ends : 2 * (r : ℝ) - 1 / 8 ≤ K c₀ (T 4) 0 ∧ K c₀ (T 5) 0 ≤ 1 / 4
  /-- The slot is flat. -/
  flat : ∀ θ ∈ Icc (T 0) (T 5), K c₀ θ 2 = 0
  /-- The rest is lower. -/
  low : ∀ j θ, (∀ z : ℤ, j ≠ c₀ ∨ θ + z * (2 * Real.pi) ∉ Icc (T 0) (T 5)) →
    K j θ 0 ≤ 2 * (r : ℝ) - 7 / 8

end FloerLinks.Sweep

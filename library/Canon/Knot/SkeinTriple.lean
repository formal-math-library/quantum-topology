/-
Skein triples of oriented links in an oriented 3-manifold.
-/
import Canon.Knot.Basic
import Canon.Knot.Standard
import Canon.Skein.Module

/-!
# Skein triples of oriented links in an oriented 3-manifold

Three oriented links `L₊`, `L₋`, `L₀` of an oriented 3-manifold `M` form a skein triple when they
are the same outside a ball, in which they show a positive crossing, the negative crossing with
the same shadow, and the smoothing that respects the orientations.  The ball is an oriented
coordinate ball of `M` (`Skein.IsOrientedBall`), and the three pictures are standard pictures in
`ℝ³`, with coordinates `(x, y, z)`:

* the positive crossing: a strand along the `x`-axis, run through in the direction of
  increasing `x` and raised to the height `Skein.hill x` near the origin, passing over a strand
  along the `y`-axis, run through in the direction of increasing `y` and lowered to the height
  `-Skein.hill y`;
* the negative crossing: its mirror image in the plane `z = 0`, with the same directions;
* the smoothing: two arcs of the plane `z = 0`, one from the negative `x`-axis to the positive
  `y`-axis and one from the negative `y`-axis to the positive `x`-axis.

## Main definitions

* `Knot.overArc`, `Knot.underArc`: the two strands of the standard positive crossing.
* `Knot.crossingArcs`, `Knot.smoothingArcs`: the standard crossing and its smoothing, as sets.
* `Knot.IsSkeinTriple o L₊ L₋ L₀`: the three oriented links form a skein triple.
* `Knot.IsTrivialKnot o T`: the knot `T` is a standard circle in an oriented coordinate ball.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The upper strand of the standard positive crossing of `ℝ³`: the curve
`t ↦ (t, 0, Skein.hill t)`, which runs along the first axis in the direction of increasing first
coordinate and rises to the height `1` over the origin. -/
def overArc (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, 0, Skein.hill t]

/-- The lower strand of the standard positive crossing of `ℝ³`: the curve
`t ↦ (0, t, -Skein.hill t)`, which runs along the second axis in the direction of increasing
second coordinate and sinks to the height `-1` under the origin. -/
def underArc (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, t, -Skein.hill t]

/-- The standard crossing of `ℝ³`, as a set: the union of the images of `Knot.overArc` and of
`Knot.underArc`. -/
def crossingArcs : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = Skein.hill (p 0)} ∪ {p | p 0 = 0 ∧ p 2 = -Skein.hill (p 1)}

/-- The standard smoothing of the standard crossing of `ℝ³`, as a set: the two arcs
`y - x = Skein.smoothAbs (x + y)` and `y - x = -Skein.smoothAbs (x + y)` of the plane `z = 0`.
The first arc joins the negative `x`-axis to the positive `y`-axis, and the second joins the
negative `y`-axis to the positive `x`-axis; where `(x + y)² ≥ 2` the two arcs are the coordinate
axes. -/
def smoothingArcs : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |p 1 - p 0| = Skein.smoothAbs (p 0 + p 1)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The oriented links `Lp`, `Lm`, `L0` of the oriented manifold `M` form a skein triple
`(L₊, L₋, L₀)`: there is an oriented coordinate ball `φ` of `M` such that

* `L₊` meets the image of the standard ball in the image of the standard crossing, and runs
  through its two strands in their own directions: a component of `L₊` follows the upper strand
  `φ (Knot.overArc t)` and a component follows the lower strand `φ (Knot.underArc t)`, each with
  a positive speed `c`, `d` in the parameter `t ∈ [-3, 3]`;
* `L₋` is `L₊` with the two strands exchanged in height: it has the same parametrization as `L₊`
  outside the ball, and on the two strands it follows the mirror images
  `φ (Knot.mirrorMap (Knot.overArc t))` and `φ (Knot.mirrorMap (Knot.underArc t))`,
  the reflection `Knot.mirrorMap` being `(x, y, z) ↦ (x, y, -z)`;
* `L₀` is `L₊` with the crossing smoothed: it meets the image of the standard ball in the image
  of the standard smoothing, it is the same set as `L₊` outside, and at every common point
  outside the ball it has the direction of `L₊`.

In the ball, seen from the side of positive third coordinate, `L₊` shows a positive crossing and
`L₋` a negative one, for the right-hand rule.  The link `L₋` is parametrized as `L₊` outside the
ball; the ball is a coordinate cube. -/
def IsSkeinTriple (o : Manifold.Orientation I M) {n m : ℕ} (Lp Lm : Link I M n)
    (L0 : Link I M m) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧
    (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
        Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
      ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
        Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
    Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
    (∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) ∧
    L0.carrier ∩ φ '' Skein.standardBall = φ '' (smoothingArcs ∩ Skein.standardBall) ∧
    L0.carrier \ φ '' Skein.standardBall = Lp.carrier \ φ '' Skein.standardBall ∧
    ∀ k u i s, L0 k u = Lp i s → Lp i s ∉ φ '' Skein.standardBall →
      ∃ r : ℝ, 0 < r ∧
        mfderiv 𝓘(ℝ, ℝ) I (L0 k) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) I (Lp i) s (1 : ℝ)

/-- The knot `T` of the oriented manifold `M` is a trivial knot: it is the image of the standard
unknot of `ℝ³`, the unit circle of the plane `z = 0`, under an oriented coordinate ball of `M`,
with the parametrization of `Knot.unknot`. -/
def IsTrivialKnot (o : Manifold.Orientation I M) (T : Link I M 1) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧ ∀ t, T 0 t = φ (unknot 0 t)

end Knot

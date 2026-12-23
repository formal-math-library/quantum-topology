/-
Braids among the oriented tangles of a square and the closure of an oriented tangle in the
annulus, after Aiston and Morton, Idempotents of Hecke algebras of type A, section 2.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Skein.Planar.Tangle

/-!
# Oriented tangles of the square and their closures

The square with `n` marked points on its upper and on its lower side is drawn as the rectangle
`[0, n + 1] × [0, 1]`. A tangle there runs from the upper points to the lower ones. The wiring of
the square into an annulus bends the rectangle onto the upper half of the annulus and closes it by
`n` half circles in the lower half.

## Main definitions

* `Homfly.NTangle n`: the framed tangles over the square.
* `Homfly.NTangle.IsBraid`: the braids among them.
* `Homfly.NTangle.IsClosure`: a tangle over the annulus is the closure of a tangle over the square.
-/

noncomputable section

namespace Homfly

open Set Metric

/-- The marked points `(j + 1, 1)` on the upper side of the square. -/
def squareTop (n : ℕ) : Set ℂ :=
  range fun j : Fin n => (⟨(j : ℝ) + 1, 1⟩ : ℂ)

/-- The marked points `(j + 1, 0)` on the lower side of the square. -/
def squareBottom (n : ℕ) : Set ℂ :=
  range fun j : Fin n => (⟨(j : ℝ) + 1, 0⟩ : ℂ)

/-- The framed tangles over the square with `n` inputs on the upper side and `n` outputs on the
lower side. -/
abbrev NTangle (n : ℕ) : Type :=
  {L // IsSurfaceTangle (PlanarAlgebra.standardBox n) (squareTop n) (squareBottom n) L}

/-- The oriented `n`-tangle `T` over the square is an `n`-string braid: it has no closed curves,
every arc runs monotonically downwards from the upper side to the lower one, and at every point
its parallel is, up to the direction of the arc, the blackboard one.

See more: aiston-morton-idempotents-hecke p.3
See more: aiston-morton-idempotents-hecke p.4
See more: aiston-morton-idempotents-hecke p.4
Convention: an oriented n-tangle is the framed tangle over the square that a diagram presents with its blackboard parallel; blackboard means that the field is a positive multiple of the vertical plus a multiple of the velocity; downwards means that the second coordinate strictly decreases. -/
def NTangle.IsBraid {n : ℕ} (T : NTangle n) : Prop :=
  T.1.2.1 = 0 ∧ ∀ i, StrictAntiOn (fun t => (T.1.2.2.1 i).1 t 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧
      (T.1.2.2.1 i).2 t = a • vertical + b • deriv (T.1.2.2.1 i).1 t

/-- The annulus `1 ≤ |w| ≤ 3` of the plane. -/
def annulus : Set ℂ :=
  closedBall 0 3 \ ball 0 1

/-- The radius in the annulus of the line over `a` of the square with `n` marked points. -/
def closureRadius (n : ℕ) (a : ℝ) : ℝ :=
  1 + 2 * a / ((n : ℝ) + 1)

/-- The square bent onto the upper half of the annulus, keeping heights: `(a, b)` goes to the
point of radius `closureRadius n a` and angle `π b`. -/
def placeInAnnulus (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[closureRadius n (p 0) * Real.cos (Real.pi * p 1),
    closureRadius n (p 0) * Real.sin (Real.pi * p 1), p 2]

/-- The `j`-th closing arc: the lower half circle that leads from the `j`-th bottom point round to
the `j`-th top point, with vertical parallel. -/
def closingArc (n : ℕ) (j : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[closureRadius n ((j : ℝ) + 1) * Real.cos (-(Real.pi * s)),
    closureRadius n ((j : ℝ) + 1) * Real.sin (-(Real.pi * s)), 0]

/-- The tangle `L` over the annulus, which has no marked points, is the closure of the oriented
`n`-tangle `T`: the standard wiring takes a representative of the class of `T` to `L`, the square
being placed in the annulus and completed outside by `n` disjoint arcs that go round the annulus
from the bottom points to the top points with the same numbers.

See more: aiston-morton-idempotents-hecke p.5
See more: aiston-morton-idempotents-hecke p.5
Convention: the square is [0,n+1] × [0,1], bent onto the upper half of the annulus 1 ≤ |w| ≤ 3; closure is a relation with the tangles up to isotopy on the square side, so that the joins can be smooth; tangles stand for diagrams with blackboard parallel. -/
def NTangle.IsClosure {n : ℕ} (T : NTangle n)
    (L : {L // IsSurfaceTangle annulus ∅ ∅ L}) : Prop :=
  ∃ T' : NTangle n, Quot.mk (FramedCurves.Isotopic _) T' = Quot.mk _ T ∧
    L.1.points =
      (fun q => (placeInAnnulus n q.1, fderiv ℝ (placeInAnnulus n) q.1 q.2.1,
        fderiv ℝ (placeInAnnulus n) q.1 q.2.2)) '' T'.1.points ∪
      ⋃ j, framedPointsOn (closingArc n j) (fun _ => vertical) (Icc 0 1)

end Homfly

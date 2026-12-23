/-
The framed Homfly skein of a ball with inputs and outputs on its boundary sphere, after Aiston and
Morton, Idempotents of Hecke algebras of type A, sections 2 and 4.
-/
import Canon.Knot.BallTangle.Framed
import Canon.Knot.SkeinTriple
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# The framed Homfly skein of a ball

A framed oriented tangle is recorded by the set of its *framed points*: at each point of the
tangle, the positive multiples of the velocity together with the vectors that differ from a
positive multiple of the framing vector by a multiple of the velocity. This set does not depend
on the parametrisation or on the numbering of the components, and the two local relations of the
skein compare these sets inside and outside an oriented coordinate ball.

## Main definitions

* `Homfly.FramedCurves`: finitely many framed parametrised arcs and closed curves in `ℝ³`.
* `Homfly.FramedCurves.Isotopic`: deformation within an admissible class of framed curves.
* `Homfly.skeinRelators`: the crossing and framing relations inside a region of `ℝ³`.
* `Homfly.BallSkein`: the framed Homfly skein `S(B, P)` of a ball.
* `Homfly.BallSkein.mk`: the class of a framed tangle in `S(B, P)`.
-/

noncomputable section

namespace Homfly

open Set Metric
open scoped ContDiff

/-- Finitely many arcs, parametrised by `[0, 1]`, and closed curves, of period `1`, in three-space,
each paired with a field of vectors along it. No law is imposed here. -/
abbrev FramedCurves : Type :=
  Σ m n : ℕ, (Fin m → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3))) ×
    (Fin n → (ℝ → EuclideanSpace ℝ (Fin 3)) × (ℝ → EuclideanSpace ℝ (Fin 3)))

/-- The framed points of the curve `γ` with the field `f` over the parameters in `s`: the triples
of a point `γ t`, a positive multiple of the velocity there, and a positive multiple of `f t`
plus any multiple of the velocity. -/
def framedPointsOn (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ t ∈ s, ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
    q = (γ t, a • deriv γ t, e • f t + b • deriv γ t)}

namespace FramedCurves

/-- The framed points of all the curves. They determine the oriented curves and, at each point,
the side of the curve on which the parallel lies. -/
def points (L : FramedCurves) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (⋃ i, framedPointsOn (L.2.2.1 i).1 (L.2.2.1 i).2 (Icc 0 1)) ∪
    ⋃ j, framedPointsOn (L.2.2.2 j).1 (L.2.2.2 j).2 univ

/-- `L` and `L'` are isotopic within the class `Adm`: a smooth family of framed curves, in the
class at all times `u ∈ [0, 1]`, begins with the framed points of `L` and ends with those
of `L'`. -/
def Isotopic (Adm : FramedCurves → Prop) (L L' : {L // Adm L}) : Prop :=
  ∃ (m n : ℕ) (a af : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
    (c cf : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)),
    (∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.1 i p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => af p.1 i p.2) ∧
    (∀ j, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 j p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => cf p.1 j p.2) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, Adm ⟨m, n, fun i => (a u i, af u i), fun j => (c u j, cf u j)⟩) ∧
    points ⟨m, n, fun i => (a 0 i, af 0 i), fun j => (c 0 j, cf 0 j)⟩ = L.1.points ∧
    points ⟨m, n, fun i => (a 1 i, af 1 i), fun j => (c 1 j, cf 1 j)⟩ = L'.1.points

end FramedCurves

/-- The vertical vector `(0, 0, 1)`, which gives the blackboard framing of a diagram drawn in the
plane of the first two coordinates. -/
def vertical : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, 1]

/-- The standard positive crossing, both strands with their blackboard framing: the upper strand
runs in the direction of the first coordinate and the lower one in that of the second. -/
def positiveCrossing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn Knot.overArc (fun _ => vertical) univ ∪
    framedPointsOn Knot.underArc (fun _ => vertical) univ

/-- The standard negative crossing: the positive one with the two heights exchanged. -/
def negativeCrossing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn (fun t => Knot.mirrorMap (Knot.overArc t)) (fun _ => vertical) univ ∪
    framedPointsOn (fun t => Knot.mirrorMap (Knot.underArc t)) (fun _ => vertical) univ

/-- An arc of the oriented smoothing of the standard crossing, parametrised by the sum of its
first two coordinates: for `σ = 1` it leads from the negative first axis to the positive second
axis, for `σ = -1` from the negative second axis to the positive first axis. -/
def smoothingArc (σ : ℝ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(u - σ * Skein.smoothAbs u) / 2, (u + σ * Skein.smoothAbs u) / 2, 0]

/-- The oriented smoothing of the standard crossing, with the blackboard framing. -/
def orientedSmoothing :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn (smoothingArc 1) (fun _ => vertical) univ ∪
    framedPointsOn (smoothingArc (-1)) (fun _ => vertical) univ

/-- A field along the first axis that is vertical outside `[-1, 1]` and makes `k` full turns
there, in the sense of a right-handed screw: the blackboard framing of `k` positive curls, with
the curls pulled straight. -/
def twistFrame (k : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, -Real.sin (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2)),
    Real.cos (2 * Real.pi * k * Real.smoothTransition ((t + 1) / 2))]

/-- The straight strand along the first axis with `k` right-handed turns of its framing. -/
def twistedStrand (k : ℤ) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  framedPointsOn (fun t => !₂[t, 0, 0]) (twistFrame k) univ

/-- Inside the image of the standard cube under `φ` the curves `L` show the picture `P`, carried
over by `φ` and its differential. -/
def ShowsPicture (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (P : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (L : FramedCurves) : Prop :=
  L.points ∩ Prod.fst ⁻¹' (φ '' Skein.standardBall) =
    (fun q => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) ''
      (P ∩ Prod.fst ⁻¹' Skein.standardBall)

/-- Outside the image of the standard cube under `φ` the curves `L` and `L'` have the same framed
points. -/
def AgreeOff (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (L L' : FramedCurves) :
    Prop :=
  L.points \ Prod.fst ⁻¹' (φ '' Skein.standardBall) =
    L'.points \ Prod.fst ⁻¹' (φ '' Skein.standardBall)

/-- An oriented coordinate cube of three-space that lies in the region `U`. -/
def IsChartIn (U : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧ φ '' Skein.standardBall ⊆ U

variable {R : Type*} [CommRing R]

/-- The framed Homfly relations between isotopy classes of admissible framed curves, imposed in
the oriented coordinate cubes of the region `U`: `x⁻¹ D₊ - x D₋ - z D₀` for a crossing, and a
positive curl minus `x v⁻¹` times the straight strand. -/
def skeinRelators (U : Set (EuclideanSpace ℝ (Fin 3))) (Adm : FramedCurves → Prop) (x v : Rˣ)
    (z : R) : Set (Quot (FramedCurves.Isotopic Adm) →₀ R) :=
  {w | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Tp Tm Tz : {L // Adm L}), IsChartIn U φ ∧
      ShowsPicture φ positiveCrossing Tp ∧ ShowsPicture φ negativeCrossing Tm ∧
      ShowsPicture φ orientedSmoothing Tz ∧ AgreeOff φ Tp Tm ∧ AgreeOff φ Tp Tz ∧
      w = Finsupp.single (Quot.mk _ Tp) (↑x⁻¹ : R) - Finsupp.single (Quot.mk _ Tm) (↑x : R) -
        Finsupp.single (Quot.mk _ Tz) z} ∪
  {w | ∃ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T T' : {L // Adm L}), IsChartIn U φ ∧
      ShowsPicture φ (twistedStrand 1) T ∧ ShowsPicture φ (twistedStrand 0) T' ∧
      AgreeOff φ T T' ∧
      w = Finsupp.single (Quot.mk _ T) (1 : R) - Finsupp.single (Quot.mk _ T') ((x : R) * (v⁻¹ : Rˣ))}

/-- The framed curves of a framed tangle in a ball. -/
def FramedCurves.ofBallTangle {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {PI PO : Set (EuclideanSpace ℝ (Fin 3))} (T : Knot.FramedBallTangle c r PI PO) :
    FramedCurves :=
  ⟨T.arcs, T.circles, fun i => (T.arc i, T.arcFrame i), fun j => (T.circle j, T.circleFrame j)⟩

/-- The framed curves `L` form a framed tangle in the ball with the inputs `PI` and the outputs
`PO` whose parallel leaves each marked point `p` in the direction `ν p`, which is tangent to the
sphere at `p`. -/
def IsBallTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (PI PO : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (L : FramedCurves) : Prop :=
  ∃ T : Knot.FramedBallTangle c r PI PO, FramedCurves.ofBallTangle T = L ∧
    ∀ i, T.arcFrame i 0 = ν (T.arc i 0) ∧ T.arcFrame i 1 = ν (T.arc i 1) ∧
      inner ℝ (ν (T.arc i 0)) (T.arc i 0 - c) = 0 ∧ inner ℝ (ν (T.arc i 1)) (T.arc i 1 - c) = 0

/-- The Homfly skein `S(B, P)` of the ball `B` of centre `c` and radius `r` with the marked points
`P = PI ∪ PO` on its sphere: linear combinations of isotopy classes of framed oriented tangles in
`(B, P)` modulo the framed Homfly relations, which are imposed in every coordinate cube inside
`B`. The relations are `x⁻¹ D₊ - x D₋ = z D₀` and, for a positive curl, `D = x v⁻¹ D'` with `D'`
the curl removed. At each marked point `p` the parallel starts in the fixed direction `ν p`,
tangent to the sphere there.

See more: aiston-morton-idempotents-hecke p.9
See more: aiston-morton-idempotents-hecke p.9
See more: aiston-morton-idempotents-hecke p.5
Convention: B ≅ B³ is a round ball of ℝ³; only the two relations are imposed, so a circle beside the empty tangle is a normalisation apart; parallels have fixed directions ν at P along the sphere; Λ is a commutative ring, x, v units, z any; isotopy is a smooth family rel P; a curl is right-handed. -/
def BallSkein (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (PI PO : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x v : Rˣ) (z : R) : Type _ :=
  (Quot (FramedCurves.Isotopic (IsBallTangle c r PI PO ν)) →₀ R) ⧸
    Submodule.span R (skeinRelators (ball c r) (IsBallTangle c r PI PO ν) x v z)
deriving AddCommGroup, Module R

/-- The class in `S(B, P)` of a framed tangle whose parallel leaves the marked points in the
directions `ν` along the sphere. -/
def BallSkein.mk {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (x v : Rˣ) (z : R)
    (T : Knot.FramedBallTangle c r PI PO)
    (hT : ∀ i, T.arcFrame i 0 = ν (T.arc i 0) ∧ T.arcFrame i 1 = ν (T.arc i 1) ∧
      inner ℝ (ν (T.arc i 0)) (T.arc i 0 - c) = 0 ∧
        inner ℝ (ν (T.arc i 1)) (T.arc i 1 - c) = 0) :
    BallSkein c r PI PO ν x v z :=
  Submodule.Quotient.mk
    (Finsupp.single (Quot.mk _ ⟨FramedCurves.ofBallTangle T, T, rfl, hT⟩) 1)

end Homfly

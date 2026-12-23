/-
Lemmas only: the zero section and the shifted conormal of a knot, as one threefold.
-/
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.Phase
import Canon.Lemmas.BareCurves.PhaseTube
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusPoint
import Canon.Lemmas.FurtherProofs.SkeinCount.Wall

/-!
# The zero section and the shifted conormal of a knot

In the cotangent bundle of three-space curves have their boundary on the zero section and on the
shifted conormal of a knot.  Together they are a thickened surface with two parts, over a disc and
over a ring.  Each part bounds a four-chain, which consists of two sheets.

## Main definitions

* `BareCurves.IsConormalFrame K b g N N'`: the data of a shifted conormal.
* `BareCurves.phaseBrane K b g N N'`: the threefold.
* `BareCurves.zeroSheet ξ`, `BareCurves.conormalSheet K b g N N' r l`: the sheets of the chains.
* `BareCurves.phaseRoom`, `BareCurves.sheetHits f g u`: the number of hits of the curve `u` with a
  chain that consists of the sheets `f` and `g`.
* `BareCurves.flatPart R h`, `BareCurves.slopeField κ`: the part of the cotangent bundle that is
  also an open part of the resolved conifold.
* `BareCurves.tubeMap K N N' s β δ`: the standard tube near the knot.

This file contains definitions for lemmas only.
-/

open Homfly (shadow)
open KnotContact Manifold Set SkeinCount SkeinsOnBranes.Flat TopologicalSpace
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The shift `b`, the scale `g` of the fibres and the orthonormal frame `N`, `N'` of the normal
planes of the knot `K` are the data of a shifted conormal; with the direction of the knot the frame
is negative. -/
structure IsConormalFrame (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space) : Prop
    extends IsSpaceFrame K N N' where
  contDiff_shift : ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ g
  periodic_shift : b.Periodic (2 * Real.pi) ∧ g.Periodic (2 * Real.pi)
  shift_pos : ∀ t, 0 < b t ∧ 0 < g t
  det_neg : ∀ t, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![deriv (K 0) t, N t, N' t] < 0

/-- A disc and a ring. -/
def phaseRegion : Set ℂ :=
  {w | ‖w‖ < 1 / 2 ∨ ‖w‖ ∈ Ioo 1 2}

/-- The parts over the disc and over the ring. -/
def phasePart (p : R3) : Fin 2 :=
  if ‖shadow p‖ < 3 / 4 then 0 else 1

/-- The thickened disc as three-space. -/
def discPoint (p : R3) : Space :=
  !₂[p 0 / √(1 / 4 - ‖shadow p‖ ^ 2), p 1 / √(1 / 4 - ‖shadow p‖ ^ 2), p 2]

variable (K : SpaceKnot) (b g : ℝ → ℝ) (N N' : ℝ → Space)

/-- Covectors near the shifted conormal, for `x = (θ, v)`: at the point `K θ + c N θ` the covector
with the values `g v` on the frame `N`, `N'` and the value `b + q` on the vector `K' + l c N'`. For
`c = q = 0` these are the points of the shifted conormal. -/
def conormalPoint (c l q : ℝ) (x : ℝ × ℂ) : Phase :=
  let w := deriv (K 0) x.1 + (l * c) • deriv N x.1
  let y := (g x.1 * x.2.re) • N x.1 + (g x.1 * x.2.im) • N' x.1
  (K 0 x.1 + c • N x.1,
    y + ((b x.1 + q - ⟪y, w⟫) / ⟪deriv (K 0) x.1, w⟫) • deriv (K 0) x.1)

/-- The zero section and the shifted conormal of a knot, as a thickened surface. -/
def phaseBrane (m : thickening phaseRegion) : Phase :=
  if phasePart m.1 = 0 then (discPoint m.1, 0) else
    conormalPoint K b g N N' 0 0 0 (torusCoord 0 m.1)

/-- A sheet over the zero section, in the direction of the covectors `ξ`. -/
def zeroSheet (ξ : Space → Space) {U : Opens R3} (p : wall U) : Phase :=
  (discPoint (edgeInv p.1), p.1.1 0 • ξ (discPoint (edgeInv p.1)))

/-- A sheet over the shifted conormal, in the direction `r • N` of the base. -/
def conormalSheet (r l : ℝ) {U : Opens R3} (p : wall U) : Phase :=
  conormalPoint K b g N N' (r * p.1.1 0 / √(1 + p.1.1 0 ^ 2)) l (p.1.1 0 ^ 2)
    (torusCoord 0 (edgeInv p.1))

/-- The displacements of the sheets over the shifted conormal are bounded. -/
theorem abs_displacement_le (r t : ℝ) : |r * t / √(1 + t ^ 2)| ≤ |r| := by
  have h1 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_mul, abs_of_pos h1, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by linarith)) (abs_nonneg r)

/-- The cotangent bundle of three-space as six-space, with the orientation of the almost complex
structures `∂_x ↦ -f ∂_y`. -/
def phaseRoom (q : Phase) : Room :=
  (!₂[q.1 0, -q.2 0], !₂[q.1 1, -q.2 1, q.1 2, -q.2 2])

/-- The number of hits of the curve `u` with the chain that consists of the sheets `f` and `g`. -/
def sheetHits {U : Opens R3} (f g : wall U → Phase) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] (u : S → Phase) : ℤ :=
  hitNumber ((halfOrientation.restrictOpens (wall U)).sum (halfOrientation.restrictOpens (wall U)))
    univ (phaseRoom ∘ u) (phaseRoom ∘ Sum.elim f g)

/-- The covectors `y` with `|y| > h` at the points `x` with `|x| < R`. -/
def flatPart (R h : ℝ) : Opens Phase :=
  ⟨{q | ‖q.1‖ < R ∧ h < ‖q.2‖}, (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_const continuous_snd.norm)⟩

/-- The almost complex structure `∂_x ↦ -κ |y| ∂_y`. -/
def slopeField (κ : ℝ) {U : Opens Phase} : EndoField Phase U := fun q =>
  slopeStructure (κ * ‖q.1.2‖)

/-- The standard tube near the knot `K`: the coordinates `BareCurves.tubePoint` after a scaling of
the fibres by `s`, with the second circle at the shift `β`. -/
def tubeMap (s β δ : ℝ) (z : tube) : Phase :=
  let q := tubePoint K N N' 1 ![(‖z.1 0‖ ^ (s * β / Real.log 2 - 1) : ℝ) * z.1 0, δ * z.1 1,
    δ * z.1 2]
  (q.1, s⁻¹ • q.2)

end BareCurves

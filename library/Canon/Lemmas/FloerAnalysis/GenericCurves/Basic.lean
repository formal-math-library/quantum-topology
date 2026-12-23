/-
Flat crossings of two families of circles, motions of the circles near them, and the linearised
equation of a strip for a field.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Flat crossings and motions of circles

For generic circles on a Riemann surface all discs of the symmetric product are regular for the
complex structure itself.  To see this the circles are made straight near their crossings, in one
holomorphic chart, with an angle that is not a rational multiple of `π`; then those of the first
family are moved vertically near points that tend to the crossings.

## Main definitions

* `FloerAnalysis.GenericCurves.shift`: the map of a surface that adds a function in a chart.
* `FloerAnalysis.GenericCurves.motion`: the vertical motions near a crossing.
* `FloerAnalysis.GenericCurves.IsFlat`: flat crossings.
* `FloerAnalysis.GenericCurves.linearExpr`: the linearised equation of a strip.
* `FloerAnalysis.GenericCurves.onePoint`, `FloerAnalysis.GenericCurves.coordinate`,
  `FloerAnalysis.GenericCurves.moveIn`: tuples with one point in a disc, its coordinate, and the
  tuple with this point moved.
* `FloerAnalysis.GenericCurves.localPoly`, `FloerAnalysis.GenericCurves.IsCleanPoint`,
  `FloerAnalysis.GenericCurves.IsCleanAt`: the local equation of the curve of a disc, and its
  smoothness.
-/

open Complex Metric Set HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A bump function of the plane at the point `1`. -/
def bump : ContDiffBump (1 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The vertical motion in the disc of radius one about `c` near the point at the distance
`2 ^ (-n - 1)` on the horizontal diameter, on the right for `ε = 1` and on the left for
`ε = -1`. -/
def motion (c : ℂ) (ε : ℤˣ) (n : ℕ) (z : ℂ) : ℂ :=
  bump ((ε : ℤ) * 2 ^ (n + 1) * (z - c)) * I

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

open Classical in
/-- The map of a surface that adds, in the chart `φ`, the value of `h` to the coordinate of every
point of its domain. -/
def shift (φ : OpenPartialHomeomorph S ℂ) (h : ℂ → ℂ) (p : S) : S :=
  if p ∈ φ.source then φ.symm (φ p + h (φ p)) else p

/-- The common points of the circles of two families. -/
def crossings (a b : Fin d → Circle → S) : Set S :=
  Manifold3.circleSet a ∩ Manifold3.circleSet b

/-- The holomorphic chart `φ` makes two families of circles *flat* at their crossings: in the disc
of radius one about each crossing the circles of the first family are the horizontal diameter and
those of the second the diameter at the angle of one radian. -/
structure IsFlat [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] (a b : Fin d → Circle → S)
    (φ : OpenPartialHomeomorph S ℂ) : Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S
  mem_source : ∀ p ∈ crossings a b, p ∈ φ.source
  closedBall_subset : ∀ p ∈ crossings a b, closedBall (φ p) 1 ⊆ φ.target
  disjoint : (crossings a b).PairwiseDisjoint fun p => closedBall (φ p) 1
  fst : ∀ p ∈ crossings a b, ∀ z ∈ closedBall (φ p) 1,
    φ.symm z ∈ Manifold3.circleSet a ↔ (z - φ p).im = 0
  snd : ∀ p ∈ crossings a b, ∀ z ∈ closedBall (φ p) 1,
    φ.symm z ∈ Manifold3.circleSet b ↔ ((z - φ p) * exp (-I)).im = 0

/-- The unordered tuples with exactly one point in the closed disc of radius `r` about `c` in the
chart `φ`, this point being in the open disc. -/
def onePoint (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (d : ℕ) :
    Set (SymmetricProductSpace S d) :=
  {s | ∃ p t, points s = p ::ₘ t ∧ p ∈ φ.source ∧ ‖φ p - c‖ < r ∧
    ∀ q ∈ t, q ∈ φ.source → r < ‖φ q - c‖}

open Classical in
/-- The sum of the coordinates, with respect to `c`, of the points of a tuple in the disc of radius
`r` about `c`. -/
def coordinate (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (s : SymmetricProductSpace S d) :
    ℂ :=
  ((points s).map fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p - c else 0).sum

open Classical in
/-- The tuple with the points in the disc of radius `r` about `c` moved by `z`. -/
def moveIn (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (z : ℂ)
    (s : SymmetricProductSpace S d) : SymmetricProductSpace S d :=
  SymmetricProductSpace.map (shift φ fun w => if ‖w - c‖ < r then z else 0) s

open Classical in
/-- The monic polynomial whose roots are the coordinates of the points of a tuple in the disc of
radius `r` about `c` in the chart `φ`. -/
def localPoly (φ : OpenPartialHomeomorph S ℂ) (c : ℂ) (r : ℝ) (s : SymmetricProductSpace S d)
    (z : ℂ) : ℂ :=
  ((points s).map fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then z - φ p else 1).prod

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- At the parameter `ζ₀` the curve swept out by the tuples `v ζ` is smooth at the point `p`, and if
this is the point `z` its sheet over the parameters is simple and moves with non-zero speed.  The
curve is the zero set of the local polynomial. -/
def IsCleanPoint (z : S) (v : ℂ → SymmetricProductSpace S d) (ζ₀ : ℂ) (p : S) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∃ (c : ℂ) (r : ℝ),
    closedBall c r ⊆ φ.target ∧ p ∈ φ.source ∧ ‖φ p - c‖ < r ∧
    (∀ q ∈ points (v ζ₀), q ∈ φ.source → ‖φ q - c‖ ≠ r) ∧
    ∃ F : ℂ × ℂ →L[ℂ] ℂ,
      HasFDerivAt (fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) F (ζ₀, φ p) ∧ F ≠ 0 ∧
        (p = z → F (1, 0) ≠ 0 ∧ F (0, 1) ≠ 0)

/-- At the parameter `ζ₀` the curve swept out by the tuples `v ζ` is smooth, and where it meets the
point `z` its sheet over the parameters is simple and moves with non-zero speed. -/
def IsCleanAt (z : S) (v : ℂ → SymmetricProductSpace S d) (ζ₀ : ℂ) : Prop :=
  ∀ p ∈ points (v ζ₀), IsCleanPoint z v ζ₀ p

/-- The linearised equation of a strip with the section `ξ` in the chart family `Φ`, at the point
`q`, for the field `σ`. -/
def linearExpr {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ σ : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ) : Fin d → ℂ :=
  fderiv ℝ σ q (1, 0) + GLUB.chartA Φ J (q, ξ q) (fderiv ℝ σ q (0, 1)) +
    fderiv ℝ (fun v => GLUB.chartA Φ J (q, v)) (ξ q) (σ q) (fderiv ℝ ξ q (0, 1)) +
    fderiv ℝ (fun v => GLUB.chartB Φ J (q, v)) (ξ q) (σ q)

end FloerAnalysis.GenericCurves

/-
Rotations of the normal planes of curves with a band or a hole at a node.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.Transport
import Canon.Lemmas.BareCurves.Nodes

/-!
# Rotations over thin parts

Let holomorphic curves with a band, or with a hole, tend to a curve with a node.  Rotations of the
normal planes of the limit curve that are constant near the node extend to rotations of the normal
planes of these curves, which over the thin parts are given by a model.

## Main definitions

* `BareCurves.chartVector`: the coordinates of tangent vectors.
* `BareCurves.IsPositiveAt o i φ x`: positive coordinates.
* `BareCurves.Band.Turns N W`, `BareCurves.Hole.Turns N W`: the rotations for the model `N`, `W`.
* `BareCurves.IsAdaptedAt J u i p₀ I f`: rotations adapted to frames, for a node at `p₀`.
* `BareCurves.Band.IsPolar n h h'`, `BareCurves.Hole.IsPolar n h`: fields with poles at the node.

This file contains definitions for lemmas only.
-/

open ComplexConjugate Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

/-- The tangent vectors at the point `x` in the coordinates `φ`. -/
def chartVector (φ : X → Fin 3 → ℂ) (x : X) : E →L[ℝ] (Fin 3 → ℂ) :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ x

/-- At the point `x` the coordinates `φ`, in which the threefold `i` is `ℝ³`, are positive. -/
def IsPositiveAt (o : Manifold.Orientation (𝓡 3) M) (i : M → X) (φ : X → Fin 3 → ℂ) (x : X) :
    Prop :=
  ∃ (m : M) (a : Fin 3 → EuclideanSpace ℝ (Fin 3)), i m = x ∧
    (∀ k, chartVector (E := E) φ x (threefoldDeriv i m (a k)) = Pi.single k 1) ∧
      HasFrameSign o m (a 0) (a 1) (a 2) 1

/-- Rotations of the normal planes of the curves `B.curve r` with a band, for `r = e ^ 2`, and of
the curve `u`.  Near the node the rotation along `u` turns the field with the coordinates
`(-1, 1, 0)` to `(0, 0, 1)`.  It is transported to the curves, where over the band it is given by
`N`; there `term e` is given by `W`. -/
structure Band.Turns (B : Band J' i t₀ u) (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) where
  /-- The radius of the half discs. -/
  size : ℝ
  /-- The rotation along `u`. -/
  limit : u.carrier → E →L[ℝ] E
  /-- Transport to the curves. -/
  transport : ℝ → u.carrier → E →L[ℝ] E
  /-- The inverse of the transport. -/
  transportInv : ℝ → u.carrier → E →L[ℝ] E
  /-- The rotations along the curves. -/
  turn : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] E
  /-- The terms of order zero. -/
  term : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E
  size_pos : 0 < size
  size_lt : size < B.radius
  isBoundaryRotation_limit : IsBoundaryRotation (J' t₀) i u.toFun limit
  limit_left : ∀ a ∈ halfDisc size, ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.left a)) v
    chartVector (B.chart 0) (u.toFun (B.left a)) (limit (B.left a) v) =
      z 1 • ![0, 0, 1] - z 2 • ![-1, 1, 0]
  limit_right : ∀ b ∈ halfDisc size, ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.right b)) v
    chartVector (B.chart 0) (u.toFun (B.right b)) (limit (B.right b) v) =
      -(z 0 • ![0, 0, 1] + z 2 • ![-1, 1, 0])
  isTransport : ∀ ρ > 0, IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
    {x | ∀ a ∈ halfDisc ρ, x ≠ B.left a ∧ x ≠ B.right a} transport transportInv
  transport_left : ∀ᶠ e in 𝓝 0, ∀ a ∈ halfDisc size, a ≠ 0 → e ^ 2 ≤ size * ‖a‖ → ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.left a)) v
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) (transport e (B.left a) v) =
      (z 0 + z 1) • ![1, e ^ 2 / a ^ 2, 0] + z 1 • ![-1, 1, 0] + z 2 • ![0, 0, 1]
  transport_right : ∀ᶠ e in 𝓝 0, ∀ b ∈ halfDisc size, b ≠ 0 → e ^ 2 ≤ size * ‖b‖ → ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.right b)) v
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.right b)) (transport e (B.right b) v) =
      (z 0 + z 1) • ![e ^ 2 / b ^ 2, 1, 0] - z 0 • ![-1, 1, 0] + z 2 • ![0, 0, 1]
  isBoundaryRotation : ∀ᶠ e in 𝓝[>] 0,
    IsBoundaryRotation (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (turn e)
  term_mem : ∀ᶠ e in 𝓝[>] 0, term e ∈ bundlePotentials (J' (B.time (e ^ 2)))
    (B.curve (e ^ 2)).toFun fun p => -(turn e p).comp (turn e p)
  turn_map : ∀ ρ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ x, (∀ a ∈ halfDisc ρ, x ≠ B.left a ∧ x ≠ B.right a) →
    (∀ v, turn e (B.map (e ^ 2) x) (transport e x v) = transport e x (limit x v)) ∧
      term e (B.map (e ^ 2) x) = 0
  turn_left : ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ halfDisc size, e ^ 2 < size * ‖a‖ → ∀ v,
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
        (turn e (B.map (e ^ 2) (B.left a)) v) =
      N (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) v)
  -- a tangent vector `d` of the curve has the coordinates `c • (1, e ^ 2 / a ^ 2, 0)`
  term_left : ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ halfDisc size, e ^ 2 < size * ‖a‖ → ∀ v d,
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
        (term e (B.map (e ^ 2) (B.left a)) v d) =
      (conj (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a))
        (curveDeriv (E := E) (B.curve (e ^ 2)).toFun (B.map (e ^ 2) (B.left a)) d) 0) / e : ℂ) •
          W (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.left a)) v)

/-- Rotations of the normal planes of the curves `B.curve r` with a hole, for `r = e ^ 2`, and of
the curve `u`.  Near the node the rotation along `u` turns the field with the coordinates
`(1, i, 0)` to `(0, 0, 1)`.  It is transported to the curves, where over the thin part it is given
by `N`; there `term e` is given by `W`. -/
structure Hole.Turns (B : Hole J' i t₀ u) (N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) where
  /-- The radius of the disc. -/
  size : ℝ
  /-- The rotation along `u`. -/
  limit : u.carrier → E →L[ℝ] E
  /-- Transport to the curves. -/
  transport : ℝ → u.carrier → E →L[ℝ] E
  /-- The inverse of the transport. -/
  transportInv : ℝ → u.carrier → E →L[ℝ] E
  /-- The rotations along the curves. -/
  turn : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] E
  /-- The terms of order zero. -/
  term : ∀ e : ℝ, (B.curve (e ^ 2)).carrier → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E
  size_pos : 0 < size
  size_lt : size < B.radius
  isBoundaryRotation_limit : IsBoundaryRotation (J' t₀) i u.toFun limit
  limit_disc : ∀ a ∈ ball (0 : ℂ) size, ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.disc a)) v
    chartVector (B.chart 0) (u.toFun (B.disc a)) (limit (B.disc a) v) =
      ((z 0 - Complex.I * z 1) / 2) • ![0, 0, 1] - z 2 • ![1, Complex.I, 0]
  isTransport : ∀ ρ > 0, IsTransport (fun e => J' (B.time (e ^ 2))) i 0 (fun e => B.path (e ^ 2))
    {x | ∀ a ∈ ball (0 : ℂ) ρ, x ≠ B.disc a} transport transportInv
  transport_disc : ∀ᶠ e in 𝓝 0, ∀ a ∈ ball (0 : ℂ) size, a ≠ 0 → e ^ 2 ≤ size * ‖a‖ → ∀ v,
    let z := chartVector (B.chart 0) (u.toFun (B.disc a)) v
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) (transport e (B.disc a) v) =
      ((z 0 + Complex.I * z 1) / 2) •
          (![1, -Complex.I, 0] - (e ^ 2 / a ^ 2 : ℂ) • ![1, Complex.I, 0]) +
        ((z 0 - Complex.I * z 1) / 2 * (1 + √5 * e / a + e ^ 2 / a ^ 2)) • ![1, Complex.I, 0] +
        z 2 • ![0, 0, 1]
  isBoundaryRotation : ∀ᶠ e in 𝓝[>] 0,
    IsBoundaryRotation (J' (B.time (e ^ 2))) i (B.curve (e ^ 2)).toFun (turn e)
  term_mem : ∀ᶠ e in 𝓝[>] 0, term e ∈ bundlePotentials (J' (B.time (e ^ 2)))
    (B.curve (e ^ 2)).toFun fun p => -(turn e p).comp (turn e p)
  turn_map : ∀ ρ > 0, ∀ᶠ e in 𝓝[>] 0, ∀ x, (∀ a ∈ ball (0 : ℂ) ρ, x ≠ B.disc a) →
    (∀ v, turn e (B.map (e ^ 2) x) (transport e x v) = transport e x (limit x v)) ∧
      term e (B.map (e ^ 2) x) = 0
  turn_disc : ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ ball (0 : ℂ) size, e ≤ ‖a‖ → ∀ v,
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
        (turn e (B.map (e ^ 2) (B.disc a)) v) =
      N (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) v)
  -- a tangent vector `d` of the curve has the coordinates `c • (1, -i, 0) + ..`
  term_disc : ∀ᶠ e in 𝓝[>] 0, ∀ a ∈ ball (0 : ℂ) size, e ≤ ‖a‖ → ∀ v d,
    let z := chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
      (curveDeriv (E := E) (B.curve (e ^ 2)).toFun (B.map (e ^ 2) (B.disc a)) d)
    chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a))
        (term e (B.map (e ^ 2) (B.disc a)) v d) =
      (conj ((z 0 + Complex.I * z 1) / 2) / e : ℂ) •
        W (a / e) (chartVector (B.chart (e ^ 2)) (B.path (e ^ 2) (B.disc a)) v)

/-- The rotation `I` of the normal planes of `u` is adapted to the frames `f` along the boundary,
where the component of `p₀` is treated as the components with boundary. -/
def IsAdaptedAt {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {o : Manifold.Orientation (𝓡 3) M} (J : EndoField E X) (u : S → X) (i : M → X) (p₀ : S)
    (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) : Prop :=
  (∀ p, Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S ∪ {p₀}) →
      ∀ v, I p v = -I p (I p (structureAt J (u p) v))) ∧
    (∀ p : (𝓡∂ 2).boundary S,
      I p (frameVector i (f p) 1) = -I p (I p (frameVector i (f p) 2))) ∧
    ∃ e : S → E, IsSmoothAlong u e ∧ (∀ p, e p ≠ 0 ∧ I p (e p) = structureAt J (u p) (e p)) ∧
      ∀ p : (𝓡∂ 2).boundary S, e p =
        -I p (I p (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)))

/-- The field `n` along `u` solves the linearised equation off the points of the node, up to tangent
vectors of `u`, is tangent to the threefold at the boundary, and has simple poles at the node: in
the coordinates it is `h a - (0, 1 / a, 0)` near the first point and `h' b - (1 / b, 0, 0)` near the
second. -/
structure Band.IsPolar (B : Band J' i t₀ u) (n : u.carrier → E) (h h' : ℂ → Fin 3 → ℂ) : Prop where
  contMDiffAt : ∀ p, p ≠ B.left 0 → p ≠ B.right 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u.toFun q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  boundary : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, p ≠ B.left 0 → p ≠ B.right 0 →
    ∃ m v, i m = u.toFun p ∧ n p = threefoldDeriv i m v
  equation : ∀ p, p ≠ B.left 0 → p ≠ B.right 0 → ∀ a,
    linearisedEquation (J' t₀) u.toFun n p a ∈ range (curveDeriv (E := E) u.toFun p)
  contDiffOn_left : ContDiffOn ℝ ∞ h (halfDisc B.radius)
  contDiffOn_right : ContDiffOn ℝ ∞ h' (halfDisc B.radius)
  left : ∀ a ∈ halfDisc B.radius, a ≠ 0 →
    chartVector (B.chart 0) (u.toFun (B.left a)) (n (B.left a)) = h a - a⁻¹ • ![0, 1, 0]
  right : ∀ b ∈ halfDisc B.radius, b ≠ 0 →
    chartVector (B.chart 0) (u.toFun (B.right b)) (n (B.right b)) = h' b - b⁻¹ • ![1, 0, 0]

/-- The field `n` along `u` solves the linearised equation off the node, up to tangent vectors of
`u`, is tangent to the threefold at the boundary, and has a simple pole at the node: in the
coordinates it is `h a + (1 / a, i / a, 0)`. -/
structure Hole.IsPolar (B : Hole J' i t₀ u) (n : u.carrier → E) (h : ℂ → Fin 3 → ℂ) : Prop where
  contMDiffAt : ∀ p, p ≠ B.disc 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
    (fun q => (⟨u.toFun q, n q⟩ : TangentBundle 𝓘(ℝ, E) X)) p
  boundary : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ m v, i m = u.toFun p ∧ n p = threefoldDeriv i m v
  equation : ∀ p, p ≠ B.disc 0 → ∀ a,
    linearisedEquation (J' t₀) u.toFun n p a ∈ range (curveDeriv (E := E) u.toFun p)
  contDiffOn : ContDiffOn ℝ ∞ h (ball 0 B.radius)
  disc : ∀ a ∈ ball (0 : ℂ) B.radius, a ≠ 0 →
    chartVector (B.chart 0) (u.toFun (B.disc a)) (n (B.disc a)) = h a + a⁻¹ • ![1, Complex.I, 0]

end BareCurves

end

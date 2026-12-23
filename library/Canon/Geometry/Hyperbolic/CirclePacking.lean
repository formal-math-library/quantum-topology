import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Canon.Geometry.Hyperbolic.Kleinian.Basic
import Canon.Hyperbolic.PleatingLocus
import Canon.Hyperbolic.QuasiFuchsian


noncomputable section

open scoped MatrixGroups UpperHalfPlane
open Topology

structure CirclePacking (X : Type*) [MetricSpace X] (ι : Type*) where
  center : ι → X
  radius : ι → ℝ
  radius_pos : ∀ i, 0 < radius i
  exterior_nonempty : ∀ i, (Metric.closedBall (center i) (radius i))ᶜ.Nonempty
  pairwise_disjoint : Pairwise fun i j =>
    Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j))

namespace CirclePacking

variable {X ι V : Type*} [MetricSpace X]

def nerve (P : CirclePacking X ι) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j =>
    (Metric.sphere (P.center i) (P.radius i) ∩ Metric.sphere (P.center j) (P.radius j)).Nonempty

def nerveRealization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CirclePacking E ι) : Set E :=
  Set.range P.center ∪ ⋃ (i) (j) (_ : P.nerve.Adj i j), segment ℝ (P.center i) (P.center j)

def centerDist (κ : SignType) (θ x y : ℝ) : ℝ :=
  match κ with
  | .zero => √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)
  | .neg => Real.arcosh (Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y * Real.cos θ)
  | .pos => Real.arccos (Real.cos x * Real.cos y - Real.sin x * Real.sin y * Real.cos θ)

def triangleAngle (κ : SignType) (θxy θxz θyz x y z : ℝ) : ℝ :=
  Real.arccos <| match κ with
    | .zero => (centerDist 0 θxy x y ^ 2 + centerDist 0 θxz x z ^ 2 - centerDist 0 θyz y z ^ 2) /
        (2 * centerDist 0 θxy x y * centerDist 0 θxz x z)
    | .neg => (Real.cosh (centerDist (-1) θxy x y) * Real.cosh (centerDist (-1) θxz x z) -
        Real.cosh (centerDist (-1) θyz y z)) /
        (Real.sinh (centerDist (-1) θxy x y) * Real.sinh (centerDist (-1) θxz x z))
    | .pos => (Real.cos (centerDist 1 θyz y z) -
        Real.cos (centerDist 1 θxy x y) * Real.cos (centerDist 1 θxz x z)) /
        (Real.sin (centerDist 1 θxy x y) * Real.sin (centerDist 1 θxz x z))

variable [DecidableEq V]

def angleSum (κ : SignType) (T : Finset (V × V × V)) (θ : V → V → ℝ) (r : V → ℝ) (v : V) : ℝ :=
  ∑ t ∈ T, ((if t.1 = v then triangleAngle κ (θ t.1 t.2.1) (θ t.1 t.2.2) (θ t.2.1 t.2.2)
        (r t.1) (r t.2.1) (r t.2.2) else 0) +
    (if t.2.1 = v then triangleAngle κ (θ t.2.1 t.2.2) (θ t.2.1 t.1) (θ t.2.2 t.1)
        (r t.2.1) (r t.2.2) (r t.1) else 0) +
    (if t.2.2 = v then triangleAngle κ (θ t.2.2 t.1) (θ t.2.2 t.2.1) (θ t.1 t.2.1)
        (r t.2.2) (r t.1) (r t.2.1) else 0))

def adjustRadius (κ : SignType) (T : Finset (V × V × V)) (θ : V → V → ℝ) (Θ : V → ℝ) (r : V → ℝ)
    (v : V) : V → ℝ :=
  Function.update r v (sInf {s : ℝ | 0 < s ∧ angleSum κ T θ (Function.update r v s) v ≤ Θ v})

def radiusAdjustment (κ : SignType) (T : Finset (V × V × V)) (θ : V → V → ℝ) (Θ : V → ℝ)
    (order : List V) (r₀ : V → ℝ) (n : ℕ) : V → ℝ :=
  (fun r => order.foldl (adjustRadius κ T θ Θ) r)^[n] r₀

end CirclePacking

section HeightFunction

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

def heightHull (p : V → E) (f : V → ℝ) : Set (E × ℝ) :=
  convexHull ℝ (Set.range fun v => (p v, f v))

def heightSubdivision (p : V → E) (f : V → ℝ) : Set (Set V) :=
  {S | S.Nonempty ∧ ∃ a : E →ᵃ[ℝ] ℝ, (∀ v, f v ≤ a (p v)) ∧ S = {v | a (p v) = f v}}

end HeightFunction

section HeightBending

variable {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def heightBending (p : V → E) (f : V → ℝ) (e : Set V) : ℝ :=
  sSup {w | ∃ a₁ a₂ : E →ᵃ[ℝ] ℝ, (∀ v, f v ≤ a₁ (p v)) ∧ (∀ v, f v ≤ a₂ (p v)) ∧
    vectorSpan ℝ (p '' {v | a₁ (p v) = f v}) = ⊤ ∧ vectorSpan ℝ (p '' {v | a₂ (p v) = f v}) = ⊤ ∧
    {v | a₁ (p v) = f v} ≠ {v | a₂ (p v) = f v} ∧
    e = {v | a₁ (p v) = f v} ∩ {v | a₂ (p v) = f v} ∧
    Module.finrank ℝ (vectorSpan ℝ (p '' e)) + 1 = Module.finrank ℝ E ∧
    w = ‖LinearMap.toContinuousLinearMap (a₁ - a₂).linear‖}

end HeightBending

namespace UpperHalfSpace

def normalCoordinates (z : ℍ) (t : ℝ) : UpperHalfSpace :=
  ⟨!₂[z.re, z.im * Real.sinh t / Real.cosh t, z.im / Real.cosh t], by
    simp only [Fin.isValue, Matrix.cons_val]
    exact div_pos z.im_pos (Real.cosh_pos t)⟩

def horosphericalCoordinates (z : ℂ) (t : ℝ) : UpperHalfSpace :=
  ⟨!₂[z.re, z.im, Real.exp t], by
    simp only [Fin.isValue, Matrix.cons_val]
    exact Real.exp_pos t⟩

end UpperHalfSpace

structure CirclePatternManifold (G X S I : Type*) [Group G] [MulAction G X] [MetricSpace X]
    [TopologicalSpace S] (ι : G →* SL(2, ℂ)) (Φ : X → ℝ → UpperHalfSpace) where
  equivariant : ∀ (g : G) (x : X) (t : ℝ), Φ (g • x) t = ι g • Φ x t
  traceEnd : Filter ℝ
  traceEnd_eq : traceEnd = Filter.atTop ∨ traceEnd = Filter.atBot
  trace : X → ℂ
  tendsto_trace : ∀ x, Filter.Tendsto (fun t => (Φ x t).1) traceEnd
    (𝓝 !₂[(trace x).re, (trace x).im, 0])
  singular : Set S
  isClosed_singular : IsClosed singular
  discreteTopology_singular : DiscreteTopology singular
  surface : GXStructure G X ↥singularᶜ
  hyperbolic : GXStructure SL(2, ℂ) UpperHalfSpace (↥singularᶜ × ℝ)
  isLocallyProduct : ∀ ψ ∈ hyperbolic.atlas, ∀ p ∈ ψ.source, ∃ φ ∈ surface.atlas,
    p.1 ∈ φ.source ∧ ∃ g : SL(2, ℂ), ∀ᶠ q in 𝓝 p, ψ q = g • Φ (φ q.1) q.2
  circle : I → Set ↥singularᶜ
  circleRadius : I → ℝ
  circleRadius_pos : ∀ i, 0 < circleRadius i
  isCompact_circle : ∀ i, IsCompact (circle i)
  isConnected_circle : ∀ i, IsConnected (circle i)
  disc : I → Set ↥singularᶜ
  isOpen_disc : ∀ i, IsOpen (disc i)
  frontier_disc : ∀ i, frontier (disc i) = circle i
  isLocallyCircle : ∀ i, ∀ x ∈ circle i, ∃ φ ∈ surface.atlas, x ∈ φ.source ∧ ∃ c : X,
    ∀ᶠ y in 𝓝 x, (y ∈ circle i ↔ φ y ∈ Metric.sphere c (circleRadius i)) ∧
      (y ∈ disc i ↔ φ y ∈ Metric.ball c (circleRadius i))

namespace CirclePatternManifold

variable {G X S I : Type*} [Group G] [MulAction G X] [MetricSpace X] [TopologicalSpace S]
  {ι : G →* SL(2, ℂ)} {Φ : X → ℝ → UpperHalfSpace}

def plane (M : CirclePatternManifold G X S I ι Φ) (i : I) : Set (↥M.singularᶜ × ℝ) :=
  {q | q.1 ∈ M.disc i ∧ ∃ φ : PartialHomeomorph ↥M.singularᶜ X, IsOpen φ.source ∧
    (∀ ψ ∈ M.surface.atlas, ∀ y ∈ φ.source ∩ ψ.source, ∃ g : G, ∀ᶠ y' in 𝓝 y, φ y' = g • ψ y') ∧
    IsPreconnected (φ.source ∩ (M.disc i ∪ M.circle i)) ∧ q.1 ∈ φ.source ∧
    ∃ x ∈ M.circle i, x ∈ φ.source ∧ ∃ c : X,
      (∀ᶠ y in 𝓝 x, y ∈ M.circle i ↔ φ y ∈ Metric.sphere c (M.circleRadius i)) ∧
      ∃ (c' : ℂ) (r : ℝ), 0 < r ∧
        M.trace '' Metric.sphere c (M.circleRadius i) = Metric.sphere c' r ∧
        ((Φ (φ q.1) q.2).1 0 - c'.re) ^ 2 + ((Φ (φ q.1) q.2).1 1 - c'.im) ^ 2 +
          (Φ (φ q.1) q.2).1 2 ^ 2 = r ^ 2}

end CirclePatternManifold

namespace UpperHalfSpace

/-- A representation `ρ` of a group `π` in `PSL(2, ℂ)` is **quasi-Fuchsian** if it is faithful and
its image, acting on hyperbolic 3-space by isometries, is a quasi-Fuchsian group: it is discrete,
its limit set is a Jordan curve, and no element exchanges the two sides of that curve.

See more: purcell-hyperbolic-knot-theory p.260
Convention: the source has the fundamental group of a surface in place of π; the definition reads the same for every group. -/
def IsQuasiFuchsianRep {π : Type*} [Group π] (ρ : π →* PSL(2, ℂ)) : Prop :=
  Function.Injective ρ ∧ Hyperbolic.IsQuasiFuchsian (Hyperbolic.pslIsometry.comp ρ).range

/-- The **quasi-Fuchsian domain** of a group `π`: the set of its quasi-Fuchsian representations in
`PSL(2, ℂ)`.

See more: fock-goncharov-moduli-local-systems p.180
Convention: the source has π = π₁(S) and collects framed local systems on S up to isomorphism; here the representations themselves are collected, with no framing and not up to conjugation. That they form an open domain is a claim of the source, not part of the definition. -/
def quasiFuchsianDomain (π : Type*) [Group π] : Set (π →* PSL(2, ℂ)) :=
  {ρ | IsQuasiFuchsianRep ρ}

end UpperHalfSpace

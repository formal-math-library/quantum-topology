/-
Lemmas only: the sheets of a curve with a node over a disc, and surfaces with tails.
-/
import Canon.Lemmas.BareCurves.Node.Series
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.Surfaces

/-!
# The sheets of a curve at a node

In a flat chart a curve with a node is near the node a union of graphs over a disc, or over a half
disc.  A smoothing of the node is a union of graphs over a ring only, and the Laurent series of
these graphs have tails.  Away from the node the tails are cut off, so that all smoothings become
maps of one surface.

## Main definitions

* `BareCurves.HasSheets`: the sheets of a curve over a disc.
* `BareCurves.cutTail`: a tail, cut off.
* `BareCurves.IsTailed`: the surfaces that are holomorphic with given tails.
* `BareCurves.IsNodeKind`: the two kinds of nodes.
* `BareCurves.HasSheetSeries`: the power series of the sheets.
* `BareCurves.neckChart`: coordinates in which a smoothing is a quadric.

This file contains definitions for lemmas only.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In the flat chart `φ` the curve `u` has at the time `t₀` **the sheets** `κ k` over the disc, or
half disc, `Ω` of radius two, and off the centre it passes through their points only once. -/
structure HasSheets (J' : ℝ → EndoField E X) (i : M → X) (t₀ : ℝ) (u : S → X)
    (φ : ℝ → X → Fin 3 → ℂ) (U : Set (ℝ × X)) {n : ℕ} (Ω : Set ℂ) (κ : Fin n → ℂ → S) : Prop where
  isFlatChart : IsFlatChart J' i φ U
  exists_eq : ∀ z : Fin 3 → ℂ, ‖z‖ ≤ 3 → ∃ x, (t₀, x) ∈ U ∧ φ t₀ x = z
  domain : Ω = halfDisc 2 ∨ Ω = ball 0 2
  isOpenEmbedding : ∀ k, IsOpenEmbedding fun a : Ω => κ k a
  contMDiffOn : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (κ k) Ω
  mem_boundary_iff : ∀ k, ∀ a ∈ Ω, κ k a ∈ (𝓡∂ 2).boundary S ↔ a ∉ interior Ω
  disjoint : ∀ k l, k ≠ l → Disjoint (κ k '' Ω) (κ l '' Ω)
  mem : ∀ k, ∀ a ∈ Ω, (t₀, u (κ k a)) ∈ U ∧ ‖φ t₀ (u (κ k a))‖ < 3
  apply_zero : ∀ k, ∀ a ∈ Ω, φ t₀ (u (κ k a)) 0 = a
  eq_of_eq : ∀ k, ∀ a ∈ Ω, a ≠ 0 → ∀ x, u x = u (κ k a) → x = κ k a

/-- **The tail** `(0, ε T₁, ε T₂)`, a function of `1 / (2 a)`, cut off between the circles of
radius `√2` and `√3`. -/
def cutTail (ε : ℂ) (T : Series × Series) (a : ℂ) : Fin 3 → ℂ :=
  Real.smoothTransition (3 - ‖a‖ ^ 2) • ![0, ε * T.1.outer a, ε * T.2.outer a]

/-- The surface `w` is, at the time `e.1`, holomorphic **with the tails** `ε k * e.2`: off the
sheets its tangent planes are complex, and over the disc `Ω` the sheet `k` becomes holomorphic when
its tail is added. -/
structure IsTailed (J' : ℝ → EndoField E X) (i : M → X) (φ : ℝ → X → Fin 3 → ℂ)
    (U : Set (ℝ × X)) {n : ℕ} (Ω : Set ℂ) (κ : Fin n → ℂ → S) (ε : Fin n → ℂ)
    (e : ℝ × Series × Series) (w : S → X) : Prop where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w
  mapsTo : MapsTo w ((𝓡∂ 2).boundary S) (range i)
  hasComplexPlaneAt : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) →
    HasComplexPlaneAt (J' e.1) w p
  mem : ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → (e.1, w (κ k a)) ∈ U
  apply_zero : ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → φ e.1 (w (κ k a)) 0 = a
  differentiableOn_inner : ∀ k, DifferentiableOn ℂ (fun a => φ e.1 (w (κ k a)))
    (interior Ω ∩ {a | ‖a‖ ^ 2 < 2})
  differentiableOn_outer : ∀ k,
    DifferentiableOn ℂ (fun a => φ e.1 (w (κ k a)) + cutTail (ε k) e.2 a)
      (interior Ω ∩ {a | 1 / 2 < ‖a‖ ∧ ‖a‖ < 15 / 8})

/-- **The two kinds of nodes**: two half discs with opposite tails, or one disc with an imaginary
tail. -/
def IsNodeKind (Ω : Set ℂ) {n : ℕ} (ε : Fin n → ℂ) : Prop :=
  (Ω = halfDisc 2 ∧ List.ofFn ε = [1, -1]) ∨ (Ω = ball 0 2 ∧ List.ofFn ε = [Complex.I])

/-- Over the unit disc **the sheets** of the surface `w` are the graphs of `x + ε k * y`, at the
time `t`, for two pairs of real power series `x` and `y`. -/
def HasSheetSeries (φ : ℝ → X → Fin 3 → ℂ) {n : ℕ} (Ω : Set ℂ) (κ : Fin n → ℂ → S)
    (ε : Fin n → ℂ) (t : ℝ) (w : S → X) (x y : Series × Series) : Prop :=
  ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 1 →
    φ t (w (κ k a)) = ![a, x.1.inner a + ε k * y.1.inner a, x.2.inner a + ε k * y.2.inner a]

/-- Coordinates in which the graphs of `A ± D` and `C ± B * D` over the disc, for
`D ^ 2 = V ^ 2 * ((s - m) ^ 2 + 4 * r)`, are the curve `y ^ 2 = x ^ 2 + 4 * r`, `z = 0`. -/
def neckChart (m : ℝ) (A C V B : Series) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![z 0 - m, (z 1 - A.inner (z 0)) / V.inner (z 0),
    z 2 - C.inner (z 0) - B.inner (z 0) * (z 1 - A.inner (z 0))]

end BareCurves

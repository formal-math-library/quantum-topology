/-
Flows along a sheet with saddles only, and the pattern that makes their domains vanish.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Flows along a sheet

On the sheet `φ = 1` of the side `0 ≤ h` a field runs from where `s < 0` on the rim to where
`0 < s`, with saddles only and a height that increases along it.  A domain on the sheet is an
integer function that is locally constant off the separatrices and zero next to the zeros of `s`
on the rim; its corner at a saddle is the alternating sum over the four quadrants, taken in the
orientation of the sheet.  The flow has a vanishing pattern when a non-negative domain whose
corners all have one sign is zero.

## Main definitions

* `Canon.Sutured.SheetFlow`
* `Canon.Sutured.SheetFlow.IsDomain`
* `Canon.Sutured.SheetFlow.HasVanishingPattern`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A flow along the sheet `φ = 1` of the side `0 ≤ h`, from where `s < 0` on the rim to where
`0 < s`, with saddles only.  In the chart at a saddle the orientation is that of `o`, the sheet is
the plane on which the last coordinate is zero, `Im φ` has its sign, and on the sheet the field is
`(u, -v, 0)`. -/
structure SheetFlow (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (φ : N → ℂ) where
  /-- The field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The height on the sheet. -/
  height : N → ℝ
  /-- The number of saddles. -/
  size : ℕ
  /-- The saddles. -/
  saddle : Fin size → N
  /-- The charts at the saddles. -/
  chart : Fin size → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ height
  tangent : ∀ x, 0 ≤ h x → φ x = 1 → rateAlong field (fun y => (φ y).im) x = 0
  rate_rim : ∃ c : N → ℝ, Continuous c ∧
    ∀ x, h x = 0 → φ x = 1 → 0 < c x ∧ rateAlong field h x = -(c x * s x)
  rate_sign : ∀ x, h x = 0 → φ x = 1 → s x = 0 → 0 < rateAlong field s x
  height_rim : ∀ x, h x = 0 → φ x = 1 → (0 < height x ↔ 0 < s x) ∧ (height x = 0 ↔ s x = 0)
  increases : ∀ x, 0 ≤ h x → φ x = 1 → x ∉ range saddle → 0 < rateAlong field height x
  injective : Function.Injective saddle
  saddle_mem : ∀ z, 0 < h (saddle z) ∧ φ (saddle z) = 1 ∧ field (saddle z) = 0
  chart_mem : ∀ z, chart z ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N ∧
    saddle z ∈ (chart z).source ∧ chart z (saddle z) = 0
  chart_positive : ∀ z,
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (saddle z)),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) (chart z) (saddle z) (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = o.toFun (saddle z)
  chart_sheet : ∀ z, ∀ q ∈ (chart z).source, 0 < h q ∧ (φ q = 1 ↔ chart z q 2 = 0) ∧
    (0 < (φ q).im ↔ 0 < chart z q 2)
  chart_field : ∀ z, ∀ q ∈ (chart z).source, φ q = 1 →
    mfderiv (𝓡 3) (𝓡 3) (chart z) q (field q) =
      WithLp.toLp 2 ![chart z q 0, -(chart z q 1), 0]
  no_connection : ∀ z z', ∀ q ∈ unstableIn h field (saddle z) ∩ stableIn h field (saddle z'),
    φ q = 1 → q = saddle z

namespace SheetFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ} (G : SheetFlow o h s φ)

/-- The points of the open sheet off the saddles and their separatrices. -/
def regular : Set N :=
  {x | 0 < h x ∧ φ x = 1} \
    ⋃ z, unstableIn h G.field (G.saddle z) ∪ stableIn h G.field (G.saddle z)

/-- An integer function on the sheet, locally constant off the separatrices, zero next to the
zeros of `s` on the rim, with corner `k z` at the saddle `z`. -/
def IsDomain (d : N → ℤ) (k : Fin G.size → ℤ) : Prop :=
  (∀ q ∈ G.regular, ∀ᶠ r in 𝓝[G.regular] q, d r = d q) ∧
    (∀ q, h q = 0 → φ q = 1 → s q = 0 → ∀ᶠ r in 𝓝[G.regular] q, d r = 0) ∧
    ∀ z, ∃ v : Bool → Bool → ℤ,
      (∀ᶠ q in 𝓝[G.regular] G.saddle z, G.chart z q 0 ≠ 0 → G.chart z q 1 ≠ 0 →
        d q = v (decide (0 < G.chart z q 0)) (decide (0 < G.chart z q 1))) ∧
      v true true - v false true - v true false + v false false = k z

/-- A non-negative domain whose corners have one sign has no corners and is zero. -/
def HasVanishingPattern : Prop :=
  ∀ (d : N → ℤ) (k : Fin G.size → ℤ), G.IsDomain d k → (∀ q ∈ G.regular, 0 ≤ d q) →
    ((∀ z, k z ≤ 0) ∨ ∀ z, 0 ≤ k z) → (∀ z, k z = 0) ∧ ∀ q ∈ G.regular, d q = 0

end SheetFlow

end Canon.Sutured

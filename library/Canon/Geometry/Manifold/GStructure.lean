import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

open scoped ContDiff

noncomputable section

/-- Euclidean `n`-space `ℝⁿ`. -/
local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

namespace Manifold

/-- A `G`-structure (`BG`-framing, linear structure) for `ρ : G → GL(n)`: a reduction of the
structure group of `TM` along `ρ`, given by a smooth atlas, local frames `frame e : U → GL(ℝⁿ)`
continuous on the chart domains, and lifts along `ρ` of the changes of frame
`frame e' x * D(e' ∘ e⁻¹)(e x) * (frame e x)⁻¹`, continuous and satisfying the cocycle law.
See more: Ayala–Francis, *A factorization homology primer*, §2.5, p.8, prose ('Linear structures').
Catalogue: qt-def-g-structure-on-a-manifold. -/
structure GStructure {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* ((𝔼 n) →L[ℝ] 𝔼 n)ˣ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (𝔼 n) M] where
  /-- The charts of the atlas. -/
  charts : Set (OpenPartialHomeomorph M (𝔼 n))
  /-- The charts are smooth. -/
  subset_maximalAtlas : charts ⊆ IsManifold.maximalAtlas 𝓘(ℝ, 𝔼 n) ∞ M
  /-- The charts cover `M`. -/
  covers : ∀ x, ∃ e ∈ charts, x ∈ e.source
  /-- The local frame `U → GL(ℝⁿ)` over a chart domain, relative to the chart's coordinates. -/
  frame : charts → M → ((𝔼 n) →L[ℝ] 𝔼 n)ˣ
  /-- The local frames are continuous on the chart domains. -/
  continuousOn_frame : ∀ e, ContinuousOn (frame e) e.1.source
  /-- The lift `U ∩ V → G` of the change of frame. -/
  lift : charts → charts → M → G
  /-- The lifts are continuous on the overlaps. -/
  continuousOn_lift : ∀ e e', ContinuousOn (lift e e') (e.1.source ∩ e'.1.source)
  /-- The lifts lift the changes of frame along `ρ`. -/
  lift_spec : ∀ e e' x, x ∈ e.1.source ∩ e'.1.source →
    ((ρ (lift e e' x) : ((𝔼 n) →L[ℝ] 𝔼 n)) =
      (frame e' x : (𝔼 n) →L[ℝ] 𝔼 n) * fderiv ℝ (e'.1 ∘ e.1.symm) (e.1 x) *
        ((frame e x)⁻¹ : ((𝔼 n) →L[ℝ] 𝔼 n)ˣ))
  /-- The cocycle law on triple overlaps. -/
  cocycle : ∀ e e' e'' x, x ∈ e.1.source ∩ e'.1.source ∩ e''.1.source →
    lift e e'' x = lift e' e'' x * lift e e' x

end Manifold

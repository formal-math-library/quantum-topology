/-
A pseudo-gradient without forbidden connection has a splitting.
-/
import Canon.Export.Manifold.PseudoGradient
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Splittings of pseudo-gradients

The rearrangement theorem in the form: without orbits from critical points of high index into
ones of low index, a pseudo-gradient has a splitting.
-/

open Filter Manifold
open scoped Manifold ContDiff Topology

namespace Export.Manifold

/-- Let `f` be a Morse function on a closed smooth three-manifold `M` and `X` a pseudo-gradient
of `f` with flow `φ`. If no orbit tends at `-∞` to a critical point of index at least two and at
`+∞` to one of index at most one, then `X` has a splitting for `f`.

Convention: `M` is compact and Hausdorff; on an open manifold there can be infinitely many critical points and orbits leaving every compact set, and our reading of the text fails in Lean.

Catalogue: qt-thm-w-export-ispseudogradient-exists-issplitting -/
theorem exists_isSplitting_of_noConnection {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction 3 f) {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsPseudoGradient 3 f X) {φ : ℝ → M → M}
    (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t => φ t x) X)
    (hno : ∀ x a b, IsNondegenerateCriticalPointB (𝓡 3) f a →
      IsNondegenerateCriticalPointB (𝓡 3) f b → 1 < morseIndexB (𝓡 3) f a →
      morseIndexB (𝓡 3) f b ≤ 1 → Tendsto (fun t => φ t x) atBot (𝓝 a) →
      ¬Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    ∃ h : M → ℝ, IsSplitting f X h := sorry

end Export.Manifold

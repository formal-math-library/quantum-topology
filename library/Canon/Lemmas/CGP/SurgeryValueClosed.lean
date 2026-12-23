/-
A triple with a value of the surgery invariant `N` has a closed manifold.
-/
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.Manifold3.SurgeryMapClosed

/-!
# The surgery invariant `N` has values on closed manifolds only

A value of the invariant `N` of Costantino, Geer and Patureau-Mirand is computed from a surgery
presentation, so the manifold of the triple is the result of a surgery on the 3-sphere: it has
no boundary point, whatever its model is, and it is compact when it is charted over the
half-space of dimension `3`.

## Main results

* `CGP.IsSurgeryValue.exists_isSurgeryMap`: a triple with a value of `N` is the result of a
  surgery on the 3-sphere.
* `CGP.IsSurgeryValue.isInteriorPoint`: its manifold has no boundary point.
* `CGP.IsSurgeryValue.compactSpace_of_halfSpace`: its manifold, charted over the half-space, is
  compact.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology QuantumGroup.UnrolledSl2 Metric

namespace CGP

variable {r : ℕ} [NeZero r]

/-- A triple with a value of `N` is the result of a surgery on the 3-sphere: the presentation
that computes the value has a surgery map. -/
theorem IsSurgeryValue.exists_isSurgeryMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  exact ⟨n, L, Tb, φ, hP.1.1.1⟩

/-- The manifold of a triple with a value of `N` has no boundary point. -/
theorem IsSurgeryValue.isInteriorPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) (y : M) : I.IsInteriorPoint y := by
  obtain ⟨n, L, Tb, φ, hφ⟩ := h.exists_isSurgeryMap
  exact hφ.isInteriorPoint y

/-- The manifold of a triple with a value of `N`, charted over the half-space, is compact. -/
theorem IsSurgeryValue.compactSpace_of_halfSpace {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {T : RibbonGraphB.InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) : CompactSpace M := by
  obtain ⟨n, L, Tb, φ, hφ⟩ := h.exists_isSurgeryMap
  exact hφ.compactSpace_of_halfSpace

end CGP

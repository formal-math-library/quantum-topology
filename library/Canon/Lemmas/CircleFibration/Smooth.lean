/-
Smooth fibrations over the circle: local triviality with the actual fibre, and the complexity of
the fibre.
-/
import Canon.Topology.FibersOverCircle
import Canon.Surface.ChiMinus
import Canon.Manifold.Orientation
import Canon.Lemmas.Topology.CircleBundle
import Canon.Lemmas.Surface.ChiMinus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Smooth fibrations over the circle

A map `f : N → S¹` of a 3-manifold is a smooth fibration when every point of the circle lies in
the base set of a local trivialisation `f⁻¹(U) ≅ U × F` that is smooth in both directions, `F`
being a smooth surface with boundary.  This file links that hypothesis, written out, with the
topological one and with the complexity `χ₋` of the fibre.

## Main results

* `Bundle.Trivialization.compactSpace_fiber`, `Bundle.Trivialization.t2Space_fiber`: the fibre of
  a local trivialisation with non-empty base set of a map on a compact, resp. Hausdorff, space is
  compact, resp. Hausdorff.
* `Topology.CircleBundle.exists_trivialization_of_smooth`: a smooth fibration is locally trivial
  with the actual fibres as fibres.
* `Topology.CircleBundle.exists_hasChiMinus_fibre_of_smooth`: the fibre of a smooth fibration of
  a compact oriented 3-manifold over the circle has a complexity, once the fibre of a smooth
  trivialisation is known to be orientable and compact oriented smooth surfaces are known to have
  a complexity.
-/

open Bundle
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {Z B F : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F]
  {proj : Z → B}

/-- The fibre of a local trivialisation with non-empty base set of a continuous map from a
compact space to a space with closed points is compact: it is homeomorphic to a fibre of the
map, a closed subset. -/
theorem compactSpace_fiber [CompactSpace Z] [T1Space B] (hproj : Continuous proj)
    (e : Trivialization F proj) (hb : e.baseSet.Nonempty) : CompactSpace F := by
  obtain ⟨b, hb⟩ := hb
  have hclosed : IsClosed (proj ⁻¹' {b}) := isClosed_singleton.preimage hproj
  have : CompactSpace (proj ⁻¹' {b}) := isCompact_iff_compactSpace.1 hclosed.isCompact
  exact (e.preimageSingletonHomeomorph hb).compactSpace

/-- The fibre of a local trivialisation with non-empty base set of a map on a Hausdorff space is
Hausdorff: it is homeomorphic to a fibre of the map. -/
theorem t2Space_fiber [T2Space Z] (e : Trivialization F proj) (hb : e.baseSet.Nonempty) :
    T2Space F := by
  obtain ⟨b, hb⟩ := hb
  exact (e.preimageSingletonHomeomorph hb).t2Space

end Bundle.Trivialization

namespace Topology.CircleBundle

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- A smooth fibration over the circle is locally trivial with the actual fibres as fibres: if
every point `b` of the circle lies in the base set of a local trivialisation of `f` whose fibre
is a smooth surface with boundary (smooth in both directions, which is not used), then `b` lies
in the base set of a local trivialisation whose fibre is `f⁻¹(b)`. -/
theorem exists_trivialization_of_smooth (f : C(N, Circle))
    (h : ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target)
    (b : Circle) : ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := by
  obtain ⟨F, _, _, _, e, hb, -, -⟩ := h b
  obtain ⟨e', he'⟩ := e.exists_preimage_singleton hb
  exact ⟨e', he' ▸ hb⟩

/-- The fibre of a smooth fibration of a compact oriented 3-manifold over the circle has a
complexity `χ₋`.  Two facts enter as hypotheses: `horient`, the fibre of a local trivialisation
of `f` that is smooth in both directions is an orientable surface, and `hsurf`, a compact
oriented smooth surface with boundary has a complexity.  The fibre `F` of a trivialisation over
a neighbourhood of `f x₀` is homeomorphic to `f⁻¹(f x₀)`, a closed subset of the compact
Hausdorff space `N`; so `F` is compact and Hausdorff, it has a complexity, and the complexity is
carried back along the homeomorphism. -/
theorem exists_hasChiMinus_fibre_of_smooth [T2Space N] [CompactSpace N] (f : C(N, Circle))
    (h : ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target)
    (horient : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
        [IsManifold (𝓡∂ 2) ∞ F] (e : Trivialization F f), e.baseSet.Nonempty →
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source →
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target →
        Nonempty (Manifold.Orientation (𝓡∂ 2) F))
    (hsurf : ∀ {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
        [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F],
        Manifold.Orientation (𝓡∂ 2) F → ∃ c : ℕ, Surface.HasChiMinus F c)
    (x₀ : N) : ∃ c, Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c := by
  obtain ⟨F, _, _, _, e, hb, he, he'⟩ := h (f x₀)
  have : T2Space F := e.t2Space_fiber ⟨_, hb⟩
  have : CompactSpace F := e.compactSpace_fiber f.continuous ⟨_, hb⟩
  obtain ⟨o⟩ := horient e ⟨_, hb⟩ he he'
  obtain ⟨c, hc⟩ := hsurf o
  exact ⟨c, hc.of_homeomorph (e.preimageSingletonHomeomorph hb).symm⟩

end Topology.CircleBundle

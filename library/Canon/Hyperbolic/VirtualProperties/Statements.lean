/-
Virtual properties of closed hyperbolic 3-manifolds.
-/
import Canon.GroupTheory.LargeGroup
import Canon.GroupTheory.SubgroupSeparable
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.Haken
import Canon.Manifold3.Incompressible
import Canon.Surface.Basic
import Canon.Topology.SpecialCubeComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Covering.Basic

/-!
# Virtual properties of closed hyperbolic 3-manifolds

A closed hyperbolic 3-manifold is a compact, connected space with a complete hyperbolic structure
`Hyperbolic.CompleteStructure`: a homeomorphism onto the orbit space of a group of isometries of
hyperbolic 3-space that acts freely and properly discontinuously. Such a space is a Hausdorff,
second countable 3-manifold without boundary, orientable or not. These are the compact connected
smooth 3-manifolds without boundary that have a Riemannian metric of constant sectional curvature
`-1`: `Hyperbolic.nonempty_completeStructure_iff_exists_constantCurvature`.
-/

open scoped Manifold ContDiff

namespace Hyperbolic

/-- **The fundamental group of a closed hyperbolic 3-manifold is LERF.** For a closed hyperbolic
3-manifold `N` and every base point, each finitely generated subgroup of the fundamental group is
separable.

Catalogue: qt-thm-w-closed-hyperbolic-3-manifold-groups-are-lerf
Convention: a closed hyperbolic 3-manifold is a compact connected space homeomorphic to the orbit space of a free, properly discontinuous group of isometries of hyperbolic 3-space.
First proved or stated (we believe): Agol (2012), The virtual Haken conjecture (building on Wise's work on special cube complexes). -/
theorem isLERF_fundamentalGroup (N : Type) [TopologicalSpace N] [CompactSpace N]
    [ConnectedSpace N] (hN : Nonempty (CompleteStructure N)) (x : N) :
    Group.IsLERF (FundamentalGroup N x) := sorry

/-- **The fundamental group of a closed hyperbolic 3-manifold is large.** For a closed hyperbolic
3-manifold `M` and every base point, some subgroup of finite index of the fundamental group maps
onto the free group of rank 2.

Catalogue: qt-thm-w-largeness-of-closed-hyperbolic-3-manifold-groups
Convention: a closed hyperbolic 3-manifold is a compact connected space homeomorphic to the orbit space of a free, properly discontinuous group of isometries of hyperbolic 3-space.
First proved or stated (we believe): Agol (2012), The virtual Haken conjecture. -/
theorem isLarge_fundamentalGroup (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) (x : M) :
    Group.IsLarge (FundamentalGroup M x) := sorry

/-- **Virtual fibring.** Every closed hyperbolic 3-manifold `M` has a connected covering with
finitely many sheets which is fibred over the circle.  The covering space is a closed 3-manifold,
so that the connected fibre of such a bundle is a closed surface:
`Hyperbolic.isClosedManifold_and_isFibredOverCircle_iff`.

Catalogue: qt-thm-w-virtual-fibring-of-closed-hyperbolic-3-manifolds
Convention: a closed hyperbolic 3-manifold is a compact connected space homeomorphic to an orbit space of a free, properly discontinuous group of isometries of hyperbolic 3-space; the covering is surjective with finite fibres, so its total space is a closed 3-manifold.
First proved or stated (we believe): Agol (2012), The virtual Haken conjecture. -/
theorem exists_finite_covering_isFibredOverCircle (M : Type) [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ Manifold3.IsFibredOverCircle M' := sorry

/-- **Virtual Haken theorem.** Every closed hyperbolic 3-manifold `M` has a connected covering
`p : M' → M` with finitely many sheets such that `M'` is Haken: `M'` is orientable and
irreducible, and it contains a smoothly embedded closed, connected, orientable surface of genus
at least 1 whose inclusion is injective on fundamental groups.

Catalogue: qt-thm-w-virtual-haken-theorem-for-closed-hyperbolic-3-ma
Convention: `M` carries a smooth structure, as every 3-manifold does, and the covering is a smooth local diffeomorphism; hyperbolic means homeomorphic to the orbit space of a free, properly discontinuous group of isometries of hyperbolic 3-space.
First proved or stated (we believe): Agol (2012), The virtual Haken conjecture. -/
theorem exists_finite_covering_isHaken (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        Manifold3.IsHaken M' ∧
        ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
          (_ : IsManifold (𝓡 2) ∞ F) (g : ℕ) (f : F → M'),
          Surface.IsOfType F g 0 0 ∧ 1 ≤ g ∧
            Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ f ∧
            Manifold3.IsPi1Injective (Set.range f) := sorry

/-- **Virtual specialness.** For a closed hyperbolic 3-manifold `M` there is a compact connected
special cube complex `X` such that the fundamental group of `M` has a subgroup of finite index
isomorphic to the fundamental group of `X`. The closed hyperbolic 3-manifolds are the compact
connected smooth 3-manifolds without boundary that have a Riemannian metric of constant sectional
curvature `-1`: `Hyperbolic.nonempty_completeStructure_iff_exists_constantCurvature`.

Catalogue: qt-thm-w-virtual-specialness-of-closed-hyperbolic-3-manif
Convention: a cube complex is compact when it has finitely many cubes; a closed hyperbolic 3-manifold is a compact connected space homeomorphic to the orbit space of a free, properly discontinuous group of isometries of hyperbolic 3-space.
First proved or stated (we believe): Agol (2012), The virtual Haken conjecture; Wise (2012), The structure of groups with a quasiconvex hierarchy [case with geometrically finite surface]; Bergeron, Wise (2012), A boundary criterion for cubulation [cubulation, using Kahn–Markovic surfaces]. -/
theorem exists_isSpecial_mulEquiv_fundamentalGroup (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : Nonempty (CompleteStructure M)) (m : M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      ConnectedSpace X ∧ Finite (Σ n, K.cell n) ∧ K.IsSpecial ∧
        ∃ H : Subgroup (FundamentalGroup M m),
          H.FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup X x) := sorry

end Hyperbolic

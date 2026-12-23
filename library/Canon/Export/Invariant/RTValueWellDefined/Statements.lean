/-
The Reshetikhin–Turaev invariant is well defined and a homeomorphism invariant.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Reshetikhin–Turaev invariant is well defined

A closed connected oriented 3-manifold has exactly one value, shared with every manifold that is
homeomorphic to it preserving orientation.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- Let `C` be a modular category over a field `k` with twist `θ`, let `D` be an element whose
square is the dimension of `C`, and let `M` be a closed connected oriented 3-manifold. There is
an `x` in `k` which is the one Reshetikhin–Turaev value of `M` and, for every closed oriented
3-manifold `N` with an orientation-preserving homeomorphism from `M`, the one value of `N`.

Catalogue: qt-thm-w-export-exists-forall-isreshetikhinturaevvalue-iff
Convention: modular in Turaev's sense, so the endomorphisms of a simple object are the scalars, as they are automatically when `k` is algebraically closed. -/
theorem exists_forall_isReshetikhinTuraevValue_iff (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (D : k) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ x : k, (∀ y : k, ReshetikhinTuraev.IsInvariant k θ D M o y ↔ y = x) ∧
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
        (o' : Manifold.Orientation (𝓡 3) N) (h : M ≃ₜ N), o.HomeomorphPreserves o' h →
        ∀ y : k, ReshetikhinTuraev.IsInvariant k θ D N o' y ↔ y = x :=
  sorry

end Export

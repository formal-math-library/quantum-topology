/-
Reshetikhin–Turaev values of homeomorphic manifolds agree.
-/
import Canon.Manifold.OrientedHomeomorphic
import Canon.ReshetikhinTuraev.Invariant

/-!
# Invariance under orientation-preserving homeomorphisms

The Reshetikhin–Turaev values of two manifolds related by an orientation-preserving homeomorphism
are equal, whatever surgery presentations they are computed from.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- Let `C` be a modular category over a field `k` with twist `θ`, let `D` be a square root of
its dimension, and let `M` and `N` be closed oriented 3-manifolds, connected or not, related by
an orientation-preserving homeomorphism. If `x` is a Reshetikhin–Turaev value of `M` and `y` one
of `N`, from any surgery presentations, then `x = y`; for `N = M` this says that the value does
not depend on the presentation.

Catalogue: qt-thm-w-export-isreshetikhinturaevvalue-eq-of-areorientedhomeomorphic
Convention: modular in Turaev's sense, so the endomorphisms of a simple object are the scalars, as they are automatically when `k` is algebraically closed. -/
theorem isReshetikhinTuraevValue_eq_of_homeomorphPreserves (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (D : k) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    (o' : Manifold.Orientation (𝓡 3) N) (h : M ≃ₜ N) (hh : o.HomeomorphPreserves o' h)
    (x y : k) (hx : ReshetikhinTuraev.IsInvariant k θ D M o x)
    (hy : ReshetikhinTuraev.IsInvariant k θ D N o' y) : x = y :=
  sorry

end Export

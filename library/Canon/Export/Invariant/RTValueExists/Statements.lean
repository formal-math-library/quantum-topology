/-
Existence of a Reshetikhin–Turaev value of a closed connected oriented 3-manifold.
-/
import Canon.ReshetikhinTuraev.Invariant

/-!
# Existence of the Reshetikhin–Turaev value

Every closed connected oriented 3-manifold has a Reshetikhin–Turaev value.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- Let `C` be a modular category over a field `k` with twist `θ`, let `D` be an element of `k`
whose square is the dimension of `C`, and let `M` be a closed connected oriented 3-manifold. Then
some scalar is a Reshetikhin–Turaev value of `M`: `M` is obtained by surgery on the framed closure
of a braid word and the scalar is the normalised sum over the colourings of its components.

Catalogue: qt-thm-w-export-exists-isreshetikhinturaevvalue
Convention: modular in Turaev's sense, so the endomorphisms of a simple object are the scalars, as they are automatically when `k` is algebraically closed. -/
theorem exists_isReshetikhinTuraevValue (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (D : k) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ z : k, ReshetikhinTuraev.IsInvariant k θ D M o z :=
  sorry

end Export

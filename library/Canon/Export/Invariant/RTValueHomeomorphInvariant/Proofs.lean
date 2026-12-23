/-
Proof that Reshetikhin–Turaev values of homeomorphic manifolds agree.
-/
import Canon.Export.Invariant.RTValueHomeomorphInvariant.Statements
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction

/-!
# Invariance of the Reshetikhin–Turaev value: proof
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- Reshetikhin–Turaev values of orientedly homeomorphic manifolds are equal.

Route: the theorem
`Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic`, carried over by
`ReshetikhinTuraev.exists_closedInvariant_abelian` through
`Export.isInvariant_eq_of_homeomorphPreserves`; a value carries its category hypotheses, so those
of the statement are not used again. -/
theorem isReshetikhinTuraevValue_eq_of_homeomorphPreserves_proved (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (_hmod : TensorCat.IsModular k θ)
    (_hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (D : k) (_hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    (o' : Manifold.Orientation (𝓡 3) N) (h : M ≃ₜ N) (hh : o.HomeomorphPreserves o' h)
    (x y : k) (hx : ReshetikhinTuraev.IsInvariant k θ D M o x)
    (hy : ReshetikhinTuraev.IsInvariant k θ D N o' y) : x = y :=
  isInvariant_eq_of_homeomorphPreserves h hh hx hy

end Export

/-
Proof that the Reshetikhin–Turaev value is well defined.
-/
import Canon.Export.Invariant.RTValueWellDefined.Statements
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction

/-!
# The Reshetikhin–Turaev value is well defined: proof
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- A closed connected oriented 3-manifold has one Reshetikhin–Turaev value, shared with the
orientedly homeomorphic manifolds.

Route: as in the older `Canon.Modular.exists_forall_isReshetikhinTuraevValue_iff`, from its
parts `Canon.Modular.exists_isReshetikhinTuraevValue` and
`Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic`, carried over by
`ReshetikhinTuraev.exists_closedInvariant_abelian` and
`Manifold.Orientation.homeomorphPreserves_toOther_iff` through
`Export.exists_forall_isInvariant_iff`. -/
theorem exists_forall_isReshetikhinTuraevValue_iff_proved (k : Type w) [Field k] (C : Type u)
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
  have ⟨x, hx, hN⟩ := exists_forall_isInvariant_iff (o := o) hmod hsimple hD
  ⟨x, hx, fun N _ _ _ _ _ _ o' h hh => hN N o' h hh⟩

end Export

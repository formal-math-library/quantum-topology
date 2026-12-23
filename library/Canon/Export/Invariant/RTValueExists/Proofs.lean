/-
Proof of the existence of the Reshetikhin–Turaev value.
-/
import Canon.Export.Invariant.RTValueExists.Statements
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction

/-!
# The Reshetikhin–Turaev value exists: proof
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace Export

/-- A closed connected oriented 3-manifold has a Reshetikhin–Turaev value.

Route: the theorem `Canon.Modular.exists_isReshetikhinTuraevValue`, carried over by
`ReshetikhinTuraev.exists_closedInvariant_abelian` through `Export.exists_forall_isInvariant_iff`,
which reads the value off the invariant as a function on bundled manifolds. -/
theorem exists_isReshetikhinTuraevValue_proved (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hmod : TensorCat.IsModular k θ)
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)
    (D : k) (hD : D ^ 2 = TensorCat.premodularDim k θ)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ z : k, ReshetikhinTuraev.IsInvariant k θ D M o z :=
  (exists_forall_isInvariant_iff (o := o) hmod hsimple hD).imp fun x hx => (hx.1 x).2 rfl

end Export

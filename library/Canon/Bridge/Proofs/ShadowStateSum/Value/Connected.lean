import Canon.Bridge.Proofs.ReshetikhinTuraev.Components

/-!
# The invariant of a connected manifold from its surgery value

A closed connected oriented manifold has one component, so the value of a surgery presentation in
a ribbon category of the other part of the library is its Reshetikhin–Turaev invariant.

## Main results

* `ReshetikhinTuraev.isInvariant_of_isReshetikhinTuraevValue`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- The surgery value of a closed connected oriented manifold is its invariant. -/
theorem isInvariant_of_isReshetikhinTuraevValue
    (hsimple : ∀ X : C, Simple X → IsSimpleObject k X) {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D x : k}
    (hx : Canon.IsReshetikhinTuraevValue k C D o.toOther x) :
    IsInvariant k (TensorCat.otherTwist C) D M o x :=
  (isInvariant_iff_multiplicativeValue hx.1 (TensorCat.isModular_of_otherModular k) hsimple
    { carrier := M, orientation := o } x).2 (.of_isValue hx)

end ReshetikhinTuraev

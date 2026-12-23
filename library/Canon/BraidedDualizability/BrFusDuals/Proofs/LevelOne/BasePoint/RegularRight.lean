/-
The regular algebra of a braided category is free over its target.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitFree

/-!
# The regular algebra over its target

* `BraidedDualizability.isEquivalence_right_regular`: the regular algebra is free on the unit over
  its target.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k]

/-- The regular algebra is free on the unit over its target. -/
theorem isEquivalence_right_regular (A : BrTensCat k) :
    ((CentralAlg.regular A).right ⋙
      Center.forget (CentralAlg.regular A).carrier).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ (𝟭 A.carrier) _
    (NatIso.ofComponents (fun y => (λ_ y).symm) fun {y y'} f => by
      change f ≫ (λ_ y').inv = (λ_ y).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ f)
      simp)
    CategoryTheory.Equivalence.refl.isEquivalence_functor

end BraidedDualizability

end

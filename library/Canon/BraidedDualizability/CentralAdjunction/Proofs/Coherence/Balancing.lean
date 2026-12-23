/-
Naturality of the balancing of a composite of central algebras on pairs.
-/
import Canon.PrTensor.Central

/-!
# The balancing of a composite of central algebras on pairs

* `BraidedDualizability.balancing_naturality_pair`: the balancing is natural in the two outer
  variables, read as morphisms of pairs.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability

open PrTensor

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃} (c : CentralAlg.Composite C D E)

/-- The balancing is natural in the outer two variables, as morphisms of pairs. -/
theorem balancing_naturality_pair {x x' : C.carrier} (f : x ⟶ x') (a : A₂.carrier)
    {y y' : D.carrier} (g : y ⟶ y') :
    (Functor.uncurry.obj c.balanced.functor).map ((f ▷ (C.right.obj a).1) ×ₘ g) ≫
        (c.balanced.balancing x' a y').hom =
      (c.balanced.balancing x a y).hom ≫
        (Functor.uncurry.obj c.balanced.functor).map (f ×ₘ ((D.left.obj a).1 ◁ g)) := by
  have h := c.balanced.balancing_naturality f (𝟙 a) g
  rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h
  refine Eq.trans ?_ h
  exact Category.assoc _ _ _

end BraidedDualizability

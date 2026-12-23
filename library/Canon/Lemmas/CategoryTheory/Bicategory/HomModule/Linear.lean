/-
The pseudofunctor to module categories is linear.
-/
import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Functor

/-!
# The pseudofunctor `b ↦ Hom(a, b)` is a linear pseudofunctor

* `CategoryTheory.Bicategory.homModulePseudofunctor_isLinear`
-/

universe w w' v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w', v} B] {a : B} [∀ a b : B, Preadditive (a ⟶ b)] (k : Type w)
  [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [MonoidalPreadditive (EndCat a)] [MonoidalLinear k (EndCat a)]
  (h : ∀ b : B, Linear.IsFiniteSemisimple k (a ⟶ b))

/-- `b ↦ Hom(a, b)` is linear on every category of 1-morphisms, since whiskering is. -/
theorem homModulePseudofunctor_isLinear : (homModulePseudofunctor k h).IsLinear k where
  additive _ _ :=
    ⟨fun {_ _ θ θ'} => Subtype.ext <| NatTrans.ext <| funext fun X =>
      LocallyLinear.whiskerLeft_add k X.hom θ θ'⟩
  linear _ _ :=
    { map_smul := fun θ r => Subtype.ext <| NatTrans.ext <| funext fun X =>
        LocallyLinear.whiskerLeft_smul X.hom r θ }

end CategoryTheory.Bicategory

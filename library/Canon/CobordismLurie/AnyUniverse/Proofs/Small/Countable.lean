import Canon.HigherCat.Gamma
import Mathlib.CategoryTheory.Countable

/-!
# The indices of Gamma-objects form countable categories

The simplex category, the multi-indices, Segal's category and their products have countably many
objects and morphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.AnyUniverse

/-- The simplex category is countable. -/
instance countableCategory_simplexCategory : CountableCategory SimplexCategory where
  countableObj := Function.Injective.countable (f := SimplexCategory.len) fun _ _ h ↦
    SimplexCategory.ext h
  countableHom a b := Function.Injective.countable
    (f := fun f : a ⟶ b ↦ (f.toOrderHom : _ → _)) fun _ _ h ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h)

/-- A finite product of countable categories is countable. -/
instance countableCategory_pi {ι : Type} [Finite ι] {C : Type} [SmallCategory C]
    [CountableCategory C] : CountableCategory (ι → C) where
  countableObj := inferInstance
  countableHom f g := inferInstanceAs (Countable (∀ i, f i ⟶ g i))

/-- A product of two countable categories is countable. -/
instance countableCategory_prod {C D : Type} [SmallCategory C] [SmallCategory D]
    [CountableCategory C] [CountableCategory D] : CountableCategory (C × D) where
  countableObj := inferInstance
  countableHom p q := inferInstanceAs (Countable ((p.1 ⟶ q.1) × (p.2 ⟶ q.2)))

/-- Segal's category is countable. -/
instance countableCategory_segalGamma : CountableCategory SegalGamma where
  countableObj := inferInstanceAs (Countable ℕ)
  countableHom a b := Function.Injective.countable
    (β := Fin (Nat.succ a) → Fin (Nat.succ b)) (f := fun f ↦ f.hom.toFun) fun _ _ h ↦
      InducedCategory.hom_ext (Pointed.Hom.ext h)

end CobordismLurie.AnyUniverse

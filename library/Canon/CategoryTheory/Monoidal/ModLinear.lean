import Canon.CategoryTheory.Monoidal.Module.Opposite

universe v₁ u₁ w

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.Mod

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {A : D} [MonObj A]

/-- The forgetful functor `Mod D A ⥤ D` is faithful: module maps are determined by their
underlying morphisms.
See more: DGNO, On braided fusion categories I, §4.1.4 and §4.2.4. -/
theorem forget_faithful : (Mod.forget (D := D) A).Faithful :=
  ⟨fun h => Mod.hom_ext _ _ h⟩

variable [Preadditive D] [MonoidalPreadditive D]

/-- The forgetful functor `Mod D A ⥤ D` is additive: sums of module maps are sums in `D`.
See more: DGNO, On braided fusion categories I, §4.1.4 and §4.2.4. -/
instance forget_additive : (Mod.forget (D := D) A).Additive where
  map_add := rfl

/-- The forgetful functor `Mod D A ⥤ D` is `k`-linear: scalar multiples of module maps are
scalar multiples in `D`.
See more: DGNO, On braided fusion categories I, §4.1.4 and §4.2.4. -/
instance forget_linear (k : Type w) [Semiring k] [Linear k D] [MonoidalLinear k D] :
    (Mod.forget (D := D) A).Linear k where
  map_smul _ _ := rfl

end CategoryTheory.Mod

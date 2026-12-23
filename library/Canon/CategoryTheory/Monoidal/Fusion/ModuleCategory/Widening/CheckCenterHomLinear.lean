import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory

universe w v₁ u₁

namespace CategoryTheory.ModuleCategoryCheck

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The sum of two morphisms of the Drinfeld centre `Z(C)` has as underlying morphism the sum of
the underlying morphisms in `C`: `(f + g).f = f.f + g.f`.
`center_forget_additive` states the same identity with the sum taken in the abelian group of
`Center.instPreadditive`.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
theorem center_hom_add_f {X Y : Center C} (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl

/-- The forgetful functor `Z(C) ⥤ C` is additive for `Center.instPreadditive`: its `map_add` is
the identity `(f + g).f = f.f + g.f`, with the sum on the left taken in the abelian group
`Hom_{Z(C)}(X, Y)` of `Center.instPreadditive`.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
theorem center_forget_additive : (Center.forget C).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- A scalar multiple of a morphism of the Drinfeld centre `Z(C)` of a `k`-linear monoidal
category has as underlying morphism the scalar multiple in `C`: `(c • f).f = c • f.f`.
`center_forget_linear` states the same identity with the scalar multiple taken in the `k`-vector
space of `Center.instLinear`.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
theorem center_hom_smul_f {X Y : Center C} (c : k) (f : X ⟶ Y) : (c • f).f = c • f.f := rfl

/-- The forgetful functor `Z(C) ⥤ C` is `k`-linear for `Center.instLinear`: its `map_smul` is the
identity `(c • f).f = c • f.f`, with the scalar multiple on the left taken in the `k`-vector space
`Hom_{Z(C)}(X, Y)` of `Center.instLinear`.
Catalogue: qt-def-morita-equivalence-of-fusion-categories-2. -/
theorem center_forget_linear :
    (haveI := center_forget_additive (C := C); (Center.forget C).Linear k) :=
  ⟨fun _ _ => rfl⟩

end CategoryTheory.ModuleCategoryCheck

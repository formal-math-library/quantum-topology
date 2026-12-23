import Canon.Lemmas.Bimod.Underlying

/-!
# Bimodules over an algebra of bimodules and over its underlying algebra

Let `A` be an algebra of a monoidal category `C` and `B'`, `B''` algebras of the category of
`A`-`A`-bimodules. A `B'`-`B''`-bimodule of that category is the same as a bimodule of `C`
over the underlying algebras: the functor `Bimod.underlying` is an equivalence of categories.

* `Bimod.restrict f g N`: restriction of a bimodule along two morphisms of algebras.
* `Bimod.ofUnderlying N`: the `B'`-`B''`-bimodule with a given underlying bimodule.
* `Bimod.underlying_isEquivalence`: the functor `Bimod.underlying` is an equivalence.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace Bimod

section Restrict

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' : Mon C}

/-- Restriction of a bimodule along two morphisms of algebras. -/
def restrict (f : A ⟶ A') (g : B ⟶ B') (N : Bimod A' B') : Bimod A B where
  X := N.X
  actLeft := f.hom ▷ N.X ≫ N.actLeft
  actRight := N.X ◁ g.hom ≫ N.actRight
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, N.one_actLeft]
  left_assoc := by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, N.left_assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whiskerLeft_comp_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  actRight_one := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.one_hom, N.actRight_one]
  right_assoc := by
    rw [← whiskerLeft_comp_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def',
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, N.right_assoc,
      associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
      comp_whiskerRight_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  middle_assoc := by
    rw [comp_whiskerRight_assoc, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      N.middle_assoc, associator_naturality_right_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, ← whisker_exchange_assoc]

end Restrict

section OfUnderlying

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : Mon C} {B' B'' : Mon (BimodCatB A)} (N : Bimod (underlyingMon B') (underlyingMon B''))

/-- The `A`-`A`-bimodule under a bimodule over the underlying algebras of two algebras of
`A`-`A`-bimodules: `A` acts through the units of the two algebras. -/
noncomputable def restrictUnit : BimodCatB A :=
  restrict (underlyingMonHom B') (underlyingMonHom B'') N

/-- The left action of a bimodule over the underlying algebras, as an action of the object of
`B'`. -/
noncomputable def lactOf : B'.X.X ⊗ (restrictUnit N).X ⟶ (restrictUnit N).X := N.actLeft

/-- The right action of a bimodule over the underlying algebras, as an action of the object of
`B''`. -/
noncomputable def ractOf : (restrictUnit N).X ⊗ B''.X.X ⟶ (restrictUnit N).X := N.actRight

theorem restrictUnit_actLeft :
    (restrictUnit N).actLeft = unitHom B' ▷ (restrictUnit N).X ≫ lactOf N := rfl

theorem restrictUnit_actRight :
    (restrictUnit N).actRight = (restrictUnit N).X ◁ unitHom B'' ≫ ractOf N := rfl

theorem mulHom_whiskerRight_lactOf :
    mulHom B' ▷ (restrictUnit N).X ≫ lactOf N =
      (α_ B'.X.X B'.X.X (restrictUnit N).X).hom ≫ B'.X.X ◁ lactOf N ≫ lactOf N :=
  N.left_assoc

theorem whiskerLeft_mulHom_ractOf :
    (restrictUnit N).X ◁ mulHom B'' ≫ ractOf N =
      (α_ (restrictUnit N).X B''.X.X B''.X.X).inv ≫ ractOf N ▷ B''.X.X ≫ ractOf N :=
  N.right_assoc

theorem lactOf_whiskerRight_ractOf :
    lactOf N ▷ B''.X.X ≫ ractOf N =
      (α_ B'.X.X (restrictUnit N).X B''.X.X).hom ≫ B'.X.X ◁ ractOf N ≫ lactOf N :=
  N.middle_assoc

/-- The left action identifies the two actions of `A` in the middle. -/
theorem actRight_whiskerRight_lactOf :
    B'.X.actRight ▷ (restrictUnit N).X ≫ lactOf N =
      (α_ B'.X.X A.X (restrictUnit N).X).hom ≫ B'.X.X ◁ (restrictUnit N).actLeft ≫ lactOf N := by
  rw [restrictUnit_actLeft, ← whiskerLeft_unitHom_mulHom, comp_whiskerRight_assoc,
    mulHom_whiskerRight_lactOf, associator_naturality_middle_assoc, whiskerLeft_comp_assoc]

/-- The right action identifies the two actions of `A` in the middle. -/
theorem actRight_whiskerRight_ractOf :
    (restrictUnit N).actRight ▷ B''.X.X ≫ ractOf N =
      (α_ (restrictUnit N).X A.X B''.X.X).hom ≫ (restrictUnit N).X ◁ B''.X.actLeft ≫ ractOf N := by
  rw [restrictUnit_actRight, ← unitHom_whiskerRight_mulHom, whiskerLeft_comp_assoc,
    whiskerLeft_mulHom_ractOf, comp_whiskerRight_assoc, associator_inv_naturality_middle_assoc,
    Iso.hom_inv_id_assoc]

/-- The left action of `B'` on the restricted bimodule. -/
noncomputable def ofUnderlyingActLeft : B'.X ⊗ restrictUnit N ⟶ restrictUnit N where
  hom := BimodCatB.desc B'.X (restrictUnit N) (lactOf N) (actRight_whiskerRight_lactOf N)
  left_act_hom := by
    rw [← cancel_epi (A.X ◁ BimodCatB.π B'.X (restrictUnit N)),
      BimodCatB.whiskerLeft_π_actLeft_assoc, BimodCatB.π_desc, ← whiskerLeft_comp_assoc,
      BimodCatB.π_desc, restrictUnit_actLeft, ← unitHom_whiskerRight_mulHom,
      comp_whiskerRight_assoc, mulHom_whiskerRight_lactOf, associator_naturality_left_assoc,
      Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  right_act_hom := by
    rw [← cancel_epi (BimodCatB.π B'.X (restrictUnit N) ▷ A.X),
      BimodCatB.π_whiskerRight_actRight_assoc, BimodCatB.π_desc, ← comp_whiskerRight_assoc,
      BimodCatB.π_desc, restrictUnit_actRight, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
      lactOf_whiskerRight_ractOf, associator_naturality_right_assoc]

/-- The right action of `B''` on the restricted bimodule. -/
noncomputable def ofUnderlyingActRight : restrictUnit N ⊗ B''.X ⟶ restrictUnit N where
  hom := BimodCatB.desc (restrictUnit N) B''.X (ractOf N) (actRight_whiskerRight_ractOf N)
  left_act_hom := by
    rw [← cancel_epi (A.X ◁ BimodCatB.π (restrictUnit N) B''.X),
      BimodCatB.whiskerLeft_π_actLeft_assoc, BimodCatB.π_desc, ← whiskerLeft_comp_assoc,
      BimodCatB.π_desc, restrictUnit_actLeft, comp_whiskerRight_assoc, lactOf_whiskerRight_ractOf,
      associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
  right_act_hom := by
    rw [← cancel_epi (BimodCatB.π (restrictUnit N) B''.X ▷ A.X),
      BimodCatB.π_whiskerRight_actRight_assoc, BimodCatB.π_desc, ← comp_whiskerRight_assoc,
      BimodCatB.π_desc, restrictUnit_actRight, ← whiskerLeft_unitHom_mulHom,
      whiskerLeft_comp_assoc, whiskerLeft_mulHom_ractOf, associator_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, whisker_exchange_assoc]

@[simp]
theorem π_ofUnderlyingActLeft_hom :
    BimodCatB.π B'.X (restrictUnit N) ≫ (ofUnderlyingActLeft N).hom = lactOf N :=
  BimodCatB.π_desc _ _ _ (actRight_whiskerRight_lactOf N)

@[simp]
theorem π_ofUnderlyingActRight_hom :
    BimodCatB.π (restrictUnit N) B''.X ≫ (ofUnderlyingActRight N).hom = ractOf N :=
  BimodCatB.π_desc _ _ _ (actRight_whiskerRight_ractOf N)

/-- The bimodule over two algebras of `A`-`A`-bimodules with a given underlying bimodule over
the underlying algebras. -/
noncomputable def ofUnderlying : Bimod B' B'' where
  X := restrictUnit N
  actLeft := ofUnderlyingActLeft N
  actRight := ofUnderlyingActRight N
  one_actLeft := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.πUnitLeft (restrictUnit N))).1 ?_)
    rw [BimodCatB.comp_hom, πUnitLeft_unit_whiskerRight_assoc, π_ofUnderlyingActLeft_hom,
      BimodCatB.πUnitLeft_leftUnitor, restrictUnit_actLeft]
  left_assoc := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.π B'.X B'.X ▷ (restrictUnit N).X ≫
      BimodCatB.π (B'.X ⊗ B'.X) (restrictUnit N))).1 ?_)
    simp only [BimodCatB.comp_hom, Category.assoc]
    rw [BimodCatB.π_whiskerRight_assoc, π_ofUnderlyingActLeft_hom, ← comp_whiskerRight_assoc,
      ← mulHom_eq, mulHom_whiskerRight_lactOf, BimodCatB.π_π_associator_assoc,
      BimodCatB.π_whiskerLeft_assoc, π_ofUnderlyingActLeft_hom, ← whiskerLeft_comp_assoc,
      π_ofUnderlyingActLeft_hom]
  actRight_one := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.πUnitRight (restrictUnit N))).1 ?_)
    rw [BimodCatB.comp_hom, πUnitRight_whiskerLeft_unit_assoc, π_ofUnderlyingActRight_hom,
      BimodCatB.πUnitRight_rightUnitor, restrictUnit_actRight]
  right_assoc := by
    refine Bimod.hom_ext _ _ ((cancel_epi ((restrictUnit N).X ◁ BimodCatB.π B''.X B''.X ≫
      BimodCatB.π (restrictUnit N) (B''.X ⊗ B''.X))).1 ?_)
    simp only [BimodCatB.comp_hom, Category.assoc]
    rw [BimodCatB.π_whiskerLeft_assoc, π_ofUnderlyingActRight_hom, ← whiskerLeft_comp_assoc,
      ← mulHom_eq, whiskerLeft_mulHom_ractOf, BimodCatB.π_π_associator_inv_assoc,
      BimodCatB.π_whiskerRight_assoc, π_ofUnderlyingActRight_hom, ← comp_whiskerRight_assoc,
      π_ofUnderlyingActRight_hom]
  middle_assoc := by
    refine Bimod.hom_ext _ _ ((cancel_epi (BimodCatB.π B'.X (restrictUnit N) ▷ B''.X.X ≫
      BimodCatB.π (B'.X ⊗ restrictUnit N) B''.X)).1 ?_)
    simp only [BimodCatB.comp_hom, Category.assoc]
    rw [BimodCatB.π_whiskerRight_assoc, π_ofUnderlyingActRight_hom, ← comp_whiskerRight_assoc,
      π_ofUnderlyingActLeft_hom, lactOf_whiskerRight_ractOf, BimodCatB.π_π_associator_assoc,
      BimodCatB.π_whiskerLeft_assoc, π_ofUnderlyingActLeft_hom, ← whiskerLeft_comp_assoc,
      π_ofUnderlyingActRight_hom]

theorem lact_ofUnderlying : lact (ofUnderlying N) = lactOf N := π_ofUnderlyingActLeft_hom N

theorem ract_ofUnderlying : ract (ofUnderlying N) = ractOf N := π_ofUnderlyingActRight_hom N

/-- The underlying bimodule of `Bimod.ofUnderlying N` is `N`. -/
noncomputable def underlyingOfUnderlyingIso : (underlying B' B'').obj (ofUnderlying N) ≅ N :=
  isoOfIso (Iso.refl N.X)
    ((Category.comp_id _).trans ((lact_ofUnderlying N).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ N.actLeft) (whiskerLeft_id _ _).symm))))
    ((Category.comp_id _).trans ((ract_ofUnderlying N).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ N.actRight) (id_whiskerRight _ _).symm))))

end OfUnderlying

section Equivalence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : Mon C} (B' B'' : Mon (BimodCatB A))

instance underlying_essSurj : (underlying B' B'').EssSurj :=
  ⟨fun N => ⟨ofUnderlying N, ⟨underlyingOfUnderlyingIso N⟩⟩⟩

/-- Bimodules over two algebras of the category of `A`-`A`-bimodules are the bimodules over
their underlying algebras. -/
instance underlying_isEquivalence : (underlying B' B'').IsEquivalence where

section Linear

variable [Preadditive C] [MonoidalPreadditive C] [MonoidalPreadditive (BimodCatB A)]

instance underlying_additive : (underlying B' B'').Additive where
  map_add := Bimod.hom_ext _ _ rfl

variable (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C]
  [MonoidalLinear k (BimodCatB A)]

instance underlying_linear : (underlying B' B'').Linear k where
  map_smul _ _ := Bimod.hom_ext _ _ rfl

end Linear

end Equivalence

end Bimod

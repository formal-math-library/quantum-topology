import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Exact

universe w v₁ u₁ v₂ u₂

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Limits

namespace ModuleCategoryExactSanity

/-- The class of a simple object in `O(M)`. -/
abbrev simpleClass {M : Type u₂} [Category.{v₂} M] [HasZeroMorphisms M] (X : M) [Simple X] :
    simpleIsoClasses M :=
  ⟨_root_.Quotient.mk _ X, X, ‹_›, rfl⟩

/-- The second component of a monomorphism in a product category is a monomorphism. -/
theorem mono_snd {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E] {X Y : D × E}
    (f : X ⟶ Y) [Mono f] : Mono f.2 := by
  refine ⟨fun {Z} g h w => ?_⟩
  have := (cancel_mono f).1 (show (Prod.mkHom (𝟙 X.1) g : ((X.1, Z) : D × E) ⟶ (X.1, X.2)) ≫ f =
    Prod.mkHom (𝟙 X.1) h ≫ f from Prod.hom_ext rfl w)
  exact congrArg (fun k => k.2) this

/-- The second component of an epimorphism in a product category is an epimorphism. -/
theorem epi_snd {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E] {X Y : D × E}
    (f : X ⟶ Y) [Epi f] : Epi f.2 := by
  refine ⟨fun {Z} g h w => ?_⟩
  have := (cancel_epi f).1 (show f ≫ (Prod.mkHom (𝟙 Y.1) g : ((Y.1, Y.2) : D × E) ⟶ (Y.1, Z)) =
    f ≫ Prod.mkHom (𝟙 Y.1) h from Prod.hom_ext rfl w)
  exact congrArg (fun k => k.2) this

/-- `Vec_ℚ`, finite-dimensional `ℚ`-vector spaces. -/
abbrev Vec : Type 1 := FGModuleCat.{0} ℚ

/-- Zero morphisms on `Vec_ℚ ⊕ Vec_ℚ`, componentwise. -/
instance : HasZeroMorphisms (Vec × Vec) where
  zero X Y := ⟨(0, 0)⟩
  comp_zero f Z := Prod.hom_ext (by exact comp_zero) (by exact comp_zero)
  zero_comp X _ _ f := Prod.hom_ext (by exact zero_comp) (by exact zero_comp)

end ModuleCategoryExactSanity

open ModuleCategoryExactSanity

section Connected

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [HasZeroMorphisms M] [MonoidalLeftAction C M]

/-- Every simple quotient `Y` of some `L ⊙ X` is connected to `X` (quotients are subquotients).
Catalogue: qt-def-connectedness-relation-on-simple-objects-of-a-module-categor. -/
theorem actionConnected_of_epi (X Y : M) [Simple X] [Simple Y] (L : C) (p : L ⊙ₗ X ⟶ Y)
    [Epi p] : ActionConnected C (simpleClass X) (simpleClass Y) :=
  ⟨X, Y, rfl, rfl, L, L ⊙ₗ X, 𝟙 _, p, (inferInstance : Mono (𝟙 (L ⊙ₗ X))), inferInstance⟩

/-- Every simple subobject `Y` of some `L ⊙ X` is connected to `X` (subobjects are
subquotients).
Catalogue: qt-def-connectedness-relation-on-simple-objects-of-a-module-categor. -/
theorem actionConnected_of_mono (X Y : M) [Simple X] [Simple Y] (L : C) (i : Y ⟶ L ⊙ₗ X)
    (hi : Mono i) : ActionConnected C (simpleClass X) (simpleClass Y) :=
  ⟨X, Y, rfl, rfl, L, Y, i, 𝟙 Y, hi, inferInstance⟩

/-- In `M = Vec_ℚ ⊕ Vec_ℚ` over `Vec_ℚ`, a simple object supported in the first summand is not
connected to one with nonzero second component: `L ⊙ (X₁, 0) = (L ⊗ X₁, L ⊗ 0)` has zero second
component, and so has every subquotient of it.
Catalogue: qt-def-connectedness-relation-on-simple-objects-of-a-module-categor. -/
theorem not_actionConnected_vecProd (X Y : Vec × Vec) [Simple X] [Simple Y] (hX : IsZero X.2)
    (hY : ¬ IsZero Y.2) : ¬ ActionConnected Vec (simpleClass X) (simpleClass Y) := by
  rintro ⟨X', Y', hX', hY', L, W, i, p, hi, hp⟩
  have hX'' : _root_.Quotient.mk _ X' = _root_.Quotient.mk _ X := hX'
  have hY'' : _root_.Quotient.mk _ Y' = _root_.Quotient.mk _ Y := hY'
  obtain ⟨eX⟩ := _root_.Quotient.exact hX''
  obtain ⟨eY⟩ := _root_.Quotient.exact hY''
  have hX'2 : IsZero X'.2 := hX.of_iso ((Prod.snd Vec Vec).mapIso eX)
  have hL : IsZero (L ⊗ X'.2) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← MonoidalCategory.whiskerLeft_id, hX'2.eq_of_src (𝟙 X'.2) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  have := hi
  have := hp
  have := mono_snd i
  have := epi_snd p
  have hW : IsZero W.2 := IsZero.of_mono i.2 hL
  exact hY ((IsZero.of_epi p.2 hW).of_iso ((Prod.snd Vec Vec).mapIso eY.symm))

end Connected

section Component

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [HasZeroMorphisms M] [MonoidalLeftAction C M]

/-- A simple object lies in the component labelled by its own class: each simple subquotient of
`X` is a subquotient of `𝟙 ⊙ X ≅ X`.
Catalogue: qt-def-components-of-a-module-category. -/
theorem moduleComponent_self (X : M) [Simple X] :
    moduleComponent C M (Quot.mk _ (simpleClass X)) X := by
  intro Y hY W f p hf hp
  have := hf
  refine Eq.symm (Quot.sound ?_)
  exact ⟨X, Y, rfl, rfl, 𝟙_ C, W, f ≫ (actionUnitIso (C := C) X).inv, p,
    (inferInstance : Mono (f ≫ (actionUnitIso (C := C) X).inv)), hp⟩

/-- A simple object lies only in the component labelled by its own class (it is its own simple
subquotient): the components are disjoint on simple objects.
Catalogue: qt-def-components-of-a-module-category. -/
theorem eq_of_moduleComponent (X : M) [Simple X] (i : Quot (ActionConnected C (M := M)))
    (h : moduleComponent C M i X) : Quot.mk _ (simpleClass X) = i :=
  h X ‹_› X (𝟙 X) (𝟙 X) inferInstance inferInstance

/-- A zero object lies in every component (it has no simple subquotient).
Catalogue: qt-def-components-of-a-module-category. -/
theorem moduleComponent_of_isZero (i : Quot (ActionConnected C (M := M))) {Z : M}
    (hZ : IsZero Z) : moduleComponent C M i Z := by
  intro Y hY W f p hf hp
  have := hf
  have := hp
  have := hY
  exact absurd (IsZero.of_epi p (IsZero.of_mono f hZ)) (Simple.not_isZero Y)

end Component

end CategoryTheory

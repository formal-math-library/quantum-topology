import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.CategoryTheory.Yoneda
import Mathlib.GroupTheory.QuotientGroup.Defs

universe v u

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace CategoryTheory.Pretriangulated

section Character

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The functor `Y ↦ Hom(π₀(X ∧ Y), J)` on `Cᵒᵖ`, where `π₀ Z = (𝟙_ C ⟶ Z)`. A map `f : Y' ⟶ Y`
acts by precomposition with `π₀(X ∧ f) = (· ≫ X ◁ f)`. A representing object is the dual
`I_J X` with coefficients in `J`. It is `I_ℚ X = F(X, Hℚ)` for `J = ℚ` and the Brown–Comenetz
dual `I X` for `J = ℚ/ℤ`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
@[simps]
def characterFunctor (X : C) (J : Type v) [AddCommGroup J] : Cᵒᵖ ⥤ Type v where
  obj Y := (𝟙_ C ⟶ X ⊗ unop Y) →+ J
  map f := TypeCat.ofHom fun φ => φ.comp (Preadditive.rightComp (𝟙_ C) (X ◁ f.unop))
  map_id Y := ConcreteCategory.hom_ext _ _ fun φ => AddMonoidHom.ext fun a => by
    simp only [Preadditive.rightComp, unop_id, whiskerLeft_id, Category.comp_id,
      TypeCat.ofHom_apply, AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply,
      id_apply]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ => AddMonoidHom.ext fun a => by
    simp only [Preadditive.rightComp, unop_comp, whiskerLeft_comp, TypeCat.ofHom_apply,
      AddMonoidHom.coe_comp, AddMonoidHom.mk'_apply, Function.comp_apply, comp_apply,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Category.assoc]

/-- The map of duals `I_J X ⟶ I_{J'} X` induced by a homomorphism of coefficients `φ : J →+ J'`.
Under Yoneda it corresponds to the natural transformation `χ ↦ φ ∘ χ` of the represented
functors, i.e. to the character `φ ∘ χ_univ`, where `χ_univ : π₀(X ∧ I_J X) → J` is the
universal character.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def characterDualMap {X : C} {J J' : Type v} [AddCommGroup J] [AddCommGroup J'] (φ : J →+ J')
    {D D' : C} (h : (characterFunctor X J).RepresentableBy D)
    (h' : (characterFunctor X J').RepresentableBy D') : D ⟶ D' :=
  h'.homEquiv.symm (φ.comp (h.homEquiv (𝟙 D)))

end Character

/-- The reduction `ℚ → ℚ/ℤ`, `x ↦ x mod ℤ`, lifted to the universe `v`. Here `ℚ/ℤ` is Mathlib's
quotient `ℚ ⧸ ℤ·1`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def ratToRatModInt : ULift.{v} ℚ →+ ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((QuotientAddGroup.mk' _).comp AddEquiv.ulift.toAddMonoidHom)

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The homotopy fibre sequence `I_ℤ S → Hℚ → I → (I_ℤ S)⟦1⟧` of the sphere `S = 𝟙_ C` that
defines the Anderson dual. It is a chosen distinguished triangle whose second map is
`characterDualMap` of the reduction `ℚ → ℚ/ℤ`, where `hQ` and `hQZ` exhibit `IQ = I_ℚ S = Hℚ`
and `IQZ = I_{ℚ/ℤ} S = I` as representing objects.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def andersonDualTriangle {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) : Triangle C :=
  Triangle.mk
    (distinguished_cocone_triangle₁ (characterDualMap ratToRatModInt hQ hQZ)).choose_spec.choose
    (characterDualMap ratToRatModInt hQ hQZ)
    (distinguished_cocone_triangle₁
      (characterDualMap ratToRatModInt hQ hQZ)).choose_spec.choose_spec.choose

/-- The Anderson dual of the sphere `I_ℤ S`: the homotopy fibre of `Hℚ → I`, i.e. the first vertex
of `andersonDualTriangle`. The structure map `I_ℤ S → Hℚ` is that triangle's `mor₁`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def andersonDualSphere {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) : C :=
  (andersonDualTriangle hQ hQZ).obj₁

variable [MonoidalClosed C] [SymmetricCategory C]

/-- The Anderson duality functor `X ↦ I_ℤ X = F(X, I_ℤ S)`, contravariant in `X`. A map
`f : X ⟶ X'` acts by precomposition, `F(f, I_ℤ S) : F(X', I_ℤ S) ⟶ F(X, I_ℤ S)`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def andersonDualFunctor {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) : Cᵒᵖ ⥤ C where
  obj X := (ihom (unop X)).obj (andersonDualSphere hQ hQZ)
  map f := (MonoidalClosed.pre f.unop).app (andersonDualSphere hQ hQZ)
  map_id X := by simp only [unop_id, MonoidalClosed.pre_id, NatTrans.id_app]
  map_comp f g := by simp only [unop_comp, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The Anderson dual `I_ℤ X = F(X, I_ℤ S)` of an object `X`, the value of `andersonDualFunctor`.
Its maps `Y ⟶ I_ℤ X` are the maps `X ∧ Y ⟶ I_ℤ S`.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def andersonDual {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) (X : C) : C :=
  (andersonDualFunctor hQ hQZ).obj (op X)

/-- The natural double-duality map `ρ : X ⟶ I_ℤ(I_ℤ X)`. Its component at `X` is the adjoint of
`I_ℤ X ∧ X ≅ X ∧ I_ℤ X → I_ℤ S`, the braiding followed by evaluation.
See more: Bruner–Rognes, *The Adams spectral sequence for topological modular forms*, §10.4,
unnumbered (prose and displayed homotopy fiber sequence).
Catalogue: ht-def-anderson-dual. -/
def andersonDoubleDual {IQ IQZ : C}
    (hQ : (characterFunctor (𝟙_ C) (ULift.{v} ℚ)).RepresentableBy IQ)
    (hQZ : (characterFunctor (𝟙_ C)
      (ULift.{v} (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).RepresentableBy IQZ) :
    𝟭 C ⟶ (andersonDualFunctor hQ hQZ).rightOp ⋙ andersonDualFunctor hQ hQZ where
  app X := MonoidalClosed.curry ((β_ ((ihom X).obj (andersonDualSphere hQ hQZ)) X).hom ≫
    (ihom.ev X).app (andersonDualSphere hQ hQZ))
  naturality X X' f := by
    change f ≫ MonoidalClosed.curry ((β_ ((ihom X').obj (andersonDualSphere hQ hQZ)) X').hom ≫
        (ihom.ev X').app (andersonDualSphere hQ hQZ)) =
      MonoidalClosed.curry ((β_ ((ihom X).obj (andersonDualSphere hQ hQZ)) X).hom ≫
          (ihom.ev X).app (andersonDualSphere hQ hQZ)) ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre f).app (andersonDualSphere hQ hQZ))).app
          (andersonDualSphere hQ hQZ)
    apply MonoidalClosed.uncurry_injective
    simp only [Functor.id_obj, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      BraidedCategory.braiding_naturality_right_assoc, MonoidalClosed.uncurry_pre,
      whisker_exchange_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev]

end CategoryTheory.Pretriangulated

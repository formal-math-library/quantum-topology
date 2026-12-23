import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Canon.CategoryTheory.Monoidal.Center.Lagrangian.Widening.ActionOverPolynomial
import Canon.CategoryTheory.Monoidal.Center.Lagrangian.Widening.Agreement
import Canon.CategoryTheory.Monoidal.Center.Lagrangian.Widening.ModuleFunctorOverPolynomial
import Canon.CategoryTheory.Monoidal.Center.Lagrangian.Widening.FurtherChecks
import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.Lemmas.TensorCat.Pointed
import Canon.Models.RepZModTwoRat
import Canon.TensorCat.ModuleEnd
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Tests for actions of monoidal categories, module functors and central functors

* `LinearModuleFunctor`: linearity of the functor, the structure isomorphisms
  `f_{V,X} = δₗ : F (V ⊙ₗ X) ⟶ V ⊙ₗ F X` with their naturality, the triangle of DGNO §4.1.1 and
  the value of `f_{𝟙,X}` that it forces; the correspondence with the printed data, which carry no
  unit condition; the identity, `- ⊗ W` on rational vector spaces and on `ℚ[X]`-modules; a functor
  on `Rep_ℚ(ℤ/2)` and a conjugate linear functor on complex vector spaces that are not module
  functors; the right exact module endofunctors of `TensorCat.ModuleEnd`.
* `EndofunctorAction`, `EndofunctorAction.act`, `EndofunctorAction.IsLinear`,
  `EndofunctorAction.toMonoidalLeftAction`: additivity and linearity of each `V ⊗ -`, the order
  of composition `(V ⊗ W) ⊗ - ≅ V ⊗ (W ⊗ -)`, the unit, the data of the left action read off
  from the monoidal functor; complex vector spaces acting on themselves by the tensor product,
  a linear action, and by the identity, an action that is not linear; sending every object to
  the zero endofunctor, which is not an action; the endofunctors of
  modules over a free algebra, a monoidal category that is not symmetric, acting on themselves
  by composition on the left, which fixes the order of composition.
* `CentralFunctor`: the braided condition in components, for the braiding of DGNO on the
  centre; preservation of the unit and of tensor products; the embedding `X ↦ (X, c_{-,X})` of a
  braided category; the other embedding `X ↦ (X, c_{X,-})` with the tensor structure of Mathlib
  is central exactly for symmetric braidings, and for a pointed braided category of `ℤ/3` it is
  not central with any tensor structure; for a symmetric source both braidings of the centre
  give the same central functors. The embedding of a `k`-linear braided category is `k`-linear,
  as the tensor functors of DGNO are; a functor to the centre is additive and `k`-linear exactly
  when the functor underneath is; the functor constant at the unit object is central and not
  additive.
  Link with `BraidedCategory.CentralFunctor`, the central functors for Mathlib's braiding of the
  centre: the central functors from `B` are those from `ReverseBraided B`, which is `B` with the
  reverse braiding, in that sense; the same for a symmetric `B`, and different for the pointed
  category of `ℤ/3`.
-/

namespace CategoryTheory.LinearModuleFunctorSanity

universe w v₁ u₁ v₂ u₂ v₃ u₃

open MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-! ### The functor and its structure isomorphisms -/

section General

variable {k : Type w} [CommRing k] {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {A₁ : Type u₂} [Category.{v₂} A₁] [Preadditive A₁] [Linear k A₁]
  {A₂ : Type u₃} [Category.{v₃} A₂] [Preadditive A₂] [Linear k A₂]
  [MonoidalLeftAction M A₁] [MonoidalLeftAction M A₂]

/-- The functor of a module functor is `k`-linear: `F (a • f) = a • F f`. -/
theorem map_smul (F : LinearModuleFunctor k M A₁ A₂) {X Y : A₁} (a : k) (f : X ⟶ Y) :
    F.toFunctor.map (a • f) = a • F.toFunctor.map f :=
  F.toFunctor.map_smul a f

/-- The functor of a module functor is additive: `F (f + g) = F f + F g`. -/
theorem map_add (F : LinearModuleFunctor k M A₁ A₂) {X Y : A₁} (f g : X ⟶ Y) :
    F.toFunctor.map (f + g) = F.toFunctor.map f + F.toFunctor.map g :=
  F.toFunctor.map_add

/-- The structure morphism `f_{V,X} = δₗ : F (V ⊙ₗ X) ⟶ V ⊙ₗ F X` is an isomorphism, with inverse
`μₗ`. -/
theorem δₗ_hom_inv (F : LinearModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    δₗ F.toFunctor V X ≫ μₗ F.toFunctor V X = 𝟙 _ ∧
      μₗ F.toFunctor V X ≫ δₗ F.toFunctor V X = 𝟙 _ :=
  ⟨Functor.LeftLinear.δₗ_comp_μₗ _ _ _, Functor.LeftLinear.μₗ_comp_δₗ _ _ _⟩

/-- `f_{V,X}` is natural in `V` and in `X`. -/
theorem δₗ_natural (F : LinearModuleFunctor k M A₁ A₂) {V V' : M} (g : V ⟶ V') {X X' : A₁}
    (h : X ⟶ X') :
    F.toFunctor.map (g ⊵ₗ X) ≫ δₗ F.toFunctor V' X = δₗ F.toFunctor V X ≫ g ⊵ₗ F.toFunctor.obj X ∧
      F.toFunctor.map (V ⊴ₗ h) ≫ δₗ F.toFunctor V X' =
        δₗ F.toFunctor V X ≫ V ⊴ₗ F.toFunctor.map h :=
  ⟨δₗ_naturality_left F.toFunctor g X, δₗ_naturality_right F.toFunctor V h⟩

/-- The requirement of DGNO §4.1.1: `f_{V ⊗ W, X} = (id_V ⊗ f_{W,X}) ∘ f_{V, W ⊗ X}`, with the
associativity isomorphisms of the two actions written in. -/
theorem δₗ_triangle (F : LinearModuleFunctor k M A₁ A₂) (V W : M) (X : A₁) :
    δₗ F.toFunctor (V ⊗ W) X =
      F.toFunctor.map (αₗ V W X).hom ≫ δₗ F.toFunctor V (W ⊙ₗ X) ≫
        V ⊴ₗ δₗ F.toFunctor W X ≫ (αₗ V W (F.toFunctor.obj X)).inv := by
  have h := F.δₗ_printed_triangle V W X
  rw [← cancel_mono (αₗ V W (F.toFunctor.obj X)).hom, h]
  simp

/-- At the unit object the structure isomorphism is the one given by the unit isomorphisms of the
two actions: `f_{𝟙,X} = λ_{F X}⁻¹ ∘ F λ_X`. In particular a module functor cannot be changed by
rescaling `f`. -/
theorem δₗ_unit (F : LinearModuleFunctor k M A₁ A₂) (X : A₁) :
    δₗ F.toFunctor (𝟙_ M) X = F.toFunctor.map (λₗ X).hom ≫ (λₗ (F.toFunctor.obj X)).inv :=
  F.toPrinted.f_unit_hom X

/-- Module functors are the same as the data printed in DGNO §4.1.1 (`PrintedModuleFunctor`: a
`k`-linear functor, isomorphisms `f_{V,X}` natural in `V` and `X`, the triangle, and no unit
condition). -/
theorem toPrinted_bijective :
    Function.Bijective (LinearModuleFunctor.toPrinted :
      LinearModuleFunctor k M A₁ A₂ → PrintedModuleFunctor k M A₁ A₂) :=
  LinearModuleFunctor.equivPrinted.bijective

/-- Under this correspondence the functor is kept and the printed `f` is `δₗ`. -/
theorem toPrinted_toFunctor_f (F : LinearModuleFunctor k M A₁ A₂) (V : M) (X : A₁) :
    F.toPrinted.toFunctor = F.toFunctor ∧ (F.toPrinted.f V X).hom = δₗ F.toFunctor V X :=
  ⟨rfl, rfl⟩

/-! ### The identity -/

/-- The identity functor with identity structure morphisms. -/
@[instance_reducible]
def idLeftLinear (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M] (A : Type u₂)
    [Category.{v₂} A] [MonoidalLeftAction M A] : (𝟭 A).LeftLinear M where
  μₗ _ _ := 𝟙 _
  δₗ _ _ := 𝟙 _
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- The identity module functor of a category with an action. -/
def identity (k : Type w) [CommRing k] (M : Type u₁) [Category.{v₁} M] [MonoidalCategory M]
    (A : Type u₂) [Category.{v₂} A] [Preadditive A] [Linear k A] [MonoidalLeftAction M A] :
    LinearModuleFunctor k M A A :=
  letI := idLeftLinear M A
  { toFunctor := 𝟭 A }

/-- The identity module functor is the identity functor. -/
theorem identity_toFunctor : (identity k M A₁).toFunctor = 𝟭 A₁ :=
  rfl

/-- The structure isomorphisms of the identity module functor are identities. -/
theorem identity_δₗ (V : M) (X : A₁) : δₗ (identity k M A₁).toFunctor V X = 𝟙 (V ⊙ₗ X) :=
  rfl

/-! ### Right exact module endofunctors -/

/-- A right exact module endofunctor in the sense of `TensorCat.ModuleEnd`, as a module functor
from the category to itself. -/
def ofModuleEnd (E : TensorCat.ModuleEnd k M A₁) : LinearModuleFunctor k M A₁ A₁ where
  toFunctor := E.toFunctor

/-- `ofModuleEnd` keeps the functor and the structure isomorphisms. -/
theorem ofModuleEnd_toFunctor_δₗ (E : TensorCat.ModuleEnd k M A₁) (V : M) (X : A₁) :
    (ofModuleEnd E).toFunctor = E.toFunctor ∧
      δₗ (ofModuleEnd E).toFunctor V X = δₗ E.toFunctor V X :=
  ⟨rfl, rfl⟩

/-- A module endofunctor in the sense of `TensorCat.ModuleEnd` is determined by its module
functor. -/
theorem ofModuleEnd_injective :
    Function.Injective
      (ofModuleEnd : TensorCat.ModuleEnd k M A₁ → LinearModuleFunctor k M A₁ A₁) := by
  rintro ⟨F, _, _, _, lF⟩ ⟨G, _, _, _, lG⟩ h
  cases h
  rfl

/-- The module functors `A → A` that come from `TensorCat.ModuleEnd` are the right exact ones:
`TensorCat.ModuleEnd k M A` is the type of right exact module functors from `A` to itself. -/
theorem exists_ofModuleEnd_iff (F : LinearModuleFunctor k M A₁ A₁) :
    (∃ E : TensorCat.ModuleEnd k M A₁, ofModuleEnd E = F) ↔
      Limits.PreservesFiniteColimits F.toFunctor := by
  constructor
  · rintro ⟨E, rfl⟩
    exact E.preservesFiniteColimits
  · intro h
    exact ⟨⟨F.toFunctor, F.additive, F.linear, h, F.leftLinear⟩, rfl⟩

end General

/-! ### Tensoring with a fixed object, and a functor without module structure -/

section Examples

open LagrangianWidening.ModuleFunctorOverPolynomial Polynomial Canon.Models.RepZModTwoRat

/-- `- ⊗ W` on rational vector spaces, a module functor of the regular module category of
rational vector spaces over itself: `f_{V,Y}` is the associator `(V ⊗ Y) ⊗ W ≅ V ⊗ (Y ⊗ W)`. -/
noncomputable def tensorVect (W : ModuleCat.{0} ℚ) :
    LinearModuleFunctor ℚ (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ) :=
  letI := tensorRightLeftLinear W
  { toFunctor := tensorRight W }

/-- The values of `- ⊗ W`: `Y ↦ Y ⊗ W` and `f_{V,Y} = α_{V,Y,W}`. -/
theorem tensorVect_obj_δₗ (W V Y : ModuleCat.{0} ℚ) :
    (tensorVect W).toFunctor.obj Y = Y ⊗ W ∧
      δₗ (tensorVect W).toFunctor V Y = (α_ V Y W).hom :=
  ⟨rfl, rfl⟩

/-- For `- ⊗ W` the triangle of a module functor is Mac Lane's pentagon. -/
theorem tensorVect_triangle (W V V' Y : ModuleCat.{0} ℚ) :
    (α_ (V ⊗ V') Y W).hom =
      (α_ V V' Y).hom ▷ W ≫ (α_ V (V' ⊗ Y) W).hom ≫ V ◁ (α_ V' Y W).hom ≫
        (α_ V V' (Y ⊗ W)).inv :=
  δₗ_triangle (tensorVect W) V V' Y

/-- The same functor over a ring of scalars that is not a field: `Y ↦ Y ⊗ ℚ[X]` on
`ℚ[X]`-modules, with `f_{V,Y}` the associator. -/
theorem tensorRegular_obj_δₗ (V Y : ModuleCat.{0} ℚ[X]) :
    tensorRegular.toFunctor.obj Y = Y ⊗ regularModule ∧
      δₗ tensorRegular.toFunctor V Y = (α_ V Y regularModule).hom :=
  ⟨rfl, rfl⟩

/-- A module endofunctor `F` of the regular module category `Rep_ℚ(ℤ/2)` has
`F sign ≅ sign ⊗ F 𝟙`. So none sends both the unit and the sign representation to the unit: the
linear functor that forgets the action and puts the trivial one is not a module functor. -/
theorem not_exists_sign_unit :
    ¬ ∃ F : LinearModuleFunctor ℚ (FDRep ℚ G2) (FDRep ℚ G2) (FDRep ℚ G2),
      Nonempty (F.toFunctor.obj (𝟙_ (FDRep ℚ G2)) ≅ 𝟙_ (FDRep ℚ G2)) ∧
        Nonempty (F.toFunctor.obj sign ≅ 𝟙_ (FDRep ℚ G2)) := by
  rintro ⟨F, ⟨e₁⟩, ⟨e₂⟩⟩
  refine not_nonempty_iso_sign_unit ⟨?_⟩
  exact (ρ_ sign).symm ≪≫ whiskerLeftIso sign e₁.symm ≪≫
    Functor.LeftLinear.μₗIso F.toFunctor sign (𝟙_ (FDRep ℚ G2)) ≪≫
    F.toFunctor.mapIso (ρ_ sign) ≪≫ e₂

end Examples

/-! ### A functor that is not linear -/

section Conj

/-- Complex vector spaces with the conjugate scalars on morphisms: the same category, where a
scalar `a` multiplies a linear map by `conj a`. -/
def ConjVect : Type 1 := ModuleCat.{0} ℂ

instance : Category ConjVect := inferInstanceAs (Category (ModuleCat.{0} ℂ))

instance : Preadditive ConjVect := inferInstanceAs (Preadditive (ModuleCat.{0} ℂ))

instance : MonoidalLeftAction (ModuleCat.{0} ℂ) ConjVect :=
  inferInstanceAs (MonoidalLeftAction (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))

instance : Linear ℂ ConjVect where
  homModule X Y :=
    Module.compHom ((show ModuleCat.{0} ℂ from X) ⟶ (show ModuleCat.{0} ℂ from Y)) (starRingEnd ℂ)
  smul_comp X Y Z r f g :=
    Linear.smul_comp (R := ℂ) (C := ModuleCat.{0} ℂ) X Y Z (starRingEnd ℂ r) f g
  comp_smul X Y Z f r g :=
    Linear.comp_smul (R := ℂ) (C := ModuleCat.{0} ℂ) X Y Z f (starRingEnd ℂ r) g

/-- The identity functor from complex vector spaces to complex vector spaces with the conjugate
scalars is additive and commutes with the action of vector spaces, but it is conjugate linear:
it is not the functor of a module functor. -/
theorem not_exists_conj :
    ¬ ∃ F : LinearModuleFunctor ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) ConjVect,
      F.toFunctor = 𝟭 (ModuleCat.{0} ℂ) := by
  rintro ⟨F, hF⟩
  have h := map_smul F Complex.I (𝟙 (ModuleCat.of ℂ ℂ))
  rw [hF] at h
  have h' : (Complex.I • 𝟙 (ModuleCat.of ℂ ℂ) : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ) =
      (starRingEnd ℂ Complex.I) • 𝟙 (ModuleCat.of ℂ ℂ) := h
  have h'' := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h'
  simp at h''
  have h3 := congrArg Complex.im h''
  norm_num at h3

end Conj

end CategoryTheory.LinearModuleFunctorSanity

namespace CategoryTheory.EndofunctorActionSanity

universe w v₁ u₁ v₂ u₂

open MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

/-! ### Every action -/

section General

variable {k : Type w} [CommRing k] {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C]

/-- Each endofunctor `V ⊗ -` of an action is additive. -/
theorem act_map_add (A : EndofunctorAction k M C) (V : M) {X Y : C} (f g : X ⟶ Y) :
    (A.act V).map (f + g) = (A.act V).map f + (A.act V).map g :=
  (A.act V).map_add

/-- Each endofunctor `V ⊗ -` of an action is `k`-linear. -/
theorem act_map_smul (A : EndofunctorAction k M C) (V : M) {X Y : C} (a : k) (f : X ⟶ Y) :
    (A.act V).map (a • f) = a • (A.act V).map f :=
  (A.act V).map_smul a f

/-- The order of composition: `(V ⊗ W) ⊗ - ≅ V ⊗ (W ⊗ -)`, the endofunctor of `V ⊗ W` is that
of `W` followed by that of `V`. -/
theorem act_tensor (A : EndofunctorAction k M C) (V W : M) :
    Nonempty (A.act (V ⊗ W) ≅ A.act W ⋙ A.act V) :=
  ⟨A.actTensorIso V W⟩

/-- The unit object acts by the identity functor, up to isomorphism. -/
theorem act_unit (A : EndofunctorAction k M C) : Nonempty (A.act (𝟙_ M) ≅ 𝟭 C) :=
  ⟨(Functor.Monoidal.εIso A.toFunctor).unmop.symm⟩

/-- Actions are the monoidal functors into the additive `k`-linear endofunctors, a full monoidal
subcategory of `(C ⥤ C)ᴹᵒᵖ` with the inclusion `ι`: an action with functor `F` gives a monoidal
functor `G` with `G ⋙ ι = F`, from which the action is recovered, and every monoidal functor
into the additive `k`-linear endofunctors arises so from one action. -/
theorem equivMonoidalFunctor_apply (A : EndofunctorAction k M C) :
    (EndofunctorAction.equivMonoidalFunctor A).1 ⋙ (EndofunctorAction.linearEndofunctors k C).ι =
        A.toFunctor ∧
      EndofunctorAction.equivMonoidalFunctor.symm (EndofunctorAction.equivMonoidalFunctor A) = A ∧
      Function.Bijective (EndofunctorAction.equivMonoidalFunctor (k := k) (M := M) (C := C)) :=
  ⟨rfl, Equiv.symm_apply_apply _ A, Equiv.bijective _⟩

/-- The action `V ⊙ₗ X` of `toMonoidalLeftAction` is the value of the endofunctor of `V` at
`X`. -/
theorem toMonoidalLeftAction_actionObj (A : EndofunctorAction k M C) (V : M) (X : C) :
    A.toMonoidalLeftAction.actionObj V X = (A.act V).obj X :=
  rfl

/-- In `toMonoidalLeftAction`, a morphism `f` of `M` acts at `X` by the component at `X` of the
natural transformation `F(f)`. -/
theorem toMonoidalLeftAction_actionHomLeft (A : EndofunctorAction k M C) {V W : M} (f : V ⟶ W)
    (X : C) : A.toMonoidalLeftAction.actionHomLeft f X = (A.toFunctor.map f).unmop.app X :=
  rfl

/-- In `toMonoidalLeftAction`, an object `V` of `M` acts on a morphism of `C` by the endofunctor
of `V`. -/
theorem toMonoidalLeftAction_actionHomRight (A : EndofunctorAction k M C) (V : M) {X Y : C}
    (g : X ⟶ Y) : A.toMonoidalLeftAction.actionHomRight V g = (A.act V).map g :=
  rfl

/-- The associativity isomorphism `(V ⊗ W) ⊙ₗ X ≅ V ⊙ₗ (W ⊙ₗ X)` of `toMonoidalLeftAction` is
the component at `X` of the isomorphism `F(V ⊗ W) ≅ F(W) ⋙ F(V)`. -/
theorem toMonoidalLeftAction_actionAssocIso (A : EndofunctorAction k M C) (V W : M) (X : C) :
    A.toMonoidalLeftAction.actionAssocIso V W X = (A.actTensorIso V W).app X :=
  rfl

/-- The monoidal functor of an action is recovered, up to isomorphism, from
`toMonoidalLeftAction`: it is the curried action functor of that action. -/
theorem curriedActionMop_toMonoidalLeftAction (A : EndofunctorAction k M C) :
    Nonempty (@MonoidalLeftAction.curriedActionMop M C _ _ _ A.toMonoidalLeftAction ≅
      A.toFunctor) :=
  ⟨MonoidalLeftAction.curriedActionActionOfMonoidalFunctorToEndofunctorMopIso A.toFunctor⟩

/-- In a `k`-linear action, `F(a • f) = a • F(f)` at every object. -/
theorem IsLinear.map_smul [Preadditive M] [Linear k M] {A : EndofunctorAction k M C}
    (hA : A.IsLinear) {V W : M} (a : k) (f : V ⟶ W) (X : C) :
    (A.toFunctor.map (a • f)).unmop.app X = a • (A.toFunctor.map f).unmop.app X := by
  have h0 : (A.toFunctor.map (0 : V ⟶ W)).unmop.app X = 0 := by
    have h := hA (1 : k) (0 : V ⟶ W) 0 X
    rw [one_smul, add_zero, one_smul] at h
    exact left_eq_add.1 h
  simpa only [add_zero, h0] using hA a f 0 X

/-- In a `k`-linear action, `F(f + g) = F(f) + F(g)` at every object. -/
theorem IsLinear.map_add [Preadditive M] [Linear k M] {A : EndofunctorAction k M C}
    (hA : A.IsLinear) {V W : M} (f g : V ⟶ W) (X : C) :
    (A.toFunctor.map (f + g)).unmop.app X =
      (A.toFunctor.map f).unmop.app X + (A.toFunctor.map g).unmop.app X := by
  simpa only [one_smul] using hA (1 : k) f g X

/-- An action whose monoidal functor respects sums and scalar multiples of morphisms at every
object is `k`-linear. -/
theorem isLinear_of_map_add_of_map_smul [Preadditive M] [Linear k M] (A : EndofunctorAction k M C)
    (hadd : ∀ {V W : M} (f g : V ⟶ W) (X : C), (A.toFunctor.map (f + g)).unmop.app X =
      (A.toFunctor.map f).unmop.app X + (A.toFunctor.map g).unmop.app X)
    (hsmul : ∀ {V W : M} (a : k) (f : V ⟶ W) (X : C), (A.toFunctor.map (a • f)).unmop.app X =
      a • (A.toFunctor.map f).unmop.app X) : A.IsLinear := fun a f g X => by
  rw [hadd, hsmul]

end General

/-! ### Complex vector spaces acting on themselves -/

section Examples

/-- The regular action of the category of complex vector spaces on itself,
`V ⊗ X = V ⊗_ℂ X`. -/
noncomputable def regular : EndofunctorAction ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) where
  toFunctor := MonoidalLeftAction.curriedActionMop _ _
  additive := fun _ => { map_add := by intros; simp only [
    MonoidalLeftAction.curriedActionMop_obj_unmop_map, selfLeftAction_actionHomRight,
    MonoidalPreadditive.whiskerLeft_add]; rfl }
  linear := fun _ => { map_smul := by intros; simp only [
    MonoidalLeftAction.curriedActionMop_obj_unmop_map, selfLeftAction_actionHomRight,
    MonoidalLinear.whiskerLeft_smul]; rfl }

/-- In the regular action, `V` acts on objects by `V ⊗_ℂ -`. -/
theorem regular_act_obj (V W : ModuleCat.{0} ℂ) : (regular.act V).obj W = V ⊗ W :=
  rfl

/-- In the regular action, `V` acts on morphisms by `V ⊗_ℂ -`. -/
theorem regular_act_map (V : ModuleCat.{0} ℂ) {W W' : ModuleCat.{0} ℂ} (f : W ⟶ W') :
    (regular.act V).map f = V ◁ f :=
  rfl

/-- In the regular action, a morphism `f : V ⟶ V'` acts at `W` by `f ⊗ W`. -/
theorem regular_map_app {V V' : ModuleCat.{0} ℂ} (f : V ⟶ V') (W : ModuleCat.{0} ℂ) :
    (regular.toFunctor.map f).unmop.app W = f ▷ W :=
  rfl

/-- The regular action of complex vector spaces is `ℂ`-linear. -/
theorem regular_isLinear : regular.IsLinear := by
  intro V W a f g Y
  simp only [regular, MonoidalLeftAction.curriedActionMop_map_unmop_app,
    selfLeftAction_actionHomLeft, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight]
  rfl

/-- Complex vector spaces have a `ℂ`-linear action on themselves. -/
theorem exists_isLinear :
    ∃ A : EndofunctorAction ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ), A.IsLinear :=
  ⟨regular, regular_isLinear⟩

/-- The zero vector space does not act by the identity: some object of some action acts by an
endofunctor that is not isomorphic to the identity functor. -/
theorem exists_act_not_iso_id :
    ∃ (A : EndofunctorAction ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ)) (V : ModuleCat.{0} ℂ),
      IsEmpty (A.act V ≅ 𝟭 (ModuleCat.{0} ℂ)) := by
  refine ⟨regular, ModuleCat.of ℂ PUnit, ⟨fun e => ?_⟩⟩
  have h0 : 𝟙 (ModuleCat.of ℂ PUnit) = 0 := by
    ext x
  have h1 : 𝟙 ((regular.act (ModuleCat.of ℂ PUnit)).obj (ModuleCat.of ℂ ℂ)) = 0 := by
    rw [regular_act_obj, ← id_whiskerRight, h0, MonoidalPreadditive.zero_whiskerRight]
  have h2 : 𝟙 (ModuleCat.of ℂ ℂ) = 0 := by
    have h3 : 𝟙 ((𝟭 (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)) =
        (e.app (ModuleCat.of ℂ ℂ)).inv ≫ 𝟙 _ ≫ (e.app (ModuleCat.of ℂ ℂ)).hom := by simp
    rw [h1, Limits.zero_comp, Limits.comp_zero] at h3
    exact h3
  have h4 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h2
  simp at h4

/-- In the regular action, `toMonoidalLeftAction` is the tensor product: `V ⊙ₗ W = V ⊗ W`. -/
theorem regular_toMonoidalLeftAction_actionObj (V W : ModuleCat.{0} ℂ) :
    regular.toMonoidalLeftAction.actionObj V W = V ⊗ W :=
  rfl

/-- The action of complex vector spaces on themselves in which every object acts by the
identity functor and every morphism by the identity transformation. -/
abbrev trivialLeftAction : MonoidalLeftAction (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

/-- The trivial action of complex vector spaces on themselves, as an action: each object acts
by the identity functor, which is additive and linear. -/
noncomputable def trivial : EndofunctorAction ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ) where
  toFunctor := @MonoidalLeftAction.curriedActionMop _ _ _ _ _ trivialLeftAction
  monoidal := @MonoidalLeftAction.curriedActionMopMonoidal _ _ _ _ _ trivialLeftAction
  additive := fun _ => { map_add := rfl }
  linear := fun _ => { map_smul := fun _ _ => rfl }

/-- In the trivial action every object acts by the identity on objects and on morphisms. -/
theorem trivial_act (V : ModuleCat.{0} ℂ) {X Y : ModuleCat.{0} ℂ} (f : X ⟶ Y) :
    (trivial.act V).obj X = X ∧ (trivial.act V).map f = f :=
  ⟨rfl, rfl⟩

/-- The trivial action is an action of a `ℂ`-linear monoidal category that is not `ℂ`-linear:
every morphism acts by the identity, and `F(0 • f + f) = 𝟙` is not `0 • F(f) + F(f)` unless
the identity vanishes. -/
theorem not_isLinear_trivial : ¬ trivial.IsLinear := fun h => by
  have h1 := h (1 : ℂ) (𝟙 (ModuleCat.of ℂ ℂ)) (𝟙 (ModuleCat.of ℂ ℂ)) (ModuleCat.of ℂ ℂ)
  have h2 : ∀ g : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ,
      (trivial.toFunctor.map g).unmop.app (ModuleCat.of ℂ ℂ) = 𝟙 _ := fun _ => rfl
  rw [h2, h2, one_smul] at h1
  have h3 : 𝟙 (ModuleCat.of ℂ ℂ) = 𝟙 (ModuleCat.of ℂ ℂ) + 𝟙 (ModuleCat.of ℂ ℂ) := h1
  have h4 := congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) h3
  simp at h4

/-- Sending every object to the zero endofunctor is not an action of complex vector spaces on
themselves, although the zero endofunctor is closed under composition: the unit object has to
act by a functor isomorphic to the identity, which takes `ℂ` to a line. -/
theorem not_exists_act_obj_subsingleton :
    ¬ ∃ A : EndofunctorAction ℂ (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ),
      ∀ V W : ModuleCat.{0} ℂ, Subsingleton ((A.act V).obj W) := by
  rintro ⟨A, hA⟩
  obtain ⟨e⟩ := act_unit A
  have e' : (A.act (𝟙_ (ModuleCat.{0} ℂ))).obj (ModuleCat.of ℂ ℂ) ≅ ModuleCat.of ℂ ℂ :=
    e.app (ModuleCat.of ℂ ℂ)
  have := hA (𝟙_ (ModuleCat.{0} ℂ)) (ModuleCat.of ℂ ℂ)
  have h : e'.hom.hom (e'.inv.hom (1 : ℂ)) = 1 :=
    congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom (1 : ℂ)) e'.inv_hom_id
  rw [Subsingleton.elim (e'.inv.hom (1 : ℂ)) 0, map_zero] at h
  exact zero_ne_one h

/-- Wider than the source, whose scalars are an algebraically closed field of characteristic
`0`: the regular action of `ℚ[X]`-modules on themselves is an action over the ring `ℚ[X]`, and
it is `ℚ[X]`-linear. -/
theorem regularAction_polynomial_isLinear :
    LagrangianWidening.ActionOverPolynomial.regularAction.IsLinear :=
  LagrangianWidening.ActionOverPolynomial.regularAction_isLinear

/-- The endofunctors of the category of modules over the free algebra `ℚ⟨x⟩` on one
generator, acting on themselves by composition on the left: `V` acts by `V ⊗ - = V ⋙ -`. They
form a monoidal category under composition, `V ⊗ W = V ⋙ W`, and carry no other tensor
product, `ℚ⟨x⟩` being given as a ring that is not commutative. -/
noncomputable def composition :
    EndofunctorAction ℚ
      (ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit))
      (ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit)) where
  toFunctor := MonoidalLeftAction.curriedActionMop _ _
  additive := fun _ => { map_add := by intros; ext; rfl }
  linear := fun _ => { map_smul := by intros; ext; rfl }

/-- The order of composition on a monoidal category that is not symmetric: the endofunctors of
`ℚ⟨x⟩`-modules act on themselves with every `V` acting by `V ⊗ - = V ⋙ -`, a left action. With
the composition in the other order, `F(V ⊗ W) ≅ F(V) ⋙ F(W)`, there is no such action: it
would give `W ⊗ V ≅ V ⊗ W` for all `V` and `W`, and restriction of scalars along `x ↦ 0` and
along `x ↦ 1` do not commute up to isomorphism. -/
theorem exists_act_iso_tensorLeft :
    ∃ A : EndofunctorAction ℚ
        (ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit))
        (ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit)),
      ∀ V : ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit),
        Nonempty (A.act V ≅ tensorLeft V) :=
  ⟨composition, fun _ => ⟨Iso.refl _⟩⟩

/-- Restriction of scalars along `φ` after `ψ` and along `ψ` after `φ` take a module to modules
that are not isomorphic, unless it is zero, when some scalar `r` has `ψ (φ r) = 0` and
`φ (ψ r) = 1`. -/
theorem eq_zero_of_restrictScalars_iso {R : Type} [Ring R] (φ ψ : R →+* R) (r : R)
    (h₁ : ψ (φ r) = 0) (h₂ : φ (ψ r) = 1) (P : ModuleCat.{0} R)
    (e : (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj P) ≅
      (ModuleCat.restrictScalars ψ).obj ((ModuleCat.restrictScalars φ).obj P))
    (m : (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj P)) : m = 0 := by
  have h0 : e.hom.hom m = 0 := by
    have h1 := e.hom.hom.map_smul r m
    have h2 : r • m = 0 := by
      rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def, h₁]
      exact zero_smul R (A := ↑P) _
    have h3 : r • e.hom.hom m = e.hom.hom m := by
      rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def, h₂]
      exact one_smul R (α := ↑P) _
    rw [h2, map_zero, h3] at h1
    exact h1.symm
  have h4 : e.inv.hom (e.hom.hom m) = m := congrArg (fun g => g.hom m) e.hom_inv_id
  rw [h0, map_zero] at h4
  exact h4.symm

/-- The composition of `act_tensor` cannot be reversed: for the endofunctors of `ℚ⟨x⟩`-modules
acting on themselves, with `V` and `W` the restrictions of scalars along `x ↦ 0` and along
`x ↦ 1`, the endofunctor of `V ⊗ W` is not isomorphic to that of `V` followed by that of `W`. -/
theorem composition_act_tensor_not_iso_comp :
    ∃ V W : ModuleCat.{0} (FreeAlgebra ℚ Unit) ⥤ ModuleCat.{0} (FreeAlgebra ℚ Unit),
      IsEmpty (composition.act (V ⊗ W) ≅ composition.act V ⋙ composition.act W) := by
  refine ⟨ModuleCat.restrictScalars (FreeAlgebra.lift ℚ fun _ : Unit => 0).toRingHom,
    ModuleCat.restrictScalars (FreeAlgebra.lift ℚ fun _ : Unit => 1).toRingHom, ⟨fun e => ?_⟩⟩
  exact one_ne_zero (α := FreeAlgebra ℚ Unit) (eq_zero_of_restrictScalars_iso
    (FreeAlgebra.lift ℚ fun _ : Unit => (0 : FreeAlgebra ℚ Unit)).toRingHom
    (FreeAlgebra.lift ℚ fun _ : Unit => (1 : FreeAlgebra ℚ Unit)).toRingHom
    (FreeAlgebra.ι ℚ ()) (by simp) (by simp)
    (ModuleCat.of (FreeAlgebra ℚ Unit) (FreeAlgebra ℚ Unit))
    (((e.app (𝟭 (ModuleCat.{0} (FreeAlgebra ℚ Unit)))).app
      (ModuleCat.of (FreeAlgebra ℚ Unit) (FreeAlgebra ℚ Unit))).symm) (1 : FreeAlgebra ℚ Unit))

end Examples

end CategoryTheory.EndofunctorActionSanity

namespace CategoryTheory.CentralFunctorSanity

universe v₁ u₁ v₂ u₂ v u

open MonoidalCategory

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- The tensor structure `T(X) ⊗ T(Y) ⟶ T(X ⊗ Y)` of a central functor. -/
def tensorator (T : CentralFunctor B C) (X Y : B) :
    T.toFunctor.obj X ⊗ T.toFunctor.obj Y ⟶ T.toFunctor.obj (X ⊗ Y) :=
  letI := T.braided.toMonoidal
  Functor.LaxMonoidal.μ T.toFunctor X Y

/-- A central functor carries the braiding of `B` to the half-braidings: up to the tensor
structure, the image of `c_{X,Y}` is the inverse of the half-braiding of `T(Y)` at the object
under `T(X)`, that is DGNO's `c_{T(X),T(Y)}`. -/
theorem tensorator_comp_map_braiding (T : CentralFunctor B C) (X Y : B) :
    (tensorator T X Y).f ≫ (T.toFunctor.map (β_ X Y).hom).f =
      ((T.toFunctor.obj Y).2.β (T.toFunctor.obj X).1).inv ≫ (tensorator T Y X).f := by
  let _ : BraidedCategory (Center C) := reverseBraiding (Center C)
  let _ : T.toFunctor.Braided := T.braided
  have h := congrArg Center.Hom.f (Functor.Braided.braided (F := T.toFunctor) X Y)
  rw [Center.comp_f, Center.comp_f] at h
  refine h.trans ?_
  congr 1
  show inv ((T.toFunctor.obj Y).2.β (T.toFunctor.obj X).1).hom = _
  simp

/-- The functor to `C` under a central functor preserves the unit object. -/
theorem nonempty_iso_unit (T : CentralFunctor B C) :
    Nonempty ((T.toFunctor.obj (𝟙_ B)).1 ≅ 𝟙_ C) :=
  letI := T.braided.toMonoidal
  ⟨(Center.forget C).mapIso (Functor.Monoidal.εIso T.toFunctor).symm⟩

/-- The functor to `C` under a central functor preserves tensor products. -/
theorem nonempty_iso_tensor (T : CentralFunctor B C) (X Y : B) :
    Nonempty ((T.toFunctor.obj (X ⊗ Y)).1 ≅ (T.toFunctor.obj X).1 ⊗ (T.toFunctor.obj Y).1) :=
  letI := T.braided.toMonoidal
  ⟨(Center.forget C).mapIso (Functor.Monoidal.μIso T.toFunctor X Y).symm⟩

/-- The braiding of DGNO on the centre: the braiding of `A` with `B` is the inverse of the
half-braiding of `B` at the object under `A`. -/
theorem reverseBraiding_hom_f (A B : Center C) :
    (@BraidedCategory.braiding _ _ _ (reverseBraiding (Center C)) A B).hom.f =
      (B.2.β A.1).inv := by
  show inv (B.2.β A.1).hom = _
  simp

end General

/-! ### A symmetric source -/

section Symmetric

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] [SymmetricCategory E]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- For a symmetric source, the case of a tensor category over a symmetric category, the choice
between the two braidings of the centre is harmless: a monoidal functor `F : E ⥤ Z(C)` with its
tensor structure is a central functor if and only if it is braided for the braiding of Mathlib
on the centre, the half-braiding of the first object at the second. -/
theorem exists_mk_iff_of_symmetric (F : E ⥤ Center C) [hF : F.Monoidal] :
    (∃ T : CentralFunctor E C, ∃ h, T = ⟨F, h⟩ ∧ h.toMonoidal = hF) ↔
      ∀ X Y : E, Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ X Y).hom =
        (β_ (F.obj X) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X := by
  have hrev : ∀ A B : Center C,
      (@BraidedCategory.braiding _ _ _ (reverseBraiding (Center C)) A B).hom = (β_ B A).inv :=
    fun _ _ => rfl
  constructor
  · rintro ⟨_, h, -, hμ⟩ X Y
    cases h with
    | mk b =>
      dsimp only at hμ
      subst hμ
      have h1 := b Y X
      rw [hrev] at h1
      rw [← cancel_mono (F.map (β_ Y X).hom), Category.assoc, Category.assoc, h1,
        Iso.hom_inv_id_assoc, ← F.map_comp, SymmetricCategory.symmetry, F.map_id,
        Category.comp_id]
  · intro hs
    refine ⟨_, @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraiding (Center C)) _ hF
      (fun X Y => ?_), rfl, rfl⟩
    rw [hrev, ← cancel_mono (F.map (β_ Y X).hom), Category.assoc,
      Category.assoc, hs Y X, Iso.inv_hom_id_assoc, ← F.map_comp, SymmetricCategory.symmetry,
      F.map_id, Category.comp_id]

end Symmetric

/-! ### The embedding of a braided category in its centre -/

section Embedding

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The embedding `X ↦ (X, c_{-,X})` of a braided category in its centre, a central functor
from `C` to itself. -/
noncomputable def embedding : CentralFunctor C C where
  toFunctor := Center.ofReverseBraided C
  braided :=
    letI : BraidedCategory (Center C) := reverseBraiding (Center C)
    { braided := fun X Y => by
        apply Center.ext
        simp only [Center.comp_f, reverseBraiding_hom_f]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- The embedding is the identity on underlying objects and morphisms; the half-braiding of the
image of `X` at `U` is the inverse of `c_{U,X}`, and the tensor structure is the identity. -/
theorem embedding_obj_map (X Y U : C) (f : X ⟶ Y) :
    ((embedding C).toFunctor.obj X).1 = X ∧ ((embedding C).toFunctor.map f).f = f ∧
      (((embedding C).toFunctor.obj X).2.β U).hom = (β_ U X).inv ∧
      (tensorator (embedding C) X Y).f = 𝟙 (X ⊗ Y) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Over a `k`-linear braided category the functor to `C` under the embedding is `k`-linear, as
the tensor functors of DGNO are: it carries `a • f + g` to `a • f + g`. -/
theorem embedding_map_smul_add {k : Type*} [CommRing k] [Preadditive C] [Linear k C] {X Y : C}
    (a : k) (f g : X ⟶ Y) :
    ((embedding C).toFunctor.map (a • f + g)).f =
      a • ((embedding C).toFunctor.map f).f + ((embedding C).toFunctor.map g).f :=
  rfl

/-- The other embedding `X ↦ (X, c_{X,-})`, with the tensor structure of Mathlib, is a central
functor exactly when the braiding of `C` is symmetric. -/
theorem exists_mk_ofBraided_iff :
    (∃ T : CentralFunctor C C, ∃ h, T = ⟨Center.ofBraided C, h⟩ ∧
      h.toMonoidal = (inferInstance : (Center.ofBraided C).Monoidal)) ↔
      ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · rintro ⟨_, h, -, hμ⟩ X Y
    cases h with
    | mk b =>
      dsimp only at hμ
      subst hμ
      have h1 := congrArg Center.Hom.f (b X Y)
      simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f,
        reverseBraiding_hom_f] at h1
      have h2 : (β_ X Y).hom = (β_ Y X).inv :=
        (Category.id_comp _).symm.trans (h1.trans (Category.comp_id _))
      rw [h2, Iso.inv_hom_id]
  · intro hs
    refine ⟨_, @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraiding (Center C)) _ inferInstance
      (fun X Y => ?_), rfl, rfl⟩
    apply Center.ext
    simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f,
      reverseBraiding_hom_f]
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    show (β_ X Y).hom = (β_ Y X).inv
    rw [← cancel_mono (β_ Y X).hom, hs, Iso.inv_hom_id]

end Embedding

/-! ### Linearity -/

section Linearity

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B] [Preadditive B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- Between `k`-linear categories the central functors of DGNO are `k`-linear: braided tensor
functors to the `k`-linear category `Z(C)`. It is the same to ask linearity of the functor `B ⥤ C`
under a central functor. -/
theorem additive_linear_iff_forget (T : CentralFunctor B C) {k : Type*} [Field k] [Linear k B]
    [Linear k C] [MonoidalLinear k C] :
    T.toFunctor.Additive ∧ T.toFunctor.Linear k ↔
      (T.toFunctor ⋙ Center.forget C).Additive ∧ (T.toFunctor ⋙ Center.forget C).Linear k :=
  ⟨fun h => ⟨⟨congrArg Center.Hom.f h.1.map_add⟩,
      ⟨fun f r => congrArg Center.Hom.f (h.2.map_smul f r)⟩⟩,
    fun h => ⟨⟨Center.ext _ _ h.1.map_add⟩, ⟨fun f r => Center.ext _ _ (h.2.map_smul f r)⟩⟩⟩

variable (B C) in
/-- The functor to the centre that is constant at the unit object, a central functor by the
isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
noncomputable def constUnit : CentralFunctor B C where
  toFunctor := (Functor.const B).obj (𝟙_ (Center C))
  braided :=
    letI : BraidedCategory (Center C) := reverseBraiding (Center C)
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => λ_ _
          μIso_hom_natural_left := fun _ _ => by simp
          μIso_hom_natural_right := fun _ _ => by simp
          associativity := fun _ _ _ => by simp [unitors_equal]
          left_unitality := fun _ => by simp
          right_unitality := fun _ => by simp [unitors_equal] }
      braided := fun _ _ => by
        change (λ_ (𝟙_ (Center C))).hom ≫ 𝟙 _ = (β_ (𝟙_ (Center C)) (𝟙_ _)).hom ≫ (λ_ _).hom
        rw [Category.comp_id, braiding_leftUnitor, unitors_equal] }

/-- A central functor need not be additive: the functor constant at the unit object carries `0` to
the identity of the unit object. It is no central functor of DGNO between tensor categories. -/
theorem not_additive_constUnit (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ (constUnit B C).toFunctor.Additive :=
  fun _ => h (congrArg Center.Hom.f ((constUnit B C).toFunctor.map_zero (𝟙_ B) (𝟙_ B)))

end Linearity

/-! ### A braided category that is not symmetric -/

section Three

open TensorCat

/-- In the pointed braided category of `ℤ/3` with `c_{x,y} = 2^(xy)` over `ℤ/7`, the embedding
`X ↦ (X, c_{X,-})` of Mathlib is not the functor of a central functor, whatever tensor
structure it is given: it is braided for the other braiding of the centre. -/
theorem not_exists_toFunctor_eq_ofBraided :
    ¬ ∃ T : CentralFunctor (Pointed Pointed.bicharThree) (Pointed Pointed.bicharThree),
      T.toFunctor = Center.ofBraided (Pointed Pointed.bicharThree) := by
  rintro ⟨T, hT⟩
  have h := tensorator_comp_map_braiding T ⟨1⟩ ⟨1⟩
  have hiso : IsIso (tensorator T ⟨1⟩ ⟨1⟩).f :=
    letI := T.braided.toMonoidal
    inferInstanceAs (IsIso ((Center.forget _).map (Functor.LaxMonoidal.μ T.toFunctor _ _)))
  obtain ⟨F, hF⟩ := T
  dsimp only at hT
  subst hT
  have key : ∀ s s' : ZMod 7, s * s' = 1 → s * 2 = 4 * s → False := by decide
  have h1 := congrArg Pointed.scalar (IsIso.hom_inv_id (tensorator ⟨_, hF⟩ ⟨1⟩ ⟨1⟩).f)
  have h2 := congrArg Pointed.scalar h
  rw [Pointed.scalar_comp] at h1 h2
  exact key _ _ h1 h2

end Three

/-! ### Link with the central functors for Mathlib's braiding of the centre -/

section Link

open Functor.LaxMonoidal

/-- The monoidal category `B` with the reverse braiding `c_{Y,X}⁻¹` of a braided category `B`
(`CategoryTheory.reverseBraiding`), as a type of its own, so that a statement shows which
braiding of `B` is meant. -/
def ReverseBraided (B : Type u₁) : Type u₁ := B

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- `ReverseBraided B` has the objects and the morphisms of `B`. -/
instance : Category.{v₁} (ReverseBraided B) := inferInstanceAs (Category.{v₁} B)

/-- `ReverseBraided B` has the tensor product of `B`. -/
instance : MonoidalCategory (ReverseBraided B) := inferInstanceAs (MonoidalCategory B)

/-- `ReverseBraided B` is braided by the reverse braiding `X ⊗ Y ≅ Y ⊗ X`, the inverse of the
braiding of `B` at `Y` and `X`. -/
instance : BraidedCategory (ReverseBraided B) := reverseBraiding B

/-- **Link with `BraidedCategory.CentralFunctor`**, the braided functors to the centre with the
braiding of Mathlib. A functor to the centre of `C` is the functor of a central functor from
`B`, braided for the braiding of DGNO on the centre, exactly when it is the functor of a central
functor in that sense from `ReverseBraided B`, which is `B` with the reverse braiding: reversing
the braiding of the centre amounts to reversing the braiding of the source. -/
theorem exists_toFunctor_eq_iff_exists_toCenter_eq (T : B ⥤ Center C) :
    (∃ G : CentralFunctor B C, G.toFunctor = T) ↔
      ∃ F : BraidedCategory.CentralFunctor (ReverseBraided B) C, F.toCenter = T := by
  show _ ↔ ∃ F : @BraidedCategory.CentralFunctor B _ _ (reverseBraiding B) C _ _,
    @BraidedCategory.CentralFunctor.toCenter B _ _ (reverseBraiding B) C _ _ F = T
  constructor
  · rintro ⟨⟨T, h⟩, rfl⟩
    cases h with
    | mk b =>
      rename_i hM
      refine ⟨@BraidedCategory.CentralFunctor.mk B _ _ (reverseBraiding B) C _ _ _
        (@Functor.Braided.mk B _ _ (reverseBraiding B) (Center C) _ _ _ _ hM fun X Y => ?_), rfl⟩
      have h1 : μ T Y X ≫ T.map (β_ Y X).hom = (β_ (T.obj X) (T.obj Y)).inv ≫ μ T X Y := b Y X
      change μ T X Y ≫ T.map (β_ Y X).inv = (β_ (T.obj X) (T.obj Y)).hom ≫ μ T Y X
      rw [← cancel_mono (T.map (β_ Y X).hom), Category.assoc, Category.assoc, h1,
        Iso.hom_inv_id_assoc, ← T.map_comp, Iso.inv_hom_id, T.map_id, Category.comp_id]
  · rintro ⟨F, rfl⟩
    cases F with
    | mk T =>
      rename_i hT
      cases hT with
      | mk b =>
        rename_i hM
        refine ⟨⟨T, @Functor.Braided.mk B _ _ _ (Center C) _ _ (reverseBraiding (Center C)) _ hM
          fun X Y => ?_⟩, rfl⟩
        have h1 : μ T Y X ≫ T.map (β_ X Y).inv = (β_ (T.obj Y) (T.obj X)).hom ≫ μ T X Y := b Y X
        change μ T X Y ≫ T.map (β_ X Y).hom = (β_ (T.obj Y) (T.obj X)).inv ≫ μ T Y X
        rw [Iso.eq_inv_comp, ← Category.assoc, ← h1, Category.assoc, ← T.map_comp,
          Iso.inv_hom_id, T.map_id, Category.comp_id]

/-- From a symmetric category the central functors and the braided functors to the centre with
the braiding of Mathlib have the same functors: there the reverse braiding is the braiding. -/
theorem exists_toFunctor_eq_iff_of_symmetric {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
    [SymmetricCategory E] (T : E ⥤ Center C) :
    (∃ G : CentralFunctor E C, G.toFunctor = T) ↔
      ∃ F : BraidedCategory.CentralFunctor E C, F.toCenter = T := by
  refine (exists_toFunctor_eq_iff_exists_toCenter_eq T).trans ?_
  show (∃ F : @BraidedCategory.CentralFunctor E _ _ (reverseBraiding E) C _ _,
    @BraidedCategory.CentralFunctor.toCenter E _ _ (reverseBraiding E) C _ _ F = T) ↔ _
  rw [SymmetricCategory.reverseBraiding_eq]

open TensorCat in
/-- The two notions differ without symmetry: on the pointed braided category of `ℤ/3` with
`c_{x,y} = 2^(xy)` over `ℤ/7`, the embedding `X ↦ (X, c_{X,-})` of Mathlib is braided for the
braiding of Mathlib on the centre, and it is the functor of no central functor. -/
theorem exists_toCenter_eq_ofBraided_and_not_exists_toFunctor_eq :
    (∃ F : BraidedCategory.CentralFunctor (Pointed Pointed.bicharThree)
        (Pointed Pointed.bicharThree),
      F.toCenter = Center.ofBraided (Pointed Pointed.bicharThree)) ∧
      ¬ ∃ T : CentralFunctor (Pointed Pointed.bicharThree) (Pointed Pointed.bicharThree),
        T.toFunctor = Center.ofBraided (Pointed Pointed.bicharThree) :=
  ⟨⟨@BraidedCategory.CentralFunctor.mk _ _ _ _ _ _ _ (Center.ofBraided _)
    { braided := fun X Y => Center.ext _ _
        (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by
          rw [Category.id_comp, Category.comp_id]) }, rfl⟩,
    not_exists_toFunctor_eq_ofBraided⟩

end Link

end CategoryTheory.CentralFunctorSanity

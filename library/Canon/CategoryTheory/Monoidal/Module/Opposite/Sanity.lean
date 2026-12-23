import Canon.CategoryTheory.Monoidal.Module.Opposite
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monad.EquivMon
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Canon.Aliases.CategoryE
import Canon.Lemmas.CategoryTheory.CountableProductVect
import Canon.Lemmas.CategoryTheory.IntegerRep
import Canon.Lemmas.CategoryTheory.ModuleCatNotFinitelyPresentable

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.MonObj

namespace CategoryTheory

section MathlibConventions

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- The tensor product of `Cᴹᵒᵖ` is reversed, `mop X ⊗ mop Y = mop (Y ⊗ X)` (fails if
Mathlib's convention were `mop (X ⊗ Y)`, i.e. not an opposite at all).

Catalogue: qt-def-opposite-monoidal-category. -/
theorem MonoidalOpposite.mop_tensorObj_mop (X Y : C) : mop X ⊗ mop Y = mop (Y ⊗ X) :=
  rfl

/-- The associator of `Cᴹᵒᵖ` is the inverse associator of `C` read backwards (fails for
the forward associator `α_ X Y Z`).

Catalogue: qt-def-opposite-monoidal-category. -/
theorem MonoidalOpposite.unmop_associator_hom (X Y Z : C) :
    (α_ (mop X) (mop Y) (mop Z)).hom.unmop = (α_ Z Y X).inv :=
  rfl

/-- The double opposite `A^mopbop` (Mathlib's braiding on `Cᴹᵒᵖ`) has braiding
`σ_{W,V} : W ⊗ V ⟶ V ⊗ W` at `(mop V, mop W)` (fails for either single-opposite braiding).

Catalogue: qt-def-double-opposite-a-mopbop. -/
theorem MonoidalOpposite.unmop_braiding_hom [BraidedCategory C] (V W : C) :
    (β_ (mop V) (mop W)).hom.unmop = (β_ W V).hom :=
  rfl

/-- `unmop : A^mopbop ⥤ A` is a braided functor for Mathlib's braiding on `Cᴹᵒᵖ`, so the
double opposite is braided equivalent to `A` through `σ` (fails for either single-opposite
braiding, for which `unmop` takes `σ_{V,W}` to `σ⁻¹_{W,V}`).

Catalogue: qt-def-double-opposite-a-mopbop. -/
theorem MonoidalOpposite.nonempty_braided_unmopFunctor [BraidedCategory C] :
    Nonempty (unmopFunctor C).Braided :=
  ⟨inferInstance⟩

end MathlibConventions

section MonoidalOppositeLinear

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {X Y : Cᴹᵒᵖ}

/-- `unmop` is additive on morphisms of `Cᴹᵒᵖ`: the addition of `A^{⊗-op}` is that of `A` (fails for
a preadditive structure on `Cᴹᵒᵖ` not transported from `C`).

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem MonoidalOpposite.unmop_add (f g : X ⟶ Y) : (f + g).unmop = f.unmop + g.unmop :=
  (unmopEquiv C).fullyFaithfulFunctor.map_preimage _

/-- `unmop` is `R`-linear on morphisms of `Cᴹᵒᵖ`: the scalar action of `A^{⊗-op}` is that of `A`
(fails for an `R`-linear structure on `Cᴹᵒᵖ` not transported from `C`).

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem MonoidalOpposite.unmop_smul (R : Type w) [Semiring R] [Linear R C] (r : R) (f : X ⟶ Y) :
    (r • f).unmop = r • f.unmop :=
  (unmopEquiv C).fullyFaithfulFunctor.map_preimage _

end MonoidalOppositeLinear

variable {k : Type w} [CommRing k]

section Tensor

variable (A : LFPCat.{w, v, u} k)

/-- `A.toPr` has the objects of `A` (fails if the underlying `Pr` object were any other category).

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.toPr_carrier : (A.toPr : Type u) = A :=
  rfl

variable [MonoidalCategory A] [LFPCat.IsTensorCategory A]

/-- In a tensor category in `Pr^c`, tensoring on the left with a compact object is a 1-morphism of
`Pr^c` (fails if compactness of `⊗` is dropped, leaving an E₁-algebra in `Pr` only).

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.IsTensorCategory.exists_hom_tensorLeft {X : A}
    (hX : IsFinitelyPresentable.{v} X) : ∃ F : A ⟶ A, ∀ Y, F.functor.obj Y = X ⊗ Y := by
  obtain ⟨h, -⟩ := Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A.toPr)
  obtain ⟨i₁, i₂, i₃⟩ := h X
  exact ⟨{ functor := (curriedTensor A).obj X
           isCompact := fun _ hY => LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hX hY },
    fun _ => rfl⟩

/-- The unit `𝟙 ⊗ 𝟙` is compact (fails if compactness of the unit `Vect ⟶ A` is dropped).

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.IsTensorCategory.isFinitelyPresentable_unit_tensor_unit :
    IsFinitelyPresentable.{v} (𝟙_ A ⊗ 𝟙_ A) :=
  LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj
    (LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit (A := A))
    (LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit (A := A))

/-- A tensor category in `Pr^c` is a right module category over itself (fails if the
action condition asks for `m ⊙ᵣ X` compact without `X` compact).

Catalogue: qt-def-module-category. -/
theorem LFPCat.isRightModuleCategory_self : LFPCat.IsRightModuleCategory A A :=
  { isBilinearCocontinuous_rightAction :=
      Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A.toPr)
    isFinitelyPresentable_actionObj := fun hm hX =>
      LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hm hX }

/-- A tensor category in `Pr^c` is a left module category over itself (fails if the
action condition asks for `X ⊙ₗ m` compact without `m` compact).

Catalogue: qt-def-module-category. -/
theorem LFPCat.isLeftModuleCategory_self : LFPCat.IsLeftModuleCategory A A :=
  { isBilinearCocontinuous_leftAction :=
      Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A.toPr)
    isFinitelyPresentable_actionObj := fun hX hm =>
      LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hX hm }

/-- The regular `(A, A)`-bimodule category structure of a tensor category `A` in `Pr^c`,
left and right actions by `⊗`, middle associativity the associator of `A` (the datum of
`LFPCat.exists_bimoduleCategory_self`; a closed model lives in the witness module).

Catalogue: qt-def-bimodule-category. -/
@[instance_reducible]
noncomputable def LFPCat.bimoduleCategorySelf : LFPCat.BimoduleCategory A A A :=
   { isBilinearCocontinuous_leftAction := Pr.IsTensorCategory.isBilinearCocontinuous_tensor
     isBilinearCocontinuous_rightAction := Pr.IsTensorCategory.isBilinearCocontinuous_tensor
     middleAssoc := fun a m b => α_ a m b
     middleAssoc_naturality_left := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selfLeftAction_actionHomLeft, selRightfAction_actionHomLeft, whiskerRight_tensor,
         Iso.hom_inv_id_assoc]
     middleAssoc_naturality_mid := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selfLeftAction_actionHomRight, selRightfAction_actionHomLeft, whisker_assoc,
         Category.assoc, Iso.inv_hom_id, Category.comp_id]
     middleAssoc_naturality_right := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selRightfAction_actionHomRight, tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id,
         Category.comp_id, selfLeftAction_actionHomRight]
     pentagon_left := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selfLeftAction_actionAssocIso, selRightfAction_actionHomLeft,
         selfLeftAction_actionHomRight, pentagon]
     pentagon_right := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selRightfAction_actionAssocIso_hom, selfLeftAction_actionHomRight,
         selRightfAction_actionHomLeft, pentagon_inv_hom_hom_hom_inv]
     triangle_left := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selfLeftAction_actionUnitIso, selRightfAction_actionHomLeft, leftUnitor_whiskerRight]
     triangle_right := by
       intros
       simp only [selfLeftAction_actionObj, selRightfAction_actionObj,
         selRightfAction_actionUnitIso, selfLeftAction_actionHomRight, whiskerLeft_rightUnitor,
         Iso.hom_inv_id_assoc]
     isFinitelyPresentable_leftAction := fun hX hm =>
       LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hX hm
     isFinitelyPresentable_rightAction := fun hm hY =>
       LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hm hY }

/-- A tensor category in `Pr^c` is an `(A, A)`-bimodule category over itself, with the
associator of `A` as middle associativity (fails if a compactness condition is too strong or the
middle associativity has the wrong shape).

Catalogue: qt-def-bimodule-category. -/
theorem LFPCat.exists_bimoduleCategory_self :
    ∃ h : LFPCat.BimoduleCategory A A A, ∀ a m b,
      MonoidalCategory.BimoduleAction.middleAssoc
        (self := h.toBimoduleCategory.toBimoduleAction) a m b = α_ a m b :=
  ⟨LFPCat.bimoduleCategorySelf A, fun _ _ _ => rfl⟩

variable (B M : LFPCat.{w, v, u} k) [MonoidalCategory B] [LFPCat.IsTensorCategory B]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]

/-- An `(A, B)`-bimodule category in `Pr^c` is a left `A`-module category in `Pr^c` (fails if the
left action is not required compact).

Catalogue: qt-def-bimodule-category. -/
theorem LFPCat.BimoduleCategory.isLeftModuleCategory [LFPCat.BimoduleCategory A B M] :
    LFPCat.IsLeftModuleCategory A M :=
  { isBilinearCocontinuous_leftAction :=
      Pr.IsLeftModuleCategory.isBilinearCocontinuous_leftAction (A := A.toPr) (M := M.toPr)
    isFinitelyPresentable_actionObj := fun hX hm =>
      LFPCat.BimoduleCategory.isFinitelyPresentable_leftAction (B := B) hX hm }

/-- An `(A, B)`-bimodule category in `Pr^c` is a right `B`-module category in `Pr^c` (fails if the
right action is not required compact).

Catalogue: qt-def-bimodule-category. -/
theorem LFPCat.BimoduleCategory.isRightModuleCategory [LFPCat.BimoduleCategory A B M] :
    LFPCat.IsRightModuleCategory B M :=
  { isBilinearCocontinuous_rightAction :=
      Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (A := B.toPr) (M := M.toPr)
    isFinitelyPresentable_actionObj := fun hm hY =>
      LFPCat.BimoduleCategory.isFinitelyPresentable_rightAction (A := A) hm hY }

end Tensor

section Braided

/-- The braiding of `A^mop` at `(mop V, mop W)` is `σ⁻¹_{V,W} : W ⊗ V ⟶ V ⊗ W` (fails for the
double-opposite braiding `σ_{W,V}`).

Catalogue: qt-def-opposite-in-the-first-multiplication-direction. -/
theorem MonoidalOpposite.firstOppositeBraiding_unmop (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [BraidedCategory C] (V W : C) :
    letI := MonoidalOpposite.firstOppositeBraiding C
    (β_ (mop V) (mop W)).hom.unmop = (β_ V W).inv :=
  rfl

/-- In a symmetric category the first opposite `A^mop` and the double opposite `A^mopbop`
(Mathlib's braiding on `Cᴹᵒᵖ`) coincide (fails for a braiding on `Cᴹᵒᵖ` not built from `σ`).

Catalogue: qt-def-opposite-in-the-first-multiplication-direction. -/
theorem MonoidalOpposite.firstOppositeBraiding_eq_of_symmetric (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    MonoidalOpposite.firstOppositeBraiding C = MonoidalOpposite.instBraiding := by
  dsimp only [MonoidalOpposite.firstOppositeBraiding, reverseBraiding]
  congr
  funext X Y
  exact Iso.ext (Quiver.Hom.unmop_inj
    (SymmetricCategory.braiding_swap_eq_inv_braiding (unmop X) (unmop Y)).symm)

end Braided

section Enveloping

/-- A monoid `G` as a monoid object of `Type u`. -/
noncomputable abbrev monOfMonoid (G : Type u) [Monoid G] : Mon (Type u) :=
  MonTypeEquivalenceMon.inverse.obj (MonCat.of G)

/-- For a monoid `G` in `Type`, the opposite monoid object multiplies as `Gᵐᵒᵖ`,
`a · b = b a` (fails if `M^op` is `M`, i.e. the symmetry is not inserted).

Catalogue: qt-def-enveloping-algebra-of-an-e1-algebra. -/
theorem Mon.mop_mul_type (G : Type u) [Monoid G] (a b : G) :
    μ[(Mon.mop (monOfMonoid G)).X] (a, b) = b * a :=
  rfl

/-- For a monoid `G` in `Type`, the enveloping algebra is `G × Gᵐᵒᵖ`:
`(a, b) (a', b') = (a a', b' b)` (fails for `G × G`, or for the factors in the other order).

Catalogue: qt-def-enveloping-algebra-of-an-e1-algebra. -/
theorem Mon.envelopingAlgebra_mul_type (G : Type u) [Monoid G] (a b a' b' : G) :
    μ[(Mon.envelopingAlgebra (monOfMonoid G)).X] ((a, b), (a', b')) = (a * a', b' * b) :=
  rfl

/-- For a monoid `G` in `Type`, `G` is a left `G × Gᵐᵒᵖ`-module by
`((a, b), c) ↦ a c b` (fails if the `M^op` factor acted on the left, or if `M^e` acted through
one factor only).

Catalogue: qt-def-enveloping-algebra-of-an-e1-algebra. -/
theorem Mon.envelopingAlgebra.smul_type (G : Type u) [Monoid G] (a b c : G) :
    γ[(Mon.envelopingAlgebra (monOfMonoid G)).X, (monOfMonoid G).X] ((a, b), c) = a * c * b := by
  change a * c * (1 * b) = a * c * b
  rw [_root_.one_mul]

end Enveloping

section RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (B : C) [MonObj B]

/-- Test: `B` with `μ` is a left `B`-module in `C` (the regular representation).

Catalogue: qt-con-category-of-modules-over-an-algebra-object. -/
theorem Mod.regular_smul : (γ[B, (Mod.regular B).X] : B ⊗ B ⟶ B) = μ[B] :=
  rfl

/-- Degenerate case: every object `X` is a left module over the trivial algebra `𝟙_ C`,
acting by the left unitor `λ_ X` (fails for an action that is not unital).

Catalogue: qt-con-category-of-modules-over-an-algebra-object. -/
theorem Mod.tensorUnit_smul (X : C) :
    (γ[𝟙_ C, (Mod.mk (A := 𝟙_ C) X).X] : 𝟙_ C ⊗ X ⟶ X) = (λ_ X).hom :=
  rfl

attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction

/-- `B` as a right module over itself by multiplication. -/
def RightMod.regular : RightMod C B :=
  letI : ModObj (mop B) B :=
    { smul := (μ[B] : B ⊗ B ⟶ B)
      one_smul := MonObj.mul_one B
      mul_smul := by
        change B ◁ μ[B] ≫ μ[B] = (α_ B B B).inv ≫ μ[B] ▷ B ≫ μ[B]
        simp only [MonObj.mul_assoc, Iso.inv_hom_id_assoc] }
  ⟨B⟩

/-- `B` is a right `B`-module by multiplication, `B ⊗ B ⟶ B` (fails if `mod_C-B` were left
modules, whose action has `B` on the other side).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.regular_smul : (γ[mop B, (RightMod.regular B).X] : B ⊗ B ⟶ B) = μ[B] :=
  rfl

/-- `C` acts on `mod_C-B` by tensoring on the left: `c ⊙ₗ B` has underlying object `c ⊗ B` and
right action `(c ⊗ B) ⊗ B ≅ c ⊗ (B ⊗ B) ⟶ c ⊗ B` (fails for the trivial action `c ⊙ₗ M = M`, or
for `c` tensored on the right).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.actionObj_regular_smul (c : C) :
    (γ[mop B, (c ⊙ₗ RightMod.regular B).X] : (c ⊗ B) ⊗ B ⟶ c ⊗ B) =
      (α_ c B B).hom ≫ c ◁ μ[B] :=
  rfl

/-- The unit of `C` acts on `mod_C-B` through the left unitor of `C` (fails for any other
unit isomorphism, e.g. the identity of a trivial action).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.actionUnitIso_hom (M : RightMod C B) :
    (actionUnitIso (C := C) M).hom.hom = (λ_ M.X).hom :=
  rfl

end RightMod

section RightModScoped

open scoped RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {B : C} [MonObj B]

example (c : C) (M : RightMod C B) : (c ⊙ₗ M).X = c ⊗ M.X :=
  rfl

example (M N : RightMod C B) (f : M ⟶ N) : M.X ⟶ N.X :=
  f.hom

end RightModScoped

section RightModLinear

open scoped RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {B : C} [MonObj B]

/-- The sum of two maps of right `B`-modules is computed in `C`, `(f + g).hom = f.hom + g.hom`
(fails for any other addition on module maps, or if `mod_C-B` had no preadditive structure).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.add_hom {M N : RightMod C B} (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom :=
  rfl

/-- A scalar multiple of a map of right `B`-modules is computed in `C`, `(r • f).hom = r • f.hom`
(fails for any other `k`-action on module maps, or if `mod_C-B` had no `k`-linear structure).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.smul_hom (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]
    {M N : RightMod C B} (r : R) (f : M ⟶ N) : (r • f).hom = r • f.hom :=
  rfl

/-- The action `c ⊙ₗ -` of `C` on `mod_C-B` is additive in the module variable,
`c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g` (fails if the addition of module maps were not that of `C`).

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.actionHomRight_add (c : C) {M N : RightMod C B} (f g : M ⟶ N) :
    c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g :=
  Mod.Hom.ext (MonoidalPreadditive.whiskerLeft_add _ _)

/-- Over a linear monoidal category the action on `mod_C-B` is linear in both variables. -/
theorem RightMod.leftAction_linear (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C]
    {c c' : C} (f f' : c ⟶ c') {M N : RightMod C B} (g g' : M ⟶ N) (r : R) :
    (f + f') ⊵ₗ M = f ⊵ₗ M + f' ⊵ₗ M ∧ (r • f) ⊵ₗ M = r • f ⊵ₗ M ∧
      c ⊴ₗ (g + g') = c ⊴ₗ g + c ⊴ₗ g' ∧ c ⊴ₗ (r • g) = r • c ⊴ₗ g :=
  ⟨Mod.Hom.ext (MonoidalPreadditive.add_whiskerRight _ _),
    Mod.Hom.ext (MonoidalLinear.smul_whiskerRight _ _ _),
    Mod.Hom.ext (MonoidalPreadditive.whiskerLeft_add _ _),
    Mod.Hom.ext (MonoidalLinear.whiskerLeft_smul _ _ _)⟩

end RightModLinear

end CategoryTheory

open Limits Opposite Cardinal Module

namespace CategoryTheory

namespace OppositeVectPrep

attribute [local instance] fact_isRegular_aleph0

/-- `Hom(ℚ, -)` is the forgetful functor of `ModuleCat ℚ`. -/
def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun x => by simp }

/-- `ℚ` is a finitely presentable object of `ModuleCat ℚ`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

/-- `ℚ` is a strong generator of `ModuleCat ℚ`. -/
theorem isStrongGenerator_self :
    (ObjectProperty.ofObj fun _ : Unit => ModuleCat.of ℚ ℚ).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x))
    simpa using congrArg (fun φ => φ.hom 1) this
  · have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
    have hsurj : Function.Surjective i.hom := fun y => by
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
      exact ⟨f.hom 1, by simpa using congrArg (fun φ => φ.hom 1) hf⟩
    exact (ConcreteCategory.isIso_iff_bijective i).2 ⟨hinj, hsurj⟩

/-- `Vect_ℚ` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_vect :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

/-- `Vect_ℚ` is locally presentable. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

/-- `Hom(X, -)`, valued in `ModuleCat ℚ`, followed by the forgetful functor is the
coyoneda functor of `X`. -/
def ihomForgetIso (X : ModuleCat.{0} ℚ) :
    ihom X ⋙ forget (ModuleCat.{0} ℚ) ≅ coyoneda.obj (op X) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- For compact `X`, the internal hom `Hom(X, -)` preserves filtered colimits. -/
theorem isFinitelyAccessible_ihom {X : ModuleCat.{0} ℚ} (hX : IsFinitelyPresentable.{0} X) :
    (ihom X).IsFinitelyAccessible.{0} := by
  have := hX
  rw [Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ => ?_⟩
  have : PreservesColimitsOfShape J (ihom X ⋙ forget (ModuleCat.{0} ℚ)) :=
    preservesColimitsOfShape_of_natIso (ihomForgetIso X).symm
  have : ReflectsColimitsOfShape J (forget (ModuleCat.{0} ℚ)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves (ihom X) (forget (ModuleCat.{0} ℚ))

/-- `X ⊗ Y` is compact for compact `X`, `Y` in `Vect_ℚ`. -/
theorem isFinitelyPresentable_tensorObj {X Y : ModuleCat.{0} ℚ}
    (hX : IsFinitelyPresentable.{0} X) (hY : IsFinitelyPresentable.{0} Y) :
    IsFinitelyPresentable.{0} (X ⊗ Y) := by
  have := hY
  have := isFinitelyAccessible_ihom hX
  exact (ihom.adjunction X).isCardinalPresentable_leftAdjoint_obj ℵ₀ Y

/-- `Vect_ℚ = ModuleCat ℚ` as an object of `Pr^c` (locally finitely presentable). -/
noncomputable def vectLFP : LFPCat.{0, 0, 1} ℚ :=
  @LFPCat.mk _ _ ⟨ModuleCat.{0} ℚ⟩ isLocallyFinitelyPresentable_vect

/-- The monoidal structure of `vectLFP`, that of `ModuleCat ℚ`. -/
noncomputable instance : MonoidalCategory vectLFP :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

/-- The symmetric structure of `vectLFP`, that of `ModuleCat ℚ`. -/
noncomputable instance : SymmetricCategory vectLFP :=
  inferInstanceAs (SymmetricCategory (ModuleCat.{0} ℚ))

/-- `X ⊗ -` is cocontinuous on `Vect_ℚ` (left adjoint to `Hom(X, -)`). -/
instance preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- `- ⊗ Y` is cocontinuous on `Vect_ℚ`. -/
instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- `X ⊗ -` is additive on `Vect_ℚ`. -/
theorem additive_tensorLeft (X : ModuleCat.{0} ℚ) : (tensorLeft X).Additive :=
  inferInstance

/-- `- ⊗ Y` is additive on `Vect_ℚ`. -/
theorem additive_tensorRight (Y : ModuleCat.{0} ℚ) : (tensorRight Y).Additive :=
  inferInstance

/-- `- ⊗ Y` is `ℚ`-linear on `Vect_ℚ`. -/
theorem linear_tensorRight (Y : ModuleCat.{0} ℚ) : (tensorRight Y).Linear ℚ :=
  inferInstance

/-- `⊗ : Vect_ℚ × Vect_ℚ → Vect_ℚ` is linear and cocontinuous in each variable. -/
theorem isBilinearCocontinuous_tensor :
    Pr.IsBilinearCocontinuous ℚ (C := vectLFP.toPr) (D := vectLFP.toPr) (E := vectLFP.toPr)
      (curriedTensor vectLFP.toPr) :=
  ⟨fun (X : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorLeft X).Additive),
      (inferInstance : (tensorLeft X).Linear ℚ), preservesColimits_tensorLeft X⟩,
    fun (Y : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorRight Y).Additive),
      (inferInstance : (tensorRight Y).Linear ℚ), preservesColimits_tensorRight Y⟩⟩

/-- `Vect_ℚ` as an object of `Pr ℚ`. -/
noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk _ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

/-- The monoidal structure of `vectPr`, that of `ModuleCat ℚ`. -/
noncomputable instance : MonoidalCategory vectPr := inferInstanceAs (MonoidalCategory (ModuleCat ℚ))

/-- The symmetric structure of `vectPr`, that of `ModuleCat ℚ`. -/
noncomputable instance : SymmetricCategory vectPr :=
  inferInstanceAs (SymmetricCategory (ModuleCat ℚ))

/-- The morphism `ℚ ⟶ X`, `1 ↦ x`. -/
noncomputable def elt {X : ModuleCat.{0} ℚ} (x : X) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)

/-- `elt x ≫ f = elt (f x)`. -/
@[reassoc]
theorem elt_comp {X Y : ModuleCat.{0} ℚ} (x : X) (f : X ⟶ Y) : elt x ≫ f = elt (f x) := by
  ext : 1
  apply LinearMap.ext_ring
  simp [elt]

/-- A basis of `X` exhibits `X` as a coproduct of copies of `ℚ`. -/
noncomputable def basisCofan (X : ModuleCat.{0} ℚ) :
    Cofan fun _ : Free.ChooseBasisIndex ℚ X => 𝟙_ (ModuleCat.{0} ℚ) :=
  Cofan.mk X fun i => elt (Free.chooseBasis ℚ X i)

/-- `basisCofan X` is a coproduct. -/
noncomputable def basisCofanIsColimit (X : ModuleCat.{0} ℚ) : IsColimit (basisCofan X) :=
  Cofan.IsColimit.mk _
    (fun s => ModuleCat.ofHom ((Free.chooseBasis ℚ X).constr ℚ fun i => (s.inj i).hom 1))
    (fun s _ => by
      ext : 1
      apply LinearMap.ext_ring
      simp [basisCofan, elt])
    (fun s m hm => by
      refine ModuleCat.hom_ext (Eq.symm (Basis.constr_eq _ ℚ fun i => ?_))
      have h1 : ((basisCofan X).inj i ≫ m).hom 1 = m.hom (Free.chooseBasis ℚ X i) := by
        change m.hom (LinearMap.toSpanSingleton ℚ X _ 1) = _
        simp
      exact (congrArg (fun φ => φ.hom (1 : ℚ)) (hm i)).symm.trans h1)

/-- `elt x` is the linear combination of the `elt` of the basis vectors. -/
theorem elt_eq_sum {X : ModuleCat.{0} ℚ} (x : X) :
    elt x = ∑ i ∈ ((Free.chooseBasis ℚ X).repr x).support,
      (Free.chooseBasis ℚ X).repr x i • elt (Free.chooseBasis ℚ X i) := by
  ext : 1
  apply LinearMap.ext_ring
  have := (Free.chooseBasis ℚ X).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
  simpa [elt] using this.symm

section EilenbergWatts

variable {E : Type u} [Category.{0} E]

variable [Preadditive E] [Linear ℚ E] (F G : ModuleCat.{0} ℚ ⥤ E) [F.Additive] [G.Additive]
  [PreservesColimitsOfSize.{0, 0} F]

/-- The extension of `e : F ℚ ⟶ G ℚ` to `F X ⟶ G X`, along a basis of `X`. -/
noncomputable def extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) (X : ModuleCat.{0} ℚ) :
    F.obj X ⟶ G.obj X :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X))
    fun i => e ≫ G.map (elt (Free.chooseBasis ℚ X i))

/-- `extendApp e` restricts to `e` along every `elt x`. -/
@[reassoc]
theorem map_elt_extendApp (e : F.obj (𝟙_ _) ⟶ G.obj (𝟙_ _)) {X : ModuleCat.{0} ℚ} (x : X) :
    F.map (elt x) ≫ extendApp F G e X = e ≫ G.map (elt x) := by
  rw [elt_eq_sum x, F.map_sum, G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit F _ _ (basisCofanIsColimit X)) _ i

end EilenbergWatts

section Square

variable {E : Pr.{0, 0, 1} ℚ}

/-- `X ⊗ -` is cocontinuous on `vectPr`. -/
instance (X : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ)

/-- `- ⊗ Y` is cocontinuous on `vectPr`. -/
instance (Y : vectPr) : PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ)

/-- `X ⊗ -` is additive on `vectPr`. -/
instance (X : vectPr) : (tensorLeft X).Additive :=
  additive_tensorLeft X

/-- `- ⊗ Y` is additive on `vectPr`. -/
instance (Y : vectPr) : (tensorRight Y).Additive :=
  additive_tensorRight Y

/-- `- ⊗ Y` is `ℚ`-linear on `vectPr`. -/
instance (Y : vectPr) : (tensorRight Y).Linear ℚ :=
  linear_tensorRight Y

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is additive. -/
instance (F : vectPr ⟶ E) :
    @Functor.Additive (ModuleCat.{0} ℚ) E (ModuleCat.moduleCategory ℚ) _ ModuleCat.instPreadditive _
      F.functor :=
  F.additive

/-- A 1-morphism out of `vectPr`, as a functor out of `ModuleCat ℚ`, is cocontinuous. -/
instance (F : vectPr ⟶ E) :
    @PreservesColimitsOfSize.{0, 0} (ModuleCat.{0} ℚ) (ModuleCat.moduleCategory ℚ) E _ F.functor :=
  F.preservesColimits

end Square

end OppositeVectPrep

open OppositeVectPrep in
/-- `Vect_ℚ` with its usual tensor product is a tensor category in `Pr^c` (an E₁-algebra in
`Pr^c`): `⊗` is `ℚ`-linear and cocontinuous in each variable, the unit `ℚ` is compact, and the
tensor product of compact (finite-dimensional) spaces is compact.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
instance vectTensor_prepWitness : LFPCat.IsTensorCategory vectLFP where
  isBilinearCocontinuous_tensor := isBilinearCocontinuous_tensor
  isFinitelyPresentable_tensorUnit := isFinitelyPresentable_self
  isFinitelyPresentable_tensorObj hX hY := isFinitelyPresentable_tensorObj hX hY

/-- `Vect_ℚ` is a right module category over itself in `Pr^c`, acting by `m ⊙ᵣ X = m ⊗ X`.

Catalogue: qt-def-module-category. -/
theorem vectRightMod_prepWitness :
    LFPCat.IsRightModuleCategory OppositeVectPrep.vectLFP OppositeVectPrep.vectLFP :=
  LFPCat.isRightModuleCategory_self OppositeVectPrep.vectLFP

/-- `Vect_ℚ` is a left module category over itself in `Pr^c`, acting by `X ⊙ₗ m = X ⊗ m`.

Catalogue: qt-def-module-category. -/
theorem vectLeftMod_prepWitness :
    LFPCat.IsLeftModuleCategory OppositeVectPrep.vectLFP OppositeVectPrep.vectLFP :=
  LFPCat.isLeftModuleCategory_self OppositeVectPrep.vectLFP

/-- `Vect_ℚ` is a `(Vect_ℚ, Vect_ℚ)`-bimodule category in `Pr^c`, both actions by `⊗`, middle
associativity the associator `(a ⊗ m) ⊗ b ≅ a ⊗ (m ⊗ b)`.

Catalogue: qt-def-bimodule-category. -/
@[instance_reducible]
noncomputable def vectBimod_prepWitness :
    LFPCat.BimoduleCategory OppositeVectPrep.vectLFP OppositeVectPrep.vectLFP
      OppositeVectPrep.vectLFP :=
  LFPCat.bimoduleCategorySelf OppositeVectPrep.vectLFP

/-- The middle associativity of `vectBimod_prepWitness` is the associator of `Vect_ℚ`,
`(a ⊗ m) ⊗ b ≅ a ⊗ (m ⊗ b)`.

Catalogue: qt-def-bimodule-category. -/
theorem vectBimod_prepWitness_middleAssoc (a m b : OppositeVectPrep.vectLFP) :
    MonoidalCategory.BimoduleAction.middleAssoc
      (self := vectBimod_prepWitness.toBimoduleCategory.toBimoduleAction) a m b = α_ a m b :=
  rfl

end CategoryTheory

namespace CategoryTheory

section FloorAgreement

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- Mathlib agreement: the braiding `MonoidalOpposite.instBraiding` of `Cᴹᵒᵖ` is the double
opposite `A^mopbop`, with braiding `σ_{W,V}` at `(mop V, mop W)`, i.e. the image under `mop` of
`β_ W V : W ⊗ V ≅ V ⊗ W` (fails for either single-opposite braiding `σ_{V,W}` or `σ⁻¹_{W,V}`).

Catalogue: qt-def-double-opposite-a-mopbop. -/
theorem instBraiding_mathlib_agreement [BraidedCategory C] (V W : C) :
    @BraidedCategory.braiding Cᴹᵒᵖ _ _ MonoidalOpposite.instBraiding (mop V) (mop W) =
      (β_ W V).mop :=
  rfl

/-- Mathlib agreement: `MonoidalOpposite C` is the multiplication opposite `C^mop`, with reversed
tensor product `mop X ⊗ mop Y = mop (Y ⊗ X)` and the inverse associativity constraint.

Catalogue: qt-def-opposite-monoidal-category. -/
theorem monoidalOpposite_mathlib_agreement (X Y Z : C) :
    (mop X ⊗ mop Y : MonoidalOpposite C) = mop (Y ⊗ X) ∧
      (α_ (mop X) (mop Y) (mop Z)).hom.unmop = (α_ Z Y X).inv :=
  ⟨rfl, rfl⟩

/-- Mathlib agreement: a morphism of `Mod C A` is exactly a map in `C` of the underlying objects
commuting with the actions of `A`, `γ ≫ f = (A ◁ f) ≫ γ`.

Catalogue: qt-con-category-of-modules-over-an-algebra-object. -/
theorem mod_mathlib_agreement {A : C} [MonObj A] (M N : Mod C A) (f : M.X ⟶ N.X) :
    (∃ g : M ⟶ N, g.hom = f) ↔ γ[A, M.X] ≫ f = A ◁ f ≫ γ[A, N.X] := by
  constructor
  · rintro ⟨g, rfl⟩
    exact IsModHom.smul_hom (A := A) (f := g.hom)
  · intro h
    exact ⟨Mod.Hom.mk' f h, rfl⟩

end FloorAgreement

section FloorRightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (B : C) [MonObj B]

attribute [local instance] endofunctorMonoidalCategory

/-- `mod_C-B` is a left `C`-module category: with the action `RightMod.leftAction`, the functor
`c ↦ c ⊙ₗ -` is a monoidal functor `C ⥤ (mod_C-B ⥤ mod_C-B)ᴹᵒᵖ` (the pentagon and unit coherence
of a module category). Fails for bare action data `c ⊙ₗ M`, `αₗ`, `λₗ` without the coherence
laws, which is not a module category.

Catalogue: qt-con-module-category-of-right-modules-over-an-algebra. -/
theorem RightMod.nonempty_curriedActionMop_monoidal :
    letI : MonoidalLeftAction C (RightMod C B) := RightMod.leftAction
    Nonempty (curriedActionMop C (RightMod C B)).Monoidal :=
  ⟨inferInstance⟩

end FloorRightMod

end CategoryTheory

namespace AliasAgreement.CategoryE
open CategoryTheory MonoidalCategory Limits Opposite MonoidalOpposite ZeroObject

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-opposite-monoidal-category. -/
theorem monoidalOpposite_agreement {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (X Y Z : C) :
    ((mopEquiv C).functor.obj X = mop X ∧
      ∀ {X' Y' : C} (f : X' ⟶ Y'), (mopEquiv C).functor.map f = f.mop) ∧
    (∀ {X' Y' Z' : C} (f : X' ⟶ Y') (g : Y' ⟶ Z'), (f ≫ g).mop = f.mop ≫ g.mop) ∧
    (∀ X' : C, (𝟙 X').mop = 𝟙 (mop X')) ∧
    mop X ⊗ mop Y = mop (Y ⊗ X) ∧
    (∀ {X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), f.mop ⊗ₘ g.mop = (g ⊗ₘ f).mop) ∧
    (α_ (mop X) (mop Y) (mop Z)).hom = (α_ Z Y X).inv.mop :=
  Aliases.CategoryE.monoidalOpposite_agreement X Y Z

end AliasAgreement.CategoryE

namespace CategoryTheory

section CompactPairs

open OppositeVectPrep

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `ℚ ⊗ ℚ^(ℕ) ≅ ℚ^(ℕ)` is not a compact object of `Vect_ℚ`. -/
theorem not_isFinitelyPresentable_unit_tensor_finsupp :
    ¬ IsFinitelyPresentable.{0} (𝟙_ (ModuleCat.{0} ℚ) ⊗ ModuleCat.of ℚ (ℕ →₀ ℚ)) := fun h =>
  ModuleCat.not_isFinitelyPresentable_finsupp_nat ℚ
    (@isCardinalPresentable_of_iso _ _ _ _ (λ_ (ModuleCat.of ℚ (ℕ →₀ ℚ))) Cardinal.aleph0 _ h)

/-- The compactness clause of a tensor category in `Pr^c` concerns pairs of compact objects only:
`Vect_ℚ` is one, its unit line `ℚ` is compact and `ℚ ⊗ ℚ^(ℕ) ≅ ℚ^(ℕ)` is not. So asking `X ⊗ Y`
to be compact for compact `X` and every `Y` would exclude `Vect_ℚ`.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.exists_isTensorCategory_not_isFinitelyPresentable :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsTensorCategory A) (X Y : A),
      IsFinitelyPresentable.{0} X ∧ ¬ IsFinitelyPresentable.{0} (X ⊗ Y) :=
  ⟨vectLFP, inferInstance, inferInstance, ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ),
    isFinitelyPresentable_self, not_isFinitelyPresentable_unit_tensor_finsupp⟩

/-- The compactness clause of a right module category in `Pr^c` concerns pairs of compact
objects only: in the regular right module `Vect_ℚ` over `Vect_ℚ`, the line `ℚ` is compact while
`ℚ ⊙ᵣ ℚ^(ℕ) ≅ ℚ^(ℕ)` is not. So asking `m ⊙ᵣ X` to be compact for compact `m` and every `X`
would exclude the regular module.

Catalogue: qt-def-module-category. -/
theorem LFPCat.exists_isRightModuleCategory_not_isFinitelyPresentable :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsTensorCategory A)
      (M : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalRightAction A M)
      (_ : LFPCat.IsRightModuleCategory A M) (m : M) (X : A),
      IsFinitelyPresentable.{0} m ∧ ¬ IsFinitelyPresentable.{0} (m ⊙ᵣ X) :=
  ⟨vectLFP, inferInstance, inferInstance, vectLFP, inferInstance, vectRightMod_prepWitness,
    ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ), isFinitelyPresentable_self,
    not_isFinitelyPresentable_unit_tensor_finsupp⟩

/-- The compactness clause of a left module category in `Pr^c` concerns pairs of compact objects
only: in the regular left module `Vect_ℚ` over `Vect_ℚ`, the line `ℚ` is compact while
`ℚ ⊙ₗ ℚ^(ℕ) ≅ ℚ^(ℕ)` is not. So asking `X ⊙ₗ m` to be compact for compact `X` and every `m`
would exclude the regular module.

Catalogue: qt-def-module-category. -/
theorem LFPCat.exists_isLeftModuleCategory_not_isFinitelyPresentable :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsTensorCategory A)
      (M : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalLeftAction A M)
      (_ : LFPCat.IsLeftModuleCategory A M) (X : A) (m : M),
      IsFinitelyPresentable.{0} X ∧ ¬ IsFinitelyPresentable.{0} (X ⊙ₗ m) :=
  ⟨vectLFP, inferInstance, inferInstance, vectLFP, inferInstance, vectLeftMod_prepWitness,
    ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ), isFinitelyPresentable_self,
    not_isFinitelyPresentable_unit_tensor_finsupp⟩

end CompactPairs

end CategoryTheory

namespace CategoryTheory

section BimoduleClauses

variable {k : Type w} [CommRing k] (A B M : LFPCat.{w, v, u} k) [MonoidalCategory A]
  [LFPCat.IsTensorCategory A] [MonoidalCategory B] [LFPCat.IsTensorCategory B]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]

/-- Characterisation: an `(A, B)`-bimodule category in `Pr^c` is the same thing as a bimodule
category in `Pr` both of whose actions send pairs of compact objects to compact objects. Forgetting
to the underlying bimodule category in `Pr`, together with the two compactness clauses, is a
bijection (fails if either compactness clause is missing, or if further data were asked for). -/
theorem LFPCat.BimoduleCategory.bijective_forget :
    Function.Bijective (fun h : LFPCat.BimoduleCategory A B M =>
      (⟨h.toBimoduleCategory, fun hX hm => h.isFinitelyPresentable_leftAction hX hm,
        fun hm hY => h.isFinitelyPresentable_rightAction hm hY⟩ :
        {_h : Pr.BimoduleCategory A.toPr B.toPr M.toPr //
          (∀ {X : A} {m : M}, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} m →
            IsFinitelyPresentable.{v} (X ⊙ₗ m)) ∧
          ∀ {m : M} {Y : B}, IsFinitelyPresentable.{v} m → IsFinitelyPresentable.{v} Y →
            IsFinitelyPresentable.{v} (m ⊙ᵣ Y)})) := by
  refine ⟨fun h h' e => ?_, fun ⟨h, hl, hr⟩ => ⟨{ toBimoduleCategory := h
                                                  isFinitelyPresentable_leftAction := hl
                                                  isFinitelyPresentable_rightAction := hr }, rfl⟩⟩
  have e' : h.toBimoduleCategory = h'.toBimoduleCategory := congrArg Subtype.val e
  cases h
  cases h'
  cases e'
  rfl

end BimoduleClauses

section BimoduleNonInstance

open OppositeVectPrep

/-- Non-instance: on the regular bimodule `Vect_ℚ` over `(Vect_ℚ, Vect_ℚ)`, twice the associator
`Γ = 2 α` is not a middle associativity constraint, since the triangle with the unit of the left
action fails. So the coherence laws of the middle associativity are not vacuous. -/
theorem LFPCat.not_exists_bimoduleCategory_vect_two_associator :
    ¬ ∃ h : LFPCat.BimoduleCategory vectLFP vectLFP vectLFP, ∀ a m b : vectLFP,
      (MonoidalCategory.BimoduleAction.middleAssoc
        (self := h.toBimoduleCategory.toBimoduleAction) a m b).hom =
          (α_ a m b).hom + (α_ a m b).hom := by
  rintro ⟨h, hΓ⟩
  have h1 := MonoidalCategory.BimoduleAction.triangle_left
    (self := h.toBimoduleCategory.toBimoduleAction) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))
  erw [hΓ] at h1
  have h2 : (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))).hom =
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ 𝟙_ (ModuleCat.{0} ℚ) := by
    monoidal
  have h3 : ((α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom +
      (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom) ≫
        (λ_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ))).hom =
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ 𝟙_ (ModuleCat.{0} ℚ) := h1
  rw [Preadditive.add_comp, h2] at h3
  have h4 : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ 𝟙_ (ModuleCat.{0} ℚ) = 0 := by
    simpa using h3
  have h5 : ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ 𝟙_ (ModuleCat.{0} ℚ)).hom
      (((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
    rw [h4]
    rfl
  simp at h5
  exact absurd (congrArg (TensorProduct.lid ℚ ℚ) h5) (by simp)

end BimoduleNonInstance

section TensorClauses

variable {k : Type w} [CommRing k] (A : LFPCat.{w, v, u} k) [MonoidalCategory A]

/-- Characterisation: a tensor category in `Pr^c` is a tensor category in `Pr` whose unit is compact
and whose tensor product sends two compact objects to a compact object. Forgetting to the tensor
category in `Pr`, together with the two compactness clauses, is a bijection (fails if either
compactness clause is missing, or if anything further were asked for). -/
theorem LFPCat.IsTensorCategory.bijective_forget :
    Function.Bijective (fun h : LFPCat.IsTensorCategory A =>
      (⟨h.toIsTensorCategory, h.isFinitelyPresentable_tensorUnit,
        fun hX hY => h.isFinitelyPresentable_tensorObj hX hY⟩ :
        Pr.IsTensorCategory k A.toPr ∧ IsFinitelyPresentable.{v} (𝟙_ A) ∧
          ∀ {X Y : A}, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
            IsFinitelyPresentable.{v} (X ⊗ Y))) :=
  ⟨fun _ _ _ => rfl, fun ⟨h, hu, ht⟩ =>
    ⟨{ toIsTensorCategory := h
       isFinitelyPresentable_tensorUnit := hu
       isFinitelyPresentable_tensorObj := ht }, rfl⟩⟩

end TensorClauses

section UnitNotCompact

open CountableProductVect

/-- The compactness of the unit does not follow from the other clauses of a tensor category in
`Pr^c`: the sequences `(V₀, V₁, …)` of rational vector spaces with the termwise tensor product are
a tensor category in `Pr`, the tensor product of two compact sequences is compact, and the unit,
the constant sequence `(ℚ, ℚ, …)`, is not compact.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.exists_isTensorCategory_toPr_not_isFinitelyPresentable_tensorUnit :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A), Pr.IsTensorCategory ℚ A.toPr ∧
      (∀ X Y : A, IsFinitelyPresentable.{0} X → IsFinitelyPresentable.{0} Y →
        IsFinitelyPresentable.{0} (X ⊗ Y)) ∧ ¬ IsFinitelyPresentable.{0} (𝟙_ A) :=
  ⟨lfpCat, inferInstance, ⟨isBilinearCocontinuous_curriedTensor⟩,
    fun _ _ hX hY => isFinitelyPresentable_tensorObj hX hY, not_isFinitelyPresentable_tensorUnit⟩

/-- Non-example: the sequences of rational vector spaces with the termwise tensor product are not
a tensor category in `Pr^c`, their unit being not compact.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.not_isTensorCategory_countableProductVect : ¬ LFPCat.IsTensorCategory lfpCat :=
  fun h => not_isFinitelyPresentable_tensorUnit h.isFinitelyPresentable_tensorUnit

end UnitNotCompact

section TensorNotCompact

open IntegerRep

/-- The compactness of the tensor product of two compact objects does not follow from the other
clauses of a tensor category in `Pr^c`: the rational representations of the group `ℤ`, of any
dimension, are a tensor category in `Pr` with compact unit, the regular representation `ℚ[ℤ]` is
compact, and its tensor square is not.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.exists_isTensorCategory_toPr_not_isFinitelyPresentable_tensorObj :
    ∃ (A : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A), Pr.IsTensorCategory ℚ A.toPr ∧
      IsFinitelyPresentable.{0} (𝟙_ A) ∧
        ∃ X : A, IsFinitelyPresentable.{0} X ∧ ¬ IsFinitelyPresentable.{0} (X ⊗ X) :=
  ⟨lfpCat, inferInstance, ⟨isBilinearCocontinuous_curriedTensor⟩, isFinitelyPresentable_tensorUnit,
    regular, isFinitelyPresentable_regular, not_isFinitelyPresentable_tensorObj⟩

/-- Non-example: the rational representations of the group `ℤ` are not a tensor category in
`Pr^c`, the tensor product of two compact representations not being compact in general.

Catalogue: qt-def-tensor-category-e1-algebra-in-pr. -/
theorem LFPCat.not_isTensorCategory_integerRep : ¬ LFPCat.IsTensorCategory lfpCat := fun h =>
  not_isFinitelyPresentable_tensorObj
    (h.isFinitelyPresentable_tensorObj isFinitelyPresentable_regular isFinitelyPresentable_regular)

end TensorNotCompact

section RightModAction

open scoped RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {B : C} [MonObj B]

/-- The left action of `C` on `mod_C-B` carried by `RightMod.leftAction` is the tensor product on
underlying objects, `(c ⊙ₗ M).X = c ⊗ M.X` (fails if the action were on the other side, or if
the instance carried another action structure than `RightMod.tensorLeftStruct`). -/
theorem RightMod.leftAction_actionObj_X (c : C) (M : RightMod C B) :
    (RightMod.leftAction.toMonoidalLeftActionStruct.actionObj c M).X = c ⊗ M.X :=
  rfl

/-- The action of `B` on `c ⊙ₗ M`, for every right module `M`: reassociate, then act on `M`. -/
theorem RightMod.leftAction_smul (c : C) (M : RightMod C B) :
    (γ[mop B, (c ⊙ₗ M).X] : (c ⊗ M.X) ⊗ B ⟶ c ⊗ M.X) =
      (α_ c M.X B).hom ≫ c ◁ (γ[mop B, M.X] : M.X ⊗ B ⟶ M.X) :=
  rfl

/-- Morphisms act on underlying objects by whiskering, in either variable. -/
theorem RightMod.leftAction_hom {c c' : C} (f : c ⟶ c') {M N : RightMod C B} (g : M ⟶ N) :
    (f ⊵ₗ M).hom = f ▷ M.X ∧ (c ⊴ₗ g).hom = c ◁ g.hom :=
  ⟨rfl, rfl⟩

/-- The associativity constraint of the action is the associator of `C`. -/
theorem RightMod.leftAction_actionAssocIso_hom (c c' : C) (M : RightMod C B) :
    (actionAssocIso c c' M).hom.hom = (α_ c c' M.X).hom :=
  rfl

/-- **Acting by `c'` and then by `c` is acting by `c ⊗ c'`, element by element**: the associativity
constraint sends `(c ⊗ c') ⊙ₗ m` to `c ⊙ₗ (c' ⊙ₗ m)` for every element `m` of a module.  So also in a
braided category it moves the acting objects neither past nor around each other. -/
theorem RightMod.leftAction_assoc_element [BraidedCategory C] (c c' : C) (M : RightMod C B)
    (m : 𝟙_ C ⟶ M.X) :
    (ρ_ (c ⊗ c')).inv ≫ (c ⊗ c') ◁ m ≫ (actionAssocIso c c' M).hom.hom =
      c ◁ ((ρ_ c').inv ≫ c' ◁ m) := by
  change (ρ_ (c ⊗ c')).inv ≫ (c ⊗ c') ◁ m ≫ (α_ c c' M.X).hom = _
  monoidal

/-- For a monoid `G` in types and a set `X`, the group acts on `X × G`, the module `X ⊙ₗ G`, on
the second factor: `(x, g) · h = (x, g * h)`. -/
theorem RightMod.leftAction_smul_type (G : Type) [Monoid G] (X : Type) (x : X) (g h : G) :
    (γ[mop (monOfMonoid G).X, (X ⊙ₗ RightMod.regular (monOfMonoid G).X).X] :
        (X ⊗ (monOfMonoid G).X) ⊗ (monOfMonoid G).X ⟶ X ⊗ (monOfMonoid G).X) ((x, g), h) =
      (x, g * h) :=
  rfl

/-- Two copies of a point acted on by the trivial monoid are two points: the action of a
two-element set is not trivial. -/
theorem RightMod.leftAction_bool_type :
    Nonempty ((Bool ⊙ₗ RightMod.regular (monOfMonoid PUnit).X).X ≃ Bool) :=
  ⟨Equiv.prodPUnit Bool⟩

/-- A map out of `c ⊙ₗ B` for the regular module `B` is a map out of `c`, composed with the unit
and extended by the action of `B`: `c ⊙ₗ B` is the free right `B`-module on `c`, as in the
identification of `C` acting on `mod_C-B` with tensoring free modules. -/
def RightMod.leftActionRegularHomEquiv (c : C) (N : RightMod C B) :
    ((c ⊙ₗ RightMod.regular B) ⟶ N) ≃ (c ⟶ N.X) where
  toFun f := (ρ_ c).inv ≫ c ◁ η[B] ≫ f.hom
  invFun g := Mod.Hom.mk' (g ▷ B ≫ (γ[mop B, N.X] : N.X ⊗ B ⟶ N.X)) (by
    have key (a : N.X ⊗ B ⟶ N.X) (h : N.X ◁ μ[B] ≫ a = (α_ N.X B B).inv ≫ a ▷ B ≫ a) :
        ((α_ c B B).hom ≫ c ◁ μ[B]) ≫ g ▷ B ≫ a = (g ▷ B ≫ a) ▷ B ≫ a := by
      rw [Category.assoc, whisker_exchange_assoc, h]
      monoidal
    exact key γ[mop B, N.X] (ModObj.mul_smul (M := mop B) N.X))
  left_inv f := Mod.hom_ext _ _ (by
    have key (φ : c ⊗ B ⟶ N.X) (a : N.X ⊗ B ⟶ N.X)
        (h : ((α_ c B B).hom ≫ c ◁ μ[B]) ≫ φ = φ ▷ B ≫ a) :
        ((ρ_ c).inv ≫ c ◁ η[B] ≫ φ) ▷ B ≫ a = φ := by
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, ← h]
      calc _ = c ◁ ((λ_ B).inv ≫ η[B] ▷ B ≫ μ[B]) ≫ φ := by monoidal
        _ = _ := by simp
    exact key f.hom γ[mop B, N.X] (IsModHom.smul_hom (A := mop B) (f := f.hom)))
  right_inv g := by
    have key (a : N.X ⊗ B ⟶ N.X) (h : N.X ◁ η[B] ≫ a = (ρ_ N.X).hom) :
        (ρ_ c).inv ≫ c ◁ η[B] ≫ g ▷ B ≫ a = g := by
      rw [whisker_exchange_assoc, h]
      simp
    exact key γ[mop B, N.X] (ModObj.one_smul (M := mop B) N.X)

/-- Module maps out of the free module `c ⊙ₗ B` correspond to maps out of `c`. -/
theorem RightMod.nonempty_leftAction_regular_hom_equiv (c : C) (N : RightMod C B) :
    Nonempty (((c ⊙ₗ RightMod.regular B) ⟶ N) ≃ (c ⟶ N.X)) :=
  ⟨RightMod.leftActionRegularHomEquiv c N⟩

/-- Modules over the unit monoid are objects, so the action becomes the tensor product: a set of
two elements times a point has four maps to a two-element set, the point itself only two. -/
theorem RightMod.nonempty_leftAction_unit_hom_equiv {C : Type 1} [Category.{0} C]
    [MonoidalCategory C] (c : C) (M N : RightMod C (𝟙_ C)) :
    Nonempty ((c ⊙ₗ M ⟶ N) ≃ (c ⊗ M.X ⟶ N.X)) := by
  have h (P : RightMod C (𝟙_ C)) :
      (γ[mop (𝟙_ C), P.X] : P.X ⊗ 𝟙_ C ⟶ P.X) = (ρ_ P.X).hom := by
    have key (a : P.X ⊗ 𝟙_ C ⟶ P.X) (h : P.X ◁ 𝟙 (𝟙_ C) ≫ a = (ρ_ P.X).hom) :
        a = (ρ_ P.X).hom := by
      rwa [whiskerLeft_id, Category.id_comp] at h
    exact key _ (ModObj.one_smul (M := mop (𝟙_ C)) P.X)
  refine ⟨⟨fun f => f.hom, fun g => Mod.Hom.mk' g ?_, fun f => Mod.hom_ext _ _ rfl, fun g => rfl⟩⟩
  have key (a : (c ⊗ M.X) ⊗ 𝟙_ C ⟶ c ⊗ M.X) (b : N.X ⊗ 𝟙_ C ⟶ N.X)
      (ha : a = (ρ_ (c ⊗ M.X)).hom) (hb : b = (ρ_ N.X).hom) : a ≫ g = g ▷ 𝟙_ C ≫ b := by
    rw [ha, hb, rightUnitor_naturality]
  exact key _ _ (h (c ⊙ₗ M)) (h N)

end RightModAction

section RightModEndofunctor

open scoped RightMod

attribute [local instance] endofunctorMonoidalCategory

/-- The endofunctors of sets have no braiding: the two composites of two constant functors are
constant at different sets. -/
theorem isEmpty_braidedCategory_endofunctor : IsEmpty (BraidedCategory (Type ⥤ Type)) :=
  ⟨fun _ => (((β_ ((Functor.const Type).obj PUnit) ((Functor.const Type).obj PEmpty)).inv.app
    PUnit : PUnit → PEmpty) PUnit.unit).elim⟩

variable {D : Type u} [Category.{v} D] (T : Monad D)

/-- A functor `F` from `D` to the algebras of a monad `T` on `D`, as a right module over `T` in the
category of endofunctors of `D`: `T` acts on each value of `F`. -/
def RightMod.ofAlgebras (F : D ⥤ T.Algebra) : RightMod (D ⥤ D) (T : D ⥤ D) :=
  letI : ModObj (mop (T : D ⥤ D)) (F ⋙ T.forget) :=
    { smul := ({ app := fun X => (F.obj X).a, naturality := fun _ _ f => (F.map f).h } :
        (F ⋙ T.forget) ⋙ (T : D ⥤ D) ⟶ F ⋙ T.forget)
      one_smul := NatTrans.ext (funext fun X => (F.obj X).unit)
      mul_smul := NatTrans.ext (funext fun X =>
        (F.obj X).assoc.trans (Category.id_comp (T.map (F.obj X).a ≫ (F.obj X).a)).symm) }
  ⟨F ⋙ T.forget⟩

/-- No braiding is needed: in the category of endofunctors of `D`, an endofunctor `G` acts on the
functors to the algebras of a monad by composition.  The algebra of `G ⊙ₗ F` at `X` is `F (G X)`. -/
theorem RightMod.leftAction_ofAlgebras (G : D ⥤ D) (F : D ⥤ T.Algebra) :
    Nonempty (G ⊙ₗ RightMod.ofAlgebras T F ≅ RightMod.ofAlgebras T (G ⋙ F)) := by
  refine ⟨⟨Mod.Hom.mk' (𝟙 (G ⋙ F ⋙ T.forget)) (NatTrans.ext (funext fun X => ?_)),
    Mod.Hom.mk' (𝟙 (G ⋙ F ⋙ T.forget)) (NatTrans.ext (funext fun X => ?_)),
    Mod.hom_ext _ _ (Category.id_comp _), Mod.hom_ext _ _ (Category.id_comp _)⟩⟩
  · change (𝟙 _ ≫ (F.obj (G.obj X)).a) ≫ 𝟙 _ = T.map (𝟙 _) ≫ (F.obj (G.obj X)).a
    simp
  · change (F.obj (G.obj X)).a ≫ 𝟙 _ = T.map (𝟙 _) ≫ 𝟙 _ ≫ (F.obj (G.obj X)).a
    simp

end RightModEndofunctor

end CategoryTheory

namespace CategoryTheory

section BimoduleCompactPairs

open OppositeVectPrep

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `ℚ^(ℕ) ⊗ ℚ ≅ ℚ^(ℕ)` is not a compact object of `Vect_ℚ`. -/
theorem not_isFinitelyPresentable_finsupp_tensor_unit :
    ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℚ (ℕ →₀ ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) := fun h =>
  ModuleCat.not_isFinitelyPresentable_finsupp_nat ℚ
    (@isCardinalPresentable_of_iso _ _ _ _ (ρ_ (ModuleCat.of ℚ (ℕ →₀ ℚ))) Cardinal.aleph0 _ h)

/-- The left compactness clause of a bimodule category in `Pr^c` concerns pairs of compact
objects only. In the regular bimodule `Vect_ℚ` over `(Vect_ℚ, Vect_ℚ)` the line `ℚ` is compact,
while neither `ℚ ⊙ₗ ℚ^(ℕ)` nor `ℚ^(ℕ) ⊙ₗ ℚ` is: so asking `X ⊙ₗ m` to be compact as soon as one
of `X`, `m` is compact would exclude the regular bimodule.

Catalogue: qt-def-bimodule-category. -/
theorem LFPCat.BimoduleCategory.exists_not_isFinitelyPresentable_leftAction :
    ∃ (A B M : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsTensorCategory A)
      (_ : MonoidalCategory B) (_ : LFPCat.IsTensorCategory B) (_ : MonoidalLeftAction A M)
      (_ : MonoidalRightAction B M) (_ : LFPCat.BimoduleCategory A B M),
      (∃ (X : A) (m : M), IsFinitelyPresentable.{0} X ∧ ¬ IsFinitelyPresentable.{0} (X ⊙ₗ m)) ∧
        ∃ (X : A) (m : M), IsFinitelyPresentable.{0} m ∧ ¬ IsFinitelyPresentable.{0} (X ⊙ₗ m) :=
  ⟨vectLFP, vectLFP, vectLFP, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, vectBimod_prepWitness,
    ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ), isFinitelyPresentable_self,
      not_isFinitelyPresentable_unit_tensor_finsupp⟩,
    ⟨ModuleCat.of ℚ (ℕ →₀ ℚ), ModuleCat.of ℚ ℚ, isFinitelyPresentable_self,
      not_isFinitelyPresentable_finsupp_tensor_unit⟩⟩

/-- The right compactness clause of a bimodule category in `Pr^c` concerns pairs of compact
objects only. In the regular bimodule `Vect_ℚ` over `(Vect_ℚ, Vect_ℚ)` the line `ℚ` is compact,
while neither `ℚ ⊙ᵣ ℚ^(ℕ)` nor `ℚ^(ℕ) ⊙ᵣ ℚ` is: so asking `m ⊙ᵣ Y` to be compact as soon as one
of `m`, `Y` is compact would exclude the regular bimodule.

Catalogue: qt-def-bimodule-category. -/
theorem LFPCat.BimoduleCategory.exists_not_isFinitelyPresentable_rightAction :
    ∃ (A B M : LFPCat.{0, 0, 1} ℚ) (_ : MonoidalCategory A) (_ : LFPCat.IsTensorCategory A)
      (_ : MonoidalCategory B) (_ : LFPCat.IsTensorCategory B) (_ : MonoidalLeftAction A M)
      (_ : MonoidalRightAction B M) (_ : LFPCat.BimoduleCategory A B M),
      (∃ (m : M) (Y : B), IsFinitelyPresentable.{0} m ∧ ¬ IsFinitelyPresentable.{0} (m ⊙ᵣ Y)) ∧
        ∃ (m : M) (Y : B), IsFinitelyPresentable.{0} Y ∧ ¬ IsFinitelyPresentable.{0} (m ⊙ᵣ Y) :=
  ⟨vectLFP, vectLFP, vectLFP, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, vectBimod_prepWitness,
    ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (ℕ →₀ ℚ), isFinitelyPresentable_self,
      not_isFinitelyPresentable_unit_tensor_finsupp⟩,
    ⟨ModuleCat.of ℚ (ℕ →₀ ℚ), ModuleCat.of ℚ ℚ, isFinitelyPresentable_self,
      not_isFinitelyPresentable_finsupp_tensor_unit⟩⟩

end BimoduleCompactPairs

end CategoryTheory

namespace CategoryTheory

section CompactObjects

variable {k : Type w} [CommRing k] (A : LFPCat.{w, v, u} k) [MonoidalCategory A]
  [LFPCat.IsTensorCategory A]

/-- The monoidal category `A^c` of compact objects of a tensor category `A` in `Pr^c`:
the full subcategory of compact objects, with the unit and the tensor product of `A`. -/
@[instance_reducible]
noncomputable def LFPCat.IsTensorCategory.compactMonoidal :
    MonoidalCategory (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).FullSubcategory :=
  haveI : (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).IsMonoidal :=
    { prop_unit := LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit
      prop_tensor := fun _ _ hX hY =>
        LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hX hY }
  ObjectProperty.fullMonoidalSubcategory _

attribute [local instance] LFPCat.IsTensorCategory.compactMonoidal

/-- The compact objects of a tensor category in `Pr^c` form a monoidal category `A^c`, and its unit
is the unit of `A` (there is no such monoidal category if the unit `Vect ⟶ A` need not be
compact). -/
theorem LFPCat.IsTensorCategory.compactMonoidal_tensorUnit_obj :
    (𝟙_ (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).FullSubcategory).obj = 𝟙_ A :=
  rfl

/-- The tensor product of the monoidal category `A^c` of compact objects is that of `A` (there is
no such monoidal category if `⊗` need not send compact objects to compact objects). -/
theorem LFPCat.IsTensorCategory.compactMonoidal_tensorObj_obj
    (X Y : (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).FullSubcategory) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- The inclusion `A^c ⥤ A` of the compact objects of a tensor category in `Pr^c` is a monoidal
functor. -/
theorem LFPCat.IsTensorCategory.nonempty_monoidal_ι_compact :
    Nonempty (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).ι.Monoidal :=
  haveI : (ObjectProperty.isFinitelyPresentable.{v} (A : Type u)).IsMonoidal :=
    { prop_unit := LFPCat.IsTensorCategory.isFinitelyPresentable_tensorUnit
      prop_tensor := fun _ _ hX hY =>
        LFPCat.IsTensorCategory.isFinitelyPresentable_tensorObj hX hY }
  ⟨ObjectProperty.monoidalι _⟩

end CompactObjects

section CompactAction

variable {k : Type w} [CommRing k] (A B M : LFPCat.{w, v, u} k) [MonoidalCategory A]
  [LFPCat.IsTensorCategory A] [MonoidalCategory B] [LFPCat.IsTensorCategory B]

/-- In a left module category `M` in `Pr^c`, acting by a compact object `X` of `A` is a
1-morphism `M ⟶ M` of `Pr^c`, `m ↦ X ⊙ₗ m`. -/
noncomputable def LFPCat.IsLeftModuleCategory.actionLeftHom [MonoidalLeftAction A M]
    [LFPCat.IsLeftModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) : M ⟶ M :=
  have h := (Pr.IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := A.toPr)
    (M := M.toPr)).1 X
  { functor := (MonoidalLeftAction.curriedAction A M).obj X
    additive := h.choose
    linear := h.choose_spec.1
    preservesColimits := h.choose_spec.2
    isCompact := fun _ hm => LFPCat.IsLeftModuleCategory.isFinitelyPresentable_actionObj hX hm }

/-- In a left module category in `Pr^c`, acting by a compact object `X` is a 1-morphism of `Pr^c`
with object map `m ↦ X ⊙ₗ m` (there is no such 1-morphism for a module category in `Pr` whose
action does not preserve compact objects). -/
theorem LFPCat.IsLeftModuleCategory.actionLeftHom_functor_obj [MonoidalLeftAction A M]
    [LFPCat.IsLeftModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) (m : M) :
    (LFPCat.IsLeftModuleCategory.actionLeftHom A M hX).functor.obj m = X ⊙ₗ m :=
  rfl

/-- In a left module category in `Pr^c`, for compact `X` there is a 1-morphism `M ⟶ M` of `Pr^c`
with object map `m ↦ X ⊙ₗ m`. -/
theorem LFPCat.IsLeftModuleCategory.exists_hom_actionLeft [MonoidalLeftAction A M]
    [LFPCat.IsLeftModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) :
    ∃ F : M ⟶ M, ∀ m, F.functor.obj m = X ⊙ₗ m :=
  ⟨LFPCat.IsLeftModuleCategory.actionLeftHom A M hX, fun _ => rfl⟩

/-- In a right module category `M` in `Pr^c`, acting by a compact object `X` of `A` is a
1-morphism `M ⟶ M` of `Pr^c`, `m ↦ m ⊙ᵣ X`. -/
noncomputable def LFPCat.IsRightModuleCategory.actionRightHom [MonoidalRightAction A M]
    [LFPCat.IsRightModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) : M ⟶ M :=
  have h := (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A.toPr)
    (M := M.toPr)).2 X
  { functor := (MonoidalRightAction.curriedAction A M).obj X
    additive := h.choose
    linear := h.choose_spec.1
    preservesColimits := h.choose_spec.2
    isCompact := fun _ hm => LFPCat.IsRightModuleCategory.isFinitelyPresentable_actionObj hm hX }

/-- In a right module category in `Pr^c`, acting by a compact object `X` is a 1-morphism of `Pr^c`
with object map `m ↦ m ⊙ᵣ X` (there is no such 1-morphism for a module category in `Pr` whose
action does not preserve compact objects). -/
theorem LFPCat.IsRightModuleCategory.actionRightHom_functor_obj [MonoidalRightAction A M]
    [LFPCat.IsRightModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) (m : M) :
    (LFPCat.IsRightModuleCategory.actionRightHom A M hX).functor.obj m = m ⊙ᵣ X :=
  rfl

/-- In a right module category in `Pr^c`, for compact `X` there is a 1-morphism `M ⟶ M` of `Pr^c`
with object map `m ↦ m ⊙ᵣ X`. -/
theorem LFPCat.IsRightModuleCategory.exists_hom_actionRight [MonoidalRightAction A M]
    [LFPCat.IsRightModuleCategory A M] {X : A} (hX : IsFinitelyPresentable.{v} X) :
    ∃ F : M ⟶ M, ∀ m, F.functor.obj m = m ⊙ᵣ X :=
  ⟨LFPCat.IsRightModuleCategory.actionRightHom A M hX, fun _ => rfl⟩

end CompactAction

section CompactBimoduleAction

variable {k : Type w} [CommRing k] (A B M : LFPCat.{w, v, u} k) [MonoidalCategory A]
  [LFPCat.IsTensorCategory A] [MonoidalCategory B] [LFPCat.IsTensorCategory B]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [LFPCat.BimoduleCategory A B M]

/-- In an `(A, B)`-bimodule category `M` in `Pr^c`, acting on the left by a compact object
`X` of `A` is a 1-morphism `M ⟶ M` of `Pr^c`, `m ↦ X ⊙ₗ m`. -/
noncomputable def LFPCat.BimoduleCategory.actionLeftHom {X : A}
    (hX : IsFinitelyPresentable.{v} X) : M ⟶ M :=
  have h := (Pr.IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := A.toPr)
    (M := M.toPr)).1 X
  { functor := (MonoidalLeftAction.curriedAction A M).obj X
    additive := h.choose
    linear := h.choose_spec.1
    preservesColimits := h.choose_spec.2
    isCompact := fun _ hm =>
      LFPCat.BimoduleCategory.isFinitelyPresentable_leftAction (B := B) hX hm }

/-- In an `(A, B)`-bimodule category `M` in `Pr^c`, acting on the right by a compact
object `Y` of `B` is a 1-morphism `M ⟶ M` of `Pr^c`, `m ↦ m ⊙ᵣ Y`. -/
noncomputable def LFPCat.BimoduleCategory.actionRightHom {Y : B}
    (hY : IsFinitelyPresentable.{v} Y) : M ⟶ M :=
  have h := (Pr.IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := B.toPr)
    (M := M.toPr)).2 Y
  { functor := (MonoidalRightAction.curriedAction B M).obj Y
    additive := h.choose
    linear := h.choose_spec.1
    preservesColimits := h.choose_spec.2
    isCompact := fun _ hm =>
      LFPCat.BimoduleCategory.isFinitelyPresentable_rightAction (A := A) hm hY }

/-- In an `(A, B)`-bimodule category in `Pr^c`, acting on the left by a compact object `X` of `A`
is a 1-morphism of `Pr^c` with object map `m ↦ X ⊙ₗ m` (there is no such 1-morphism if the left
action need not preserve compact objects). -/
theorem LFPCat.BimoduleCategory.actionLeftHom_functor_obj {X : A}
    (hX : IsFinitelyPresentable.{v} X) (m : M) :
    (LFPCat.BimoduleCategory.actionLeftHom A B M hX).functor.obj m = X ⊙ₗ m :=
  rfl

/-- In an `(A, B)`-bimodule category in `Pr^c`, acting on the right by a compact object `Y` of `B`
is a 1-morphism of `Pr^c` with object map `m ↦ m ⊙ᵣ Y` (there is no such 1-morphism if the right
action need not preserve compact objects). -/
theorem LFPCat.BimoduleCategory.actionRightHom_functor_obj {Y : B}
    (hY : IsFinitelyPresentable.{v} Y) (m : M) :
    (LFPCat.BimoduleCategory.actionRightHom A B M hY).functor.obj m = m ⊙ᵣ Y :=
  rfl

/-- In an `(A, B)`-bimodule category in `Pr^c`, the left action by a compact `X` and the right
action by a compact `Y` are 1-morphisms of `Pr^c` that commute up to the middle associativity:
`(X ⊙ₗ m) ⊙ᵣ Y ≅ X ⊙ₗ (m ⊙ᵣ Y)`. -/
theorem LFPCat.BimoduleCategory.nonempty_iso_actionLeftHom_comp_actionRightHom {X : A} {Y : B}
    (hX : IsFinitelyPresentable.{v} X) (hY : IsFinitelyPresentable.{v} Y) (m : M) :
    Nonempty ((LFPCat.BimoduleCategory.actionLeftHom A B M hX ≫
        LFPCat.BimoduleCategory.actionRightHom A B M hY).functor.obj m ≅
      (LFPCat.BimoduleCategory.actionRightHom A B M hY ≫
        LFPCat.BimoduleCategory.actionLeftHom A B M hX).functor.obj m) :=
  ⟨MonoidalCategory.BimoduleAction.middleAssoc
    (self := (inferInstance : LFPCat.BimoduleCategory A B M).toBimoduleCategory.toBimoduleAction)
    X m Y⟩

end CompactBimoduleAction

end CategoryTheory

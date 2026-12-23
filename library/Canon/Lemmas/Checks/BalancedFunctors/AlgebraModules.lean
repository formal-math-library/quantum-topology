/-
Bimodules over two algebras as a relative Deligne tensor product of categories of modules.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.CategoryTheory.Monoidal.OppositeLinear
import Canon.Lemmas.TensorCat.Dual.CompositeUniversal
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.RightModule.Abelian
import Canon.Lemmas.TensorCat.RightModule.Separable
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon

/-!
# Relative Deligne tensor products with categories of modules

Let `A` and `B` be algebras in a rigid linear abelian monoidal category `C`. The relative Deligne
tensor product over `C` of the left `A`-modules and the right `B`-modules is the category of
bimodules over `A` and `B`: part (2) of Theorem 2.2.17 of Douglas, Schommer-Pries and Snyder,
*Dualizable tensor categories*. More generally, the product of a right module category `M` and the
right `B`-modules in `C` is the category of right `B`-modules in `M`.

## Main statements

* `Checks.AlgebraModules.isRelativeDeligneProduct_of_presentation`: a criterion.
* `Checks.AlgebraModules.isColimit_presentation`: the bar construction of a right module.
* `Checks.AlgebraModules.exists_isRelativeDeligneProduct`: the product with a module category `M`.
* `Checks.AlgebraModules.exists_isRelativeDeligneProduct_bimod`: bimodules.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite TensorCat Ostrik CompositeModel
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace Checks.AlgebraModules

section Criterion

variable {k : Type w} [Field k]
  {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {q : N} (ih : ∀ n : N, InternalHom B q n)
  {L : Type (max u v)} [Category.{v} L] [Abelian L] [Linear k L]

attribute [local instance] CompositeModel.monObj MonadAlgebra.linear

/-- A balanced functor is right exact in the second variable, so it carries a presentation of `n`
by objects `b ⊙ₗ q` to one of `F (m, n)`; the balancings identify that with the value of the
extension of `F` at `m ⊙ᵣ Hom(q, n)`. -/
theorem exists_extensionIso (F : BalancedFunctor k B M N L) (m : M) (n : N)
    (hn : Nonempty (IsColimit (CokernelCofork.ofπ (ih n).ev (presentationMap_ev ih n)))) :
    ∃ ξ : (extension ih F).obj (((functor ih).obj m).obj n) ≅ (F.functor.obj m).obj n,
      extensionProj ih F m n ≫ ξ.hom = quotientMap ih F m n := by
  obtain ⟨w, ⟨hc⟩⟩ := isColimit_extensionProj ih F m n
  obtain ⟨hn⟩ := hn
  have := (F.isRightExactBilinear.1 m).1
  have := (F.isRightExactBilinear.1 m).2.2
  let eX := (F.functor.mapIso (αᵣ m (ih n).obj (ih q).obj).symm).app q ≪≫
    F.balancing m ((ih n).obj ⊗ (ih q).obj) q
  have hc' : IsColimit (CokernelCofork.ofπ (quotientMap ih F m n)
      (diffMap_quotientMap ih F m n)) :=
    IsCokernel.ofIso _ (isColimitCoforkMapOfIsColimit' (F.functor.obj m)
      (presentationMap_ev ih n) hn) _ eX.symm (F.balancing m (ih n).obj q).symm (Iso.refl _)
      ((Iso.inv_comp_eq eX).2 (((Iso.eq_comp_inv _).2 (diffMap_balancing ih F m n)).trans
        (Category.assoc _ _ _)))
      ((Iso.inv_hom_id_assoc _ _).trans (Category.comp_id _).symm)
  exact ⟨hc.coconePointUniqueUpToIso hc',
    hc.comp_coconePointUniqueUpToIso_hom hc' WalkingParallelPair.one⟩

variable [RigidCategory B] [Preadditive B] [Linear k B] [Functor.Additive (monad M ih : M ⥤ M)]
  [Functor.Linear k (monad M ih : M ⥤ M)] [PreservesFiniteColimits (monad M ih : M ⥤ M)]

/-- Let `q` be an object of `N` with internal Homs such that `Hom(q, -)` is right exact linear and
every `n` has its canonical presentation by objects `b ⊙ₗ q`. Then the modules in `M` over the
algebra `Hom(q, q)` are the relative Deligne tensor product of `M` and `N`, by
`(m, n) ↦ m ⊙ᵣ Hom(q, n)`. -/
theorem isRelativeDeligneProduct_of_presentation
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hΨ : IsRightExactLinear k (ihom ih))
    (hN : ∀ n, Nonempty (IsColimit (CokernelCofork.ofπ (ih n).ev (presentationMap_ev ih n))))
    (hab : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›) :
    IsRelativeDeligneProduct k (balancedFunctor ih hM hΨ) := by
  obtain ⟨a, rfl⟩ := hab
  refine ⟨⟨_, MonadAlgebra.abelian_toPreadditive (monad M ih)⟩, fun L _ _ _ => ?_⟩
  exact
    { faithful := ⟨fun {G G'} θ θ' h => by
        have := G.property.2.2
        exact ObjectProperty.hom_ext _ (natTrans_ext ih fun m n =>
          congr((($h).natTrans.app m).app n))⟩
      full := ⟨fun {G G'} Θ => by
        have := G.property.2.2
        obtain ⟨θ, hθ⟩ := exists_natTrans ih G.obj G'.obj (fun m n => (Θ.natTrans.app m).app n)
          (fun f n => congr(($(Θ.natTrans.naturality f)).app n))
          (fun m _ _ g => (Θ.natTrans.app m).naturality g) Θ.comm
        exact ⟨ObjectProperty.homMk θ, BalancedFunctor.Hom.ext (by ext m n; exact hθ m n)⟩⟩
      essSurj := ⟨fun F => by
        choose ξ hξ using fun m n => exists_extensionIso ih F m n (hN n)
        have he := epi_extensionProj ih F
        let e : functor ih ⋙ (Functor.whiskeringRight N _ L).obj (extension ih F) ≅ F.functor :=
          NatIso.ofComponents (fun m => NatIso.ofComponents (ξ m) fun {n n'} g => by
            refine (cancel_epi (extensionProj ih F m n)).1 ?_
            dsimp
            rw [extensionProj_naturality_right_assoc, hξ, quotientMap_naturality_right,
              reassoc_of% (hξ m n)]) fun {m m'} f => by
            ext n
            refine (cancel_epi (extensionProj ih F m n)).1 ?_
            dsimp
            rw [extensionProj_naturality_left_assoc, hξ, quotientMap_naturality_left,
              reassoc_of% (hξ m n)]
        exact ⟨⟨extension ih F, isRightExactLinear_extension ih F⟩,
          ⟨BalancedFunctor.isoMk e fun m b n => by
            refine (cancel_epi (extensionProj ih F (m ⊙ᵣ b) n)).1 ?_
            change _ ≫ (extension ih F).map (balancingIso ih m b n).hom ≫ (ξ m (b ⊙ₗ n)).hom =
              _ ≫ (ξ (m ⊙ᵣ b) n).hom ≫ _
            rw [extensionProj_balancing_assoc, hξ, quotientMap_balancing,
              reassoc_of% (hξ (m ⊙ᵣ b) n)]⟩⟩⟩ }

end Criterion

section RightModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

open MonObj RightMod

/-- The unit of the algebra acts on a right module as the identity. -/
theorem unit_act (n : RightMod A) : FreeMod.unit A n.X ≫ n.act = 𝟙 n.X := by
  simpa using unit_whiskerRight_act n (𝟙 n.X)

/-- The internal Hom functor out of the regular module forgets the action. -/
theorem ihomMap_internalHom {n n' : RightMod A} (f : n ⟶ n') : ihomMap internalHom f = f.1 := by
  change FreeMod.unit A n.X ≫ (internalHom n).ev.1 ≫ f.1 = f.1
  rw [internalHom_ev, ← Category.assoc, unit_act, Category.id_comp]

/-- The action of the internal endomorphisms of the regular module is that of the algebra. -/
theorem ract_internalHom (n : RightMod A) : ract internalHom n = n.act := by
  change FreeMod.unit A (n.X ⊗ A) ≫ (α_ n.X A A).hom ≫ n.X ◁ (internalHom (regular A)).ev.1 ≫
    (internalHom n).ev.1 = n.act
  rw [internalHom_ev, internalHom_ev]
  have := FreeMod.unit_act (A := A) n.X
  simp only [FreeMod.act] at this
  rw [reassoc_of% this]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The first map of the canonical presentation of a right module is the bar differential. -/
theorem presentationMap_internalHom (n : RightMod A) :
    (presentationMap internalHom n).1 = n.act ▷ A - FreeMod.act A n.X :=
  congrArg₂ (fun s t : (n.X ⊗ A) ⊗ A ⟶ n.X ⊗ A => s - t)
    (congrArg (· ▷ A) (ract_internalHom n))
    (congrArg ((α_ n.X A A).hom ≫ n.X ◁ ·) (internalHom_ev (regular A)))

/-- A right module is presented by the free modules on its underlying object and on the product
of that with the algebra: its bar construction. -/
theorem isColimit_presentation (n : RightMod A) :
    Nonempty (IsColimit (CokernelCofork.ofπ (internalHom n).ev
      (presentationMap_ev internalHom n))) := by
  have key {K : RightMod A} (g : n.X ⊙ₗ regular A ⟶ K)
      (hg : presentationMap internalHom n ≫ g = 0) : n.act ≫ FreeMod.unit A n.X ≫ g.1 = g.1 := by
    have : (n.act ▷ A - FreeMod.act A n.X) ≫ g.1 = 0 :=
      (congrArg (· ≫ g.1) (presentationMap_internalHom n).symm).trans (congrArg Subtype.val hg)
    rw [Preadditive.sub_comp, sub_eq_zero] at this
    rw [FreeMod.unit_naturality_assoc, this]
    exact FreeMod.unit_act_assoc n.X g.1
  refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun {K} g hg => ⟨FreeMod.unit A n.X ≫ g.1,
      (key g hg).trans (eq_unit_comp_act g.1 g.2)⟩)
    (fun g hg => hom_ext ?_) fun g hg m hm => hom_ext ?_⟩
  · exact (congrArg (· ≫ _) (internalHom_ev n)).trans (key g hg)
  · have h : n.act ≫ m.1 = g.1 :=
      (congrArg (· ≫ m.1) (internalHom_ev n).symm).trans (congrArg Subtype.val hm)
    change m.1 = FreeMod.unit A n.X ≫ g.1
    rw [← h, ← Category.assoc, unit_act, Category.id_comp]

end RightModules

section Exact

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [Abelian C] [MonoidalPreadditive C] {A : C} [MonObj A]
  [∀ (X Y : C) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (tensorRight A)]

/-- The right modules form an abelian category, with the additive structure of the underlying
maps. -/
theorem exists_abelian : ∃ a : Abelian (RightMod A), a.toPreadditive = RightMod.preadditive := by
  obtain ⟨a⟩ := RightMod.nonempty_abelian (A := A)
  have : HasBinaryBiproducts (RightMod A) := .of_hasBinaryProducts
  exact ⟨a, Subsingleton.elim _ _⟩

variable [Linear k C] [MonoidalLinear k C]

/-- Forgetting the action of the algebra is right exact and linear. -/
theorem isRightExactLinear_forget : IsRightExactLinear k (RightMod.forget A) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have (M N : RightMod A) (f : M ⟶ N) :
      PreservesColimit (parallelPair f 0) (RightMod.forget A) := by
    refine preservesColimit_of_preserves_colimit_cocone (RightMod.cokernelModIsColimit f) ?_
    refine (isColimitMapCoconeCoforkEquiv' _ (RightMod.comp_ontoCokernel f)).symm ?_
    exact cokernelIsCokernel f.1
  obtain ⟨a, ha⟩ := exists_abelian (A := A)
  have : HasBinaryBiproducts (RightMod A) := .of_hasBinaryProducts
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The internal Hom functor out of the regular module is right exact and linear. -/
theorem isRightExactLinear_ihom : IsRightExactLinear k (ihom (RightMod.internalHom (A := A))) :=
  .of_iso (NatIso.ofComponents (fun n => Iso.refl n.X) fun f =>
    ((Category.comp_id _).trans (ihomMap_internalHom f).symm).trans (Category.id_comp _).symm)
    isRightExactLinear_forget

/-- A functor to right modules is right exact and linear when its underlying functor is. -/
theorem isRightExactLinear_of_comp_forget {J : Type (max u v)} [Category.{v} J] [Preadditive J]
    [Linear k J] {F : J ⥤ RightMod A} (h : IsRightExactLinear k (F ⋙ RightMod.forget A)) :
    IsRightExactLinear k F := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨a, ha⟩ := exists_abelian (A := A)
  have := (isRightExactLinear_forget (k := k) (A := A)).2.2
  have balanced {D : Type (max u v)} [Category.{v} D] (_ : Abelian D) : Balanced D := inferInstance
  have := balanced a
  refine ⟨⟨fun {_ _ f g} => RightMod.hom_ext h₁.map_add⟩,
    ⟨fun f r => RightMod.hom_ext (h₂.map_smul f r)⟩, ⟨fun J _ _ => ?_⟩⟩
  have : ReflectsColimitsOfShape J (RightMod.forget A) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves F (RightMod.forget A)

end Exact

section Product

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  {A : C} [MonObj A]

/-- The internal endomorphisms of the regular module are the algebra. -/
theorem monObj_internalHom :
    CompositeModel.monObj (RightMod.internalHom (A := A)) = ‹MonObj A› :=
  MonObj.ext _ _ RightMod.endMon_mul

variable [RigidCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Functor.Additive (rightActionMonad M A : M ⥤ M)]
  [Functor.Linear k (rightActionMonad M A : M ⥤ M)]
  [PreservesFiniteColimits (rightActionMonad M A : M ⥤ M)]

attribute [local instance] MonadAlgebra.linear

/-- The relative Deligne tensor product of a right module category `M` and the category of right
modules over an algebra `A` is the category of right `A`-modules in `M`, with `(m, n)` sent to
`m ⊙ᵣ n`. -/
theorem exists_isRelativeDeligneProduct (hab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    ∃ T : BalancedFunctor k C M (RightMod A) (rightActionMonad M A).Algebra,
      IsRelativeDeligneProduct k T ∧ ∀ m n, ((T.functor.obj m).obj n).A = m ⊙ᵣ n.X := by
  obtain ⟨a, rfl⟩ := hab
  have : (tensorRight A).IsLeftAdjoint := (tensorRightAdjunction A Aᘁ).isLeftAdjoint
  have key (S : Monad M) (hS : monad M (RightMod.internalHom (A := A)) = S)
      (_ : Functor.Additive (S : M ⥤ M)) (_ : Functor.Linear k (S : M ⥤ M))
      (_ : PreservesFiniteColimits (S : M ⥤ M)) :
      ∃ T : BalancedFunctor k C M (RightMod A) S.Algebra,
        IsRelativeDeligneProduct k T ∧ ∀ m n, ((T.functor.obj m).obj n).A = m ⊙ᵣ n.X := by
    subst hS
    exact ⟨_, isRelativeDeligneProduct_of_presentation RightMod.internalHom hM
      isRightExactLinear_ihom isColimit_presentation exists_abelian, fun m n => rfl⟩
  exact key _ (congrArg (@rightActionMonad C _ _ M _ _ A) monObj_internalHom) inferInstance
    inferInstance inferInstance

end Product

section Bimodules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C)

attribute [local instance] MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction

/-- Left modules over an algebra are right modules in the monoidal opposite. -/
abbrev LeftMod := RightMod (mop A.X)

/-- A right module over `B` in the category of left modules over `A` is a bimodule. -/
def toBimod : (rightActionMonad (LeftMod A) B.X).Algebra ⥤ Bimod A B where
  obj y :=
    { X := unmop y.A.X
      actLeft := y.A.act.unmop
      one_actLeft := congrArg Quiver.Hom.unmop y.A.act_one
      left_assoc := congrArg Quiver.Hom.unmop y.A.act_mul
      actRight := y.a.1.unmop
      actRight_one := ((Iso.inv_comp_eq (ρ_ _)).1 ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t : y.A ⟶ y.A => t.1.unmop) y.unit))).trans (Category.comp_id _)
      right_assoc := (Iso.eq_inv_comp (α_ _ _ _)).2 ((Category.assoc _ _ _).symm.trans
        (congrArg (fun t : _ ⟶ y.A => t.1.unmop) y.assoc))
      middle_assoc := (Iso.inv_comp_eq (α_ _ _ _)).1 ((Category.assoc _ _ _).symm.trans
        (congrArg Quiver.Hom.unmop y.a.2)) }
  map {y y'} f :=
    { hom := f.f.1.unmop
      left_act_hom := congrArg Quiver.Hom.unmop f.f.2
      right_act_hom := congrArg (fun t : _ ⟶ y'.A => t.1.unmop) f.h.symm }

instance : (toBimod A B).IsEquivalence where
  faithful := ⟨fun h => Monad.Algebra.Hom.ext (RightMod.hom_ext
    (Quiver.Hom.unmop_inj (congrArg Bimod.Hom.hom h)))⟩
  full := ⟨fun g => ⟨⟨⟨g.hom.mop, congrArg Quiver.Hom.mop g.left_act_hom⟩,
    RightMod.hom_ext (congrArg Quiver.Hom.mop g.right_act_hom.symm)⟩, rfl⟩⟩
  essSurj := ⟨fun P =>
    let m : LeftMod A :=
      { X := mop P.X
        act := P.actLeft.mop
        act_one := congrArg Quiver.Hom.mop P.one_actLeft
        act_mul := congrArg Quiver.Hom.mop P.left_assoc }
    let a : m ⊙ᵣ B.X ⟶ m := ⟨P.actRight.mop, congrArg Quiver.Hom.mop
      ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq (α_ _ _ _)).2 P.middle_assoc))⟩
    ⟨{ A := m
       a := a
       unit := RightMod.hom_ext (congrArg Quiver.Hom.mop ((Category.assoc _ _ _).trans
        ((Iso.inv_comp_eq (ρ_ _)).2 (P.actRight_one.trans (Category.comp_id _).symm))))
       assoc := RightMod.hom_ext (congrArg Quiver.Hom.mop ((Category.assoc _ _ _).trans
        ((Iso.eq_inv_comp (α_ _ _ _)).1 P.right_assoc))) }, ⟨Iso.refl P⟩⟩⟩

end Bimodules

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

section Opposite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]

/-- The passage to the monoidal opposite is right exact and linear. -/
theorem isRightExactLinear_mop [Preadditive C] [Linear k C] :
    IsRightExactLinear k (mopFunctor C) :=
  have : PreservesFiniteColimits (mopEquiv C).functor := ⟨fun _ _ _ => inferInstance⟩
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, this⟩

/-- The passage back from the monoidal opposite is right exact and linear. -/
theorem isRightExactLinear_unmop [Preadditive C] [Linear k C] :
    IsRightExactLinear k (unmopFunctor C) :=
  have : PreservesFiniteColimits (mopEquiv C).inverse := ⟨fun _ _ _ => inferInstance⟩
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, this⟩

/-- The monoidal opposite of an abelian category is abelian. -/
@[reducible]
noncomputable def mopAbelian [Abelian C] : Abelian Cᴹᵒᵖ :=
  have : HasFiniteProducts Cᴹᵒᵖ :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (mopEquiv C).inverse⟩
  abelianOfEquivalence (mopEquiv C).inverse

end Opposite

section Product

variable {k : Type w} [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [RigidCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A B : Mon C}

attribute [local instance] MonoidalPreadditive.monoidalOpposite MonoidalLinear.monoidalOpposite
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction mopAbelian MonadAlgebra.linear
  Bimod.bimodPreadditive Bimod.bimodLinear

/-- Tensoring with an object from the left is right exact and linear. -/
theorem isRightExactLinear_tensorLeft (X : C) : IsRightExactLinear k (tensorLeft X) :=
  have : (tensorLeft X).IsLeftAdjoint := (tensorLeftAdjunction (ᘁX) X).isLeftAdjoint
  ⟨inferInstance, inferInstance, ⟨fun _ _ _ => inferInstance⟩⟩

/-- Tensoring with an object from the right is right exact and linear in the opposite. -/
theorem isRightExactLinear_tensorRight_mop (X : C) : IsRightExactLinear k (tensorRight (mop X)) :=
  (isRightExactLinear_unmop k C).comp
    ((isRightExactLinear_tensorLeft X).comp (isRightExactLinear_mop k C))

/-- The action on the left modules is right exact and linear in both variables. -/
theorem isRightExactBilinear_leftMod :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction C (LeftMod A)) := by
  have := (isRightExactLinear_tensorRight_mop (k := k) A.X).2.2
  refine ⟨fun c => isRightExactLinear_of_comp_forget ?_, fun m =>
    isRightExactLinear_of_comp_forget
      ((isRightExactLinear_tensorLeft (unmop m.X)).comp (isRightExactLinear_mop k C))⟩
  have : (tensorRight c).IsLeftAdjoint := (tensorRightAdjunction c cᘁ).isLeftAdjoint
  have hc : IsRightExactLinear k (tensorRight c) :=
    ⟨inferInstance, inferInstance, ⟨fun _ _ _ => inferInstance⟩⟩
  exact isRightExactLinear_forget.comp
    ((isRightExactLinear_unmop k C).comp (hc.comp (isRightExactLinear_mop k C)))

/-- The relative Deligne tensor product of the categories of left modules over `A` and of right
modules over `B` is the category of bimodules over `A` and `B`, with `(m, n)` sent to `m ⊗ n`. -/
theorem exists_isRelativeDeligneProduct_bimod :
    ∃ T : BalancedFunctor k C (LeftMod A) (RightMod B.X) (Bimod A B),
      IsRelativeDeligneProduct k T ∧ ∀ m n, ((T.functor.obj m).obj n).X = unmop m.X ⊗ n.X := by
  have := (isRightExactLinear_tensorRight_mop (k := k) A.X).2.2
  have hM := isRightExactBilinear_leftMod (k := k) (A := A)
  obtain ⟨h₁, h₂, h₃⟩ := hM.1 B.X
  have : Functor.Additive (rightActionMonad (LeftMod A) B.X : LeftMod A ⥤ LeftMod A) := h₁
  have : Functor.Linear k (rightActionMonad (LeftMod A) B.X : LeftMod A ⥤ LeftMod A) := h₂
  have : PreservesFiniteColimits (rightActionMonad (LeftMod A) B.X : LeftMod A ⥤ LeftMod A) := h₃
  obtain ⟨T, hT, hv⟩ := exists_isRelativeDeligneProduct (A := B.X) exists_abelian hM
  have hE : IsRightExactLinear k (toBimod A B) :=
    ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, ⟨fun _ _ _ => inferInstance⟩⟩
  exact ⟨T.postcomp (toBimod A B) hE, hT.postcomp_of_isEquivalence _ hE,
    fun m n => congrArg (fun t : LeftMod A => unmop t.X) (hv m n)⟩

end Product

end Checks.AlgebraModules

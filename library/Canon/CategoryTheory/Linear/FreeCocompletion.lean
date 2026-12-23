import Canon.CategoryTheory.Bicategory.FullyDualizable
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

universe w v u u'

namespace CategoryTheory

open Opposite MonoidalCategory Limits
open scoped ExternalProduct

namespace Linear

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

def IsLinearPresheaf : ObjectProperty (Cᵒᵖ ⥤ ModuleCat.{v} k) := fun P =>
  ∀ ⦃X Y : C⦄ (r : k) (f g : X ⟶ Y), P.map (r • f + g).op = r • P.map f.op + P.map g.op

abbrev LeftModule := (IsLinearPresheaf k C).FullSubcategory

def IsLinearCopresheaf : ObjectProperty (C ⥤ ModuleCat.{v} k) := fun F =>
  ∀ ⦃X Y : C⦄ (r : k) (f g : X ⟶ Y), F.map (r • f + g) = r • F.map f + F.map g

abbrev RightModule := (IsLinearCopresheaf k C).FullSubcategory

def yonedaModule : C ⥤ LeftModule k C :=
  (IsLinearPresheaf k C).lift (linearYoneda k C) fun X => by
    intro Y Z r f g
    refine ModuleCat.hom_ext (LinearMap.ext fun (h : Z ⟶ X) => ?_)
    change (r • f + g) ≫ h = r • (f ≫ h) + g ≫ h
    rw [Preadditive.add_comp, Linear.smul_comp]

variable {C} {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D]

def bimoduleOfFunctor (F : C ⥤ D) : C ⥤ Dᵒᵖ ⥤ ModuleCat.{v} k :=
  F ⋙ linearYoneda k D

def pullback (F : C ⥤ D) [F.Additive] [F.Linear k] : LeftModule k D ⥤ LeftModule k C :=
  (IsLinearPresheaf k C).lift
    ((IsLinearPresheaf k D).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F.op) fun P => by
    intro X Y r f g
    change P.obj.map (F.map (r • f + g)).op =
      r • P.obj.map (F.map f).op + P.obj.map (F.map g).op
    rw [F.map_add, F.map_smul]
    exact P.property r _ _

end Linear

namespace Linear

variable (k : Type v) [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D]

noncomputable def bimoduleHatPresheaf (M : C ⥤ Dᵒᵖ ⥤ ModuleCat.{v} k) :
    (Cᵒᵖ ⥤ ModuleCat.{v} k) ⥤ Dᵒᵖ ⥤ ModuleCat.{v} k :=
  Functor.whiskeringLeft₂ (ModuleCat.{v} k) ⋙
    (Functor.whiskeringRight (C ⥤ ModuleCat.{v} k) _ (ModuleCat.{v} k)).obj
      ((evaluation _ (Cᵒᵖ ⥤ C ⥤ ModuleCat.{v} k)).obj (curriedTensor (ModuleCat.{v} k)).flip ⋙
        coendFunctor C (ModuleCat.{v} k)) ⋙
    (Functor.whiskeringLeft Dᵒᵖ (C ⥤ ModuleCat.{v} k) (ModuleCat.{v} k)).obj M.flip

noncomputable def bimoduleHat (M : C ⥤ Dᵒᵖ ⥤ ModuleCat.{v} k)
    (hM : ∀ c, IsLinearPresheaf k D (M.obj c)) : LeftModule k C ⥤ LeftModule k D :=
  (IsLinearPresheaf k D).lift ((IsLinearPresheaf k C).ι ⋙ bimoduleHatPresheaf k M) fun P => by
    have key : ∀ {I J : Cᵒᵖ ⥤ C ⥤ ModuleCat.{v} k} (r : k) (a b c : I ⟶ J),
        a = r • b + c → coend.map a = r • coend.map b + coend.map c := by
      rintro I J r a b c rfl
      refine coend.hom_ext fun j => ?_
      simp only [coend.ι_map, Preadditive.comp_add, Linear.comp_smul, NatTrans.app_add,
        NatTrans.app_smul, Preadditive.add_comp, Linear.smul_comp]
    intro X Y r f g
    refine key r _ _ _ ?_
    refine NatTrans.ext (funext fun c₁ => NatTrans.ext (funext fun c₂ => ?_))
    change (M.obj c₂).map (r • f + g).op ▷ P.obj.obj c₁ =
      r • ((M.obj c₂).map f.op ▷ P.obj.obj c₁) + (M.obj c₂).map g.op ▷ P.obj.obj c₁
    rw [hM c₂ r f g, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]

noncomputable def freeCocompletionMap (F : C ⥤ D) [F.Additive] [F.Linear k] :
    LeftModule k C ⥤ LeftModule k D :=
  bimoduleHat k (bimoduleOfFunctor k F) fun c => ((yonedaModule k D).obj (F.obj c)).property

end Linear

namespace Linear

variable (k : Type v) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

structure DayConvolution (F G : LeftModule k C) where
  obj : LeftModule k C
  unit : F.obj ⊠ G.obj ⟶ tensor Cᵒᵖ ⋙ obj.obj
  existsUnique_desc (H : LeftModule k C) (α : F.obj ⊠ G.obj ⟶ tensor Cᵒᵖ ⋙ H.obj) :
    ∃! β : obj ⟶ H, unit ≫ Functor.whiskerLeft (tensor Cᵒᵖ) β.hom = α

end Linear

def MonoidalCategory.invariants (k : Type w) [CommRing k] (A : Type u) [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] : A ⥤ ModuleCat.{v} k :=
  (linearCoyoneda k A).obj (op (𝟙_ A))

section Generation

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

namespace Linear.LeftModule

def IsGeneratedByInvariants (o : C) (F : LeftModule k C) : Prop :=
  ∀ c : C, Submodule.span k
    (Set.range fun p : F.obj.obj (op o) × (c ⟶ o) => (F.obj.map p.2.op).hom p.1) = ⊤

def IsGeneratedBy (o : C) (F : LeftModule k C) (s₀ : F.obj.obj (op o)) : Prop :=
  ∀ c : C, Function.Surjective fun f : c ⟶ o => (F.obj.map f.op).hom s₀

def IsCyclic (o : C) (F : LeftModule k C) : Prop :=
  ∃ s₀, IsGeneratedBy o F s₀

end Linear.LeftModule

namespace Linear.RightModule

def IsGeneratedByInvariants (o : C) (F : RightModule k C) : Prop :=
  ∀ c : C, Submodule.span k
    (Set.range fun p : F.obj.obj o × (o ⟶ c) => (F.obj.map p.2).hom p.1) = ⊤

def IsGeneratedBy (o : C) (F : RightModule k C) (s₀ : F.obj.obj o) : Prop :=
  ∀ c : C, Function.Surjective fun f : o ⟶ c => (F.obj.map f).hom s₀

def IsCyclic (o : C) (F : RightModule k C) : Prop :=
  ∃ s₀, IsGeneratedBy o F s₀

end Linear.RightModule

end Generation

namespace Bicategory.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

def IsDualizable (x : B) : Prop :=
  ∃ y : B, Nonempty (M.DualityData x y)

def IsNondegeneratePairing {x y : B} (ev : M.tensorObj y x ⟶ M.tensorUnit) : Prop :=
  ∃ d : M.DualityData x y, d.ev = ev

end Bicategory.GrayMonoid

end CategoryTheory

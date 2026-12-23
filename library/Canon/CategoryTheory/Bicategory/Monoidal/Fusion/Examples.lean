import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.ObjectProperty.Basic

universe w v u₁ v₁ w₁ u₂ v₂ w₂

open CategoryTheory Bicategory MonoidalCategory Limits
open scoped CategoryTheory.Prod

namespace CategoryTheory

variable (K : Type w) [Field K]

structure SemisimpleTwoRep (𝒢 : Type u₁) [Bicategory.{w₁, v₁} 𝒢] where
  toPseudofunctor : Pseudofunctor 𝒢 (FinSemisimpleLinCat.{w, v, v + 1} K)

namespace SemisimpleTwoRep

variable {K} {𝒢 : Type u₁} [Bicategory.{w₁, v₁} 𝒢]

open scoped Pseudofunctor.StrongTrans in
instance bicategory : Bicategory (SemisimpleTwoRep.{w, v} K 𝒢) :=
  inferInstanceAs (Bicategory (InducedBicategory
    (Pseudofunctor 𝒢 (FinSemisimpleLinCat.{w, v, v + 1} K))
    (SemisimpleTwoRep.toPseudofunctor (K := K))))

noncomputable def rank (V : SemisimpleTwoRep.{w, v} K 𝒢) (x : 𝒢) : ℕ :=
  numSimpleObjects (V.toPseudofunctor.obj x).carrier

open scoped Pseudofunctor.StrongTrans

variable {V W : SemisimpleTwoRep.{w, v} K 𝒢}

def modificationSubmodule (η θ : V ⟶ W) :
    Submodule K (∀ a : 𝒢, η.hom.app a ⟶ θ.hom.app a) where
  carrier := {m | ∀ {a b : 𝒢} (f : a ⟶ b),
    V.toPseudofunctor.map f ◁ m b ≫ (θ.hom.naturality f).hom =
      (η.hom.naturality f).hom ≫ m a ▷ W.toPseudofunctor.map f}
  add_mem' {m n} hm hn a b f :=
    have hl : V.toPseudofunctor.map f ◁ (m b + n b) =
        V.toPseudofunctor.map f ◁ m b + V.toPseudofunctor.map f ◁ n b :=
      FinSemisimpleLinCat.hom₂_ext fun _ => rfl
    have hr : (m a + n a) ▷ W.toPseudofunctor.map f =
        m a ▷ W.toPseudofunctor.map f + n a ▷ W.toPseudofunctor.map f :=
      FinSemisimpleLinCat.hom₂_ext fun _ => (W.toPseudofunctor.map f).functor.map_add
    (congrArg (· ≫ _) hl).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) (hm f) (hn f)).trans
        ((Preadditive.comp_add _ _ _ _ _ _).symm.trans (congrArg (_ ≫ ·) hr.symm))))
  zero_mem' {a b} f :=
    have hl : V.toPseudofunctor.map f ◁ (0 : η.hom.app b ⟶ θ.hom.app b) = 0 :=
      FinSemisimpleLinCat.hom₂_ext fun _ => rfl
    have hr : (0 : η.hom.app a ⟶ θ.hom.app a) ▷ W.toPseudofunctor.map f = 0 :=
      FinSemisimpleLinCat.hom₂_ext fun _ => (W.toPseudofunctor.map f).functor.map_zero _ _
    (congrArg (· ≫ _) hl).trans (Limits.zero_comp.trans
      (Limits.comp_zero.symm.trans (congrArg (_ ≫ ·) hr.symm)))
  smul_mem' r m hm a b f :=
    have hl : V.toPseudofunctor.map f ◁ (r • m b) = r • (V.toPseudofunctor.map f ◁ m b) :=
      FinSemisimpleLinCat.hom₂_ext fun _ => rfl
    have hr : (r • m a) ▷ W.toPseudofunctor.map f = r • (m a ▷ W.toPseudofunctor.map f) :=
      FinSemisimpleLinCat.hom₂_ext fun _ =>
        Functor.map_smul (W.toPseudofunctor.map f).functor r _
    (congrArg (· ≫ _) hl).trans ((Linear.smul_comp _ _ _ _ _ _).trans
      ((congrArg (r • ·) (hm f)).trans
        ((Linear.comp_smul _ _ _ _ _ _).symm.trans (congrArg (_ ≫ ·) hr.symm))))

def modificationEquiv (η θ : V ⟶ W) : (η ⟶ θ) ≃ modificationSubmodule η θ where
  toFun Γ := ⟨fun a => Γ.hom.as.app a, fun f => Γ.hom.as.naturality f⟩
  invFun m := ⟨⟨⟨m.1, fun f => m.2 f⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance homPreadditive (V W : SemisimpleTwoRep.{w, v} K 𝒢) : Preadditive (V ⟶ W) where
  homGroup η θ := (modificationEquiv η θ).addCommGroup
  add_comp _ _ _ Γ Δ Λ := (modificationEquiv _ _).injective (Subtype.ext (funext fun a =>
    Preadditive.add_comp _ _ _ (Γ.hom.as.app a) (Δ.hom.as.app a) (Λ.hom.as.app a)))
  comp_add _ _ _ Λ Γ Δ := (modificationEquiv _ _).injective (Subtype.ext (funext fun a =>
    Preadditive.comp_add _ _ _ (Λ.hom.as.app a) (Γ.hom.as.app a) (Δ.hom.as.app a)))

instance homLinear (V W : SemisimpleTwoRep.{w, v} K 𝒢) : Linear K (V ⟶ W) where
  homModule η θ := (modificationEquiv η θ).module K
  smul_comp _ _ _ r Γ Λ := (modificationEquiv _ _).injective (Subtype.ext (funext fun a =>
    Linear.smul_comp _ _ _ r (Γ.hom.as.app a) (Λ.hom.as.app a)))
  comp_smul _ _ _ Λ r Γ := (modificationEquiv _ _).injective (Subtype.ext (funext fun a =>
    Linear.comp_smul _ _ _ (Λ.hom.as.app a) r (Γ.hom.as.app a)))

variable (K 𝒢) in
structure PointwiseMonoidal [IsAlgClosed K] where
  monoidal : MonoidalBicategory (SemisimpleTwoRep.{w, v} K 𝒢)
  symmetric : SymmetricMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors
  rank_unit (x : 𝒢) : monoidal.tensorUnit.unit.rank x = 1
  rank_tensorObj (V W : SemisimpleTwoRep.{w, v} K 𝒢) (x : 𝒢) :
    (monoidal.tensorObj V W).rank x = V.rank x * W.rank x

end SemisimpleTwoRep

abbrev TwoGroupRep (G : Type u₁) [Category.{v₁} G] [MonoidalCategory G] :=
  SemisimpleTwoRep.{w, v} K (MonoidalSingleObj G)

abbrev GradedTwoVect (G : Type u₁) [Category.{v₁} G] :=
  SemisimpleTwoRep.{w, v} K (LocallyDiscrete G)

section GCrossed

variable {G : Type u₁} [Group G] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  (grade : G → ObjectProperty C) (grade_unit : grade 1 (𝟙_ C))
  (grade_tensor : ∀ {g h : G} {X Y : C}, grade g X → grade h Y → grade (g * h) (X ⊗ Y))
include grade_unit grade_tensor

def GradedDelooping.oneCells : OneCellPredicate
    (InducedBicategory (MonoidalSingleObj Cᴹᵒᵖ) fun _ : G => MonoidalSingleObj.star Cᴹᵒᵖ) where
  mem {g h} f := grade (@id G h * (@id G g)⁻¹) (MonoidalOpposite.unmop f.hom)
  id_mem g := by
    show grade (@id G g * (@id G g)⁻¹) (𝟙_ C)
    rw [mul_inv_cancel]
    exact grade_unit
  comp_mem {a b c} {f g} hf hg := by
    have h := grade_tensor hg hf
    rw [mul_assoc, inv_mul_cancel_left] at h
    exact h

abbrev GradedDelooping := PredicateSubbicategory (GradedDelooping.oneCells grade grade_unit grade_tensor)

end GCrossed

section CrossedMonoidal

open Functor.LaxMonoidal

variable {k : Type w₂} [Field k] {G : Type u₁} [Group G] [Finite G] {C : Type u₂}
  [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- A monoidal structure on the 2-category with objects the elements of `G` and 1-morphisms `g ⟶ h`
the objects of degree `h * g⁻¹` of a `G`-crossed braided category, as in Construction 2.1.23 of
Douglas and Reutter: objects are multiplied in `G`, an object acts on 1-morphisms from the left
through the action of `G` and from the right by the identity, and the interchanger is the crossed
braiding.

The grading has to be faithful, as `GCrossedBraiding` asks that every degree has a nonzero object. The
source asks this only for its last remark, that the 2-category then has one component. So categories
with zero degrees are left out, for example the vector spaces, all in degree `1`, for a group with
more than one element. -/
structure GradedDelooping.CrossedMonoidal (E : GCrossedBraiding k G C)
    (hunit : E.component 1 (𝟙_ C)) where
  monoidal : MonoidalBicategory (GradedDelooping E.component hunit E.tensor_mem)
  tensorObj_as (a b : GradedDelooping E.component hunit E.tensor_mem) :
    @id G (monoidal.tensorObj a b).as = @id G a.as * @id G b.as
  tensorUnit_as : @id G monoidal.tensorUnit.unit.as = 1
  leftIso {a b c : GradedDelooping E.component hunit E.tensor_mem} (f : b ⟶ c) :
    MonoidalOpposite.unmop (monoidal.tensorHom (𝟙 a) f).1.hom ≅
      (E.action.obj ⟨@id G a.as⟩).obj (MonoidalOpposite.unmop f.1.hom)
  rightIso {a b c : GradedDelooping E.component hunit E.tensor_mem} (f : b ⟶ c) :
    MonoidalOpposite.unmop (monoidal.tensorHom f (𝟙 a)).1.hom ≅ MonoidalOpposite.unmop f.1.hom
  leftIso_naturality {a b c : GradedDelooping E.component hunit E.tensor_mem} {f g : b ⟶ c}
    (η : f ⟶ g) : (monoidal.tensor.map₂ (𝟙 (𝟙 a) ×ₘ η)).hom.unmop ≫ (leftIso g).hom =
      (leftIso f).hom ≫ (E.action.obj ⟨@id G a.as⟩).map η.hom.unmop
  rightIso_naturality {a b c : GradedDelooping E.component hunit E.tensor_mem} {f g : b ⟶ c}
    (η : f ⟶ g) : (monoidal.tensor.map₂ (η ×ₘ 𝟙 (𝟙 a))).hom.unmop ≫ (rightIso g).hom =
      (rightIso f).hom ≫ η.hom.unmop
  interchanger {g₁ g₂ h₁ h₂ : GradedDelooping E.component hunit E.tensor_mem} (X : g₁ ⟶ g₂)
    (hX : E.component (@id G g₂.as * (@id G g₁.as)⁻¹) (MonoidalOpposite.unmop X.1.hom))
    (Y : h₁ ⟶ h₂) :
    ((tensorator monoidal.tensor (𝟙 g₁) X Y (𝟙 h₂)).hom ≫
        monoidal.tensor.map₂
          (((leftUnitor X).hom ≫ (rightUnitor X).inv) ×ₘ
            ((rightUnitor Y).hom ≫ (leftUnitor Y).inv)) ≫
          (tensorator monoidal.tensor X (𝟙 g₂) (𝟙 h₁) Y).inv).hom.unmop ≫
        ((leftIso Y).hom ⊗ₘ (rightIso X).hom) =
      ((rightIso X).hom ⊗ₘ (leftIso Y).hom) ≫
        (E.braiding hX
          ((E.action.obj ⟨@id G g₁.as⟩).obj (MonoidalOpposite.unmop Y.1.hom))).hom ≫
        ((μ E.action ⟨@id G g₂.as * (@id G g₁.as)⁻¹⟩ ⟨@id G g₁.as⟩).hom.app _ ≫
          (E.action.map (eqToHom (Discrete.ext (inv_mul_cancel_right (@id G g₂.as)
            (@id G g₁.as))))).hom.app _) ▷ _
  idempotentComplete : ∀ a b : GradedDelooping E.component hunit E.tensor_mem,
    _root_.CategoryTheory.IsIdempotentComplete (a ⟶ b)

end CrossedMonoidal

def Bicategory.IsEndotrivial (B : Type u₁) [Bicategory.{w₁, v₁} B]
    [∀ a b : B, Preadditive (a ⟶ b)] : Prop :=
  ∀ X : B, IsIndecomposable X → Simple (𝟙 X) ∧ ∀ f : X ⟶ X, Simple f → Nonempty (f ≅ 𝟙 X)

end CategoryTheory

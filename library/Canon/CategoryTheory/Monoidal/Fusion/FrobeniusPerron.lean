import Canon.CategoryTheory.Monoidal.Fusion.Multi.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Galois
import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.TensorProduct.Basic


noncomputable section

universe w v v' u u'

namespace CategoryTheory

open MonoidalCategory Limits TensorProduct

variable (D : Type u) [Category.{v} D] [Preadditive D] [MonoidalCategory D]

def FusionAlgebra : Type u := ℂ ⊗[ℤ] GrothendieckRing D

instance : Ring (FusionAlgebra D) := Algebra.TensorProduct.instRing

instance : Algebra ℂ (FusionAlgebra D) := Algebra.TensorProduct.leftAlgebra

variable {D}

def FusionAlgebra.simpleSpan (P : ObjectProperty D) : Submodule ℂ (FusionAlgebra D) :=
  Submodule.span ℂ ((fun i : SimpleClass D => ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out :
    FusionAlgebra D)) '' {i | P.isoClosure i.1.out})

def GrothendieckRing.map {C : Type u'} [Category.{v'} C] [Preadditive C] [MonoidalCategory C]
    (F : C ⥤ D) [F.Monoidal] [F.PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex C, S.ShortExact → (S.map F).ShortExact) :
    GrothendieckRing C →+* GrothendieckRing D :=
  RingQuot.lift ⟨(RingQuot.mkRingHom _).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (Skeleton.monoidHom F)), by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    have key (X : C) : MonoidAlgebra.mapDomainRingHom ℤ (Skeleton.monoidHom F)
        (MonoidAlgebra.of ℤ _ (toSkeleton X)) = MonoidAlgebra.of ℤ _ (toSkeleton (F.obj X)) := by
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapDomain_single]
      exact congrArg (MonoidAlgebra.single · 1) (F.mapSkeleton_obj_toSkeleton X)
    rw [RingHom.comp_apply, RingHom.comp_apply, map_add, key, key, key]
    exact RingQuot.mkRingHom_rel ⟨S.map F, hF S hS, rfl, rfl⟩⟩

instance Center.forget_preservesZeroMorphisms (C : Type u') [Category.{v'} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : (Center.forget C).PreservesZeroMorphisms where
  map_zero _ _ := rfl

def GrothendieckRing.forgetCenter (C : Type u') [Category.{v'} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C]
    (h : ∀ S : ShortComplex (Center C), S.ShortExact → (S.map (Center.forget C)).ShortExact) :
    GrothendieckRing (Center C) →+* GrothendieckRing C :=
  GrothendieckRing.map (Center.forget C) h

namespace MonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

structure TensorGrading [MonoidalPreadditive C] [HasFiniteBiproducts C] (G : Type w) [Group G]
    extends GroupGrading G C where
  unit_mem : component 1 (𝟙_ C)
  dual_mem {g : G} {X : C} : component g X → component g⁻¹ Xᘁ

def TensorGrading.IsFaithful [MonoidalPreadditive C] [HasFiniteBiproducts C] {G : Type w} [Group G]
    (γ : TensorGrading C G) : Prop :=
  ∀ g, ∃ X : C, γ.component g X ∧ ¬ IsZero X

def adjointSubcategory [HasBinaryBiproducts C] : ObjectProperty C := fun X =>
  ∀ P : ObjectProperty C, P (𝟙_ C) → (∀ {Y Z : C}, P Y → P Z → P (Y ⊗ Z)) →
    (∀ {Y : C}, P Y → P Yᘁ) → (∀ {Y Z : C} (f : Y ⟶ Z) [Mono f], P Z → P Y) →
    (∀ {Y Z : C} (f : Y ⟶ Z) [Epi f], P Y → P Z) → (∀ {Y Z : C}, P Y → P Z → P (Y ⊞ Z)) →
    (∀ Y : C, Simple Y → P (Y ⊗ Yᘁ)) → P X

end MonoidalCategory

variable (k : Type u) [Field k] (G : Type w) [Group G]

structure GroupTheoreticalDatum where
  [finite : Finite G]
  H : Subgroup G
  ω : G → G → G → kˣ
  cocycle (a b c e : G) : ω (a * b) c e * ω a b (c * e) = ω a b c * ω a (b * c) e * ω b c e
  normalised (a b : G) : ω 1 a b = 1 ∧ ω a 1 b = 1 ∧ ω a b 1 = 1
  ψ : H → H → kˣ
  coboundary (a b c : H) : ω a b c * ψ a b * ψ (a * b) c = ψ b c * ψ a (b * c)

variable {k G} [DecidableEq G]

structure GroupTheoreticalDatum.Bimodule (d : GroupTheoreticalDatum k G) where
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finiteDimensional : FiniteDimensional k V]
  grade : G → Submodule k V
  isInternal : DirectSum.IsInternal grade
  left : d.H → V →ₗ[k] V
  right : d.H → V →ₗ[k] V
  left_mem (a : d.H) {g : G} {v : V} : v ∈ grade g → left a v ∈ grade (a * g)
  right_mem (a : d.H) {g : G} {v : V} : v ∈ grade g → right a v ∈ grade (g * a)
  left_one (v : V) : left 1 v = (d.ψ 1 1 : k) • v
  right_one (v : V) : right 1 v = (d.ψ 1 1 : k) • v
  left_mul (a b : d.H) {g : G} {v : V} :
    v ∈ grade g → left a (left b v) = ((d.ω a b g * d.ψ a b : kˣ) : k) • left (a * b) v
  right_mul (a b : d.H) {g : G} {v : V} :
    v ∈ grade g → right b (right a v) = (((d.ω g a b)⁻¹ * d.ψ a b : kˣ) : k) • right (a * b) v
  left_right (a b : d.H) {g : G} {v : V} :
    v ∈ grade g → right b (left a v) = (((d.ω a g b)⁻¹ : kˣ) : k) • left a (right b v)

namespace GroupTheoreticalDatum.Bimodule

attribute [instance] addCommGroup module finiteDimensional

variable {d : GroupTheoreticalDatum k G}

@[ext]
structure Hom (X Y : d.Bimodule) where
  toLinearMap : X.V →ₗ[k] Y.V
  map_grade (g : G) {v : X.V} : v ∈ X.grade g → toLinearMap v ∈ Y.grade g
  map_left (a : d.H) (v : X.V) : toLinearMap (X.left a v) = Y.left a (toLinearMap v)
  map_right (a : d.H) (v : X.V) : toLinearMap (X.right a v) = Y.right a (toLinearMap v)

instance : Category.{u} d.Bimodule where
  Hom := Hom
  id X := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun g' _ h => g.map_grade g' (f.map_grade g' h),
    fun a v => (congrArg g.toLinearMap (f.map_left a v)).trans (g.map_left a _),
    fun a v => (congrArg g.toLinearMap (f.map_right a v)).trans (g.map_right a _)⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

end GroupTheoreticalDatum.Bimodule

end CategoryTheory

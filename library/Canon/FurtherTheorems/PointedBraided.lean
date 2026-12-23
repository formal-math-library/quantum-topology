/-
Pointed braided fusion categories and the functor to pre-metric groups.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.Lemmas.FurtherTheorems.PointedBraided.InvertibleClasses
import Canon.Lemmas.TensorCat.Functor
import Canon.FurtherTheorems.PointedBraided.PreMetricGroup
import Canon.TensorCat.InvertibleClasses
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Pointed braided fusion categories and pre-metric groups

Pointed braided fusion categories over a field `k` are the objects of a category in which a
morphism is a braided tensor functor up to isomorphism of tensor functors.  When `k` is
algebraically closed, the classes of simple objects of such a category form a finite abelian
group, and the braidings of the simple objects with themselves are the values of a quadratic form
on it.  This is a functor to pre-metric groups.

## Main definitions

* `FurtherTheorems.PointedBraided.BraidedTensorFunctor k C D`: the category of braided tensor
  functors from `C` to `D`.
* `FurtherTheorems.PointedBraided.PointedBraidedFusionCat k`: the pointed braided fusion categories
  over `k`, with their category structure `PointedBraidedFusionCat.instCategory`.
* `PointedBraidedFusionCat.preMetricGroup C`: the pre-metric group of `C`.
* `PointedBraidedFusionCat.inducedHom F`: the orthogonal homomorphism that `F` induces.
* `PointedBraidedFusionCat.toPreMetricGroup k`: the functor to pre-metric groups.
-/

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

namespace FurtherTheorems.PointedBraided

open CategoryTheory MonoidalCategory TensorCat

section BraidedTensorFunctor

variable (k : Type w) [Field k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  (E : Type u₃) [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- A **braided tensor functor** between braided `k`-linear monoidal categories: a braided
monoidal functor that is a tensor functor over `k`, that is `k`-linear, faithful and exact.  These
functors are the objects of a category whose morphisms are the monoidal natural transformations,
so that `F ≅ G` says that `F` and `G` are isomorphic as tensor functors.

See more: egno-tensor-categories p.213
See more: egno-tensor-categories p.83
See more: egno-tensor-categories p.48 -/
abbrev BraidedTensorFunctor : Type (max u₁ v₁ u₂ v₂) :=
  ObjectProperty.FullSubcategory fun F : BraidedFunctor C D => IsTensorFunctor k F.toFunctor

namespace BraidedTensorFunctor

/-- The identity functor. -/
abbrev id : BraidedTensorFunctor k C C where
  obj := { toFunctor := 𝟭 C }
  property := IsTensorFunctor.id k C

variable {k C D E}

/-- The composite of two braided tensor functors. -/
abbrev comp (F : BraidedTensorFunctor k C D) (G : BraidedTensorFunctor k D E) :
    BraidedTensorFunctor k C E where
  obj := { toFunctor := F.obj.toFunctor ⋙ G.obj.toFunctor }
  property := F.property.comp G.property

/-- The natural isomorphism of functors underlying an isomorphism of braided tensor functors. -/
def natIso {F G : BraidedTensorFunctor k C D} (e : F ≅ G) :
    F.obj.toFunctor ≅ G.obj.toFunctor where
  hom := e.hom.hom.hom
  inv := e.inv.hom.hom
  hom_inv_id := congrArg (·.hom.hom) e.hom_inv_id
  inv_hom_id := congrArg (·.hom.hom) e.inv_hom_id

/-- A monoidal natural isomorphism is an isomorphism of braided tensor functors. -/
theorem nonempty_iso {F G : BraidedTensorFunctor k C D} (e : F.obj.toFunctor ≅ G.obj.toFunctor)
    (he : NatTrans.IsMonoidal e.hom) : Nonempty (F ≅ G) :=
  ⟨ObjectProperty.isoMk _ ⟨{ hom := e.hom }, { hom := e.inv }, BraidedFunctor.Hom.ext e.hom_inv_id,
    BraidedFunctor.Hom.ext e.inv_hom_id⟩⟩

/-- Composition of braided tensor functors respects isomorphism. -/
theorem nonempty_comp_iso {F F' : BraidedTensorFunctor k C D} {G G' : BraidedTensorFunctor k D E}
    (e : F ≅ F') (e' : G ≅ G') : Nonempty (F.comp G ≅ F'.comp G') :=
  nonempty_iso (NatIso.hcomp (natIso e) (natIso e'))
    (inferInstanceAs (NatTrans.IsMonoidal (e.hom.hom.hom ◫ e'.hom.hom.hom)))

end BraidedTensorFunctor

end BraidedTensorFunctor

set_option linter.checkUnivs false in
/-- A **pointed braided fusion category** over `k`, bundled: a braided fusion category in which
every simple object is invertible.

Convention: `k` is any field; the source takes it algebraically closed of characteristic zero.

See more: egno-tensor-categories p.221
See more: egno-tensor-categories p.125 -/
structure PointedBraidedFusionCat (k : Type w) [Field k] extends BraidedFusionCat.{w, v, u} k where
  /-- Every simple object is invertible. -/
  isPointed : TensorCat.IsPointed carrier

namespace PointedBraidedFusionCat

variable {k : Type w} [Field k]

open BraidedTensorFunctor in
/-- The **category of pointed braided fusion categories** over `k`.  A morphism is a class of
braided tensor functors, where two functors are in one class when they are isomorphic as tensor
functors; classes are composed by composing functors.

See more: egno-tensor-categories p.223 -/
instance instCategory : Category (PointedBraidedFusionCat.{w, v, u} k) where
  Hom C D := Quotient (isIsomorphicSetoid (BraidedTensorFunctor k C.carrier D.carrier))
  id C := Quotient.mk _ (.id k C.carrier)
  comp := Quotient.map₂ .comp fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => nonempty_comp_iso e e'
  id_comp := by
    rintro C D ⟨F⟩
    exact Quotient.sound (nonempty_iso F.obj.toFunctor.leftUnitor inferInstance)
  comp_id := by
    rintro C D ⟨F⟩
    exact Quotient.sound (nonempty_iso F.obj.toFunctor.rightUnitor inferInstance)
  assoc := by
    rintro A B C D ⟨F⟩ ⟨G⟩ ⟨H⟩
    exact Quotient.sound (nonempty_iso (Functor.associator _ _ _) inferInstance)

variable [IsAlgClosed k]

/-- The scalar by which the braiding `X ⊗ X ≅ X ⊗ X` of a simple object `X` with itself acts, as a
function of the class of `X`. -/
noncomputable def selfBraiding (C : PointedBraidedFusionCat.{w, v, u} k)
    (g : InvertibleClasses C.carrier) : kˣ :=
  let X := (fromSkeleton C.carrier).obj g
  have : Simple X := (isGroupOfSimples_fromSkeleton k C.isPointed).simple g
  .mk0 (endScalar k (β_ X X).hom) (endScalar_braiding_ne_zero k C.isPointed X)

/-- The braiding of a simple object with itself is the multiple of the identity by its scalar. -/
theorem braiding_eq_selfBraiding_smul (C : PointedBraidedFusionCat.{w, v, u} k)
    (g : InvertibleClasses C.carrier) :
    (β_ ((fromSkeleton C.carrier).obj g) ((fromSkeleton C.carrier).obj g)).hom =
      (C.selfBraiding g : k) • 𝟙 _ :=
  have := (isGroupOfSimples_fromSkeleton k C.isPointed).simple g
  (endScalar_braiding_smul k C.isPointed _).symm

/-- The **pre-metric group** of a pointed braided fusion category `C` over an algebraically closed
field `k`.  The group consists of the isomorphism classes of simple objects of `C`; these are the
invertible objects, and the group law, written additively, is the tensor product.  The value of
the quadratic form at the class of `X` is the scalar in `kˣ` by which the braiding of `X` with
itself acts.

Convention: `k` may have any characteristic; the source takes characteristic zero.

See more: egno-tensor-categories p.221 -/
noncomputable def preMetricGroup (C : PointedBraidedFusionCat.{w, v, u} k) :
    PreMetricGroup.{u} kˣ :=
  have hx := isGroupOfSimples_fromSkeleton k C.isPointed
  { carrier := Additive (InvertibleClasses C.carrier)
    finite := hx.finite
    form := .ofMul (fun g => C.selfBraiding g.toMul)
      (fun g => hx.selfBraiding_inv C.braiding_eq_selfBraiding_smul g.toMul)
      fun g g' h => hx.polar_mul_left C.braiding_eq_selfBraiding_smul g.toMul g'.toMul h.toMul }

/-- The **orthogonal homomorphism induced by a braided tensor functor** `F` from `C` to `D`, from
the pre-metric group of `C` to that of `D`: it takes the class of `X` to the class of `F X`.

See more: egno-tensor-categories p.223 -/
noncomputable def inducedHom {C D : PointedBraidedFusionCat.{w, v, u} k}
    (F : BraidedTensorFunctor k C.carrier D.carrier) : C.preMetricGroup ⟶ D.preMetricGroup where
  toLinearMap := (Units.map (Skeleton.monoidHom F.obj.toFunctor)).toAdditive.toIntLinearMap
  map_app' g := by
    have := F.property.additive
    have := F.property.linear
    exact congrArg Additive.ofMul (Units.ext
      (endScalar_braiding_monoidHom k C.isPointed D.isPointed F.obj.toFunctor g.toMul))

variable (k) in
/-- The **functor from pointed braided fusion categories to pre-metric groups**, over an
algebraically closed field `k`: it takes a category to its pre-metric group and the class of a
braided tensor functor to the orthogonal homomorphism that the functor induces.

See more: egno-tensor-categories p.223 -/
noncomputable def toPreMetricGroup :
    PointedBraidedFusionCat.{w, v, u} k ⥤ PreMetricGroup.{u} kˣ where
  obj := preMetricGroup
  map := Quotient.lift inducedHom fun _ _ ⟨e⟩ => QuadraticMap.Isometry.ext fun _ =>
    congrArg Additive.ofMul (Units.ext
      (congr_toSkeleton_of_iso ((BraidedTensorFunctor.natIso e).app _)))
  map_id _ := QuadraticMap.Isometry.ext fun _ =>
    congrArg Additive.ofMul (Units.ext (toSkeleton_fromSkeleton_obj _))
  map_comp := by
    rintro C D E ⟨F⟩ ⟨G⟩
    exact QuadraticMap.Isometry.ext fun g => congrArg Additive.ofMul (Units.ext
      (G.obj.toFunctor.mapSkeleton_obj_toSkeleton _).symm)

end PointedBraidedFusionCat

end FurtherTheorems.PointedBraided

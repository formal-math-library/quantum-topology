import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The translation category of an affine group over its trivial torsors

For `G = Spec H` the points of the quotient of `G` by its translation action form a category in
which each map of algebras carries exactly one map between two given points.  So the identity
point over the ground ring is initial.  The functor forgetting the point to the trivial torsors
has a left adjoint, sending an algebra `R` to the universal point over `R ⊗ H`.

## Main results

* `DerivedGeometry.Translation.forgetPoint`: the functor to trivial torsors.
* `DerivedGeometry.Translation.universal`, `DerivedGeometry.Translation.adjunction`: its left
  adjoint.
* `DerivedGeometry.Translation.isInitialOrigin`: the initial object.
* `DerivedGeometry.Translation.isInitialUniversalElement`: the universal point is initial among the
  points of the group.
-/

universe u

open CategoryTheory Limits
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The group of points acting on itself by translation on the left. -/
def translationAction : ActedFunctor (affineGroupFunctor k H) where
  space := affineGroupFunctor k H ⋙ CategoryTheory.forget GrpCat.{u}
  act R :=
    { toFun := fun g => show ((affineGroupFunctor k H).obj R → (affineGroupFunctor k H).obj R) from
        fun x => g * x
      map_one' := funext fun x : (affineGroupFunctor k H).obj R => one_mul x
      map_mul' := fun g h => funext fun x : (affineGroupFunctor k H).obj R => mul_assoc g h x }
  natural f g x := map_mul ((affineGroupFunctor k H).map f).hom g x

/-- The translation category: an algebra with a point of the group over it. -/
abbrev Translation : Type (u + 1) := (translationAction k H).QuotientPoint

/-- The trivial torsors: an algebra, with the group as automorphisms. -/
abbrev TrivialTorsors : Type (u + 1) :=
  (ActedFunctor.point (affineGroupFunctor k H)).QuotientPoint

namespace Translation

variable {k H}

/-- The trivial torsor over an algebra. -/
abbrev torsor (R : CommAlgCat.{u} k) : TrivialTorsors k H := ⟨R, PUnit.unit⟩

/-- The point of an object of the translation category, as an element of the group. -/
def groupPoint (a : Translation k H) : (affineGroupFunctor k H).obj a.base := a.point

/-- A map carries the point of its source to that of its target. -/
theorem act_groupPoint {a b : Translation k H} (f : a ⟶ b) :
    f.elem * (affineGroupFunctor k H).map f.base (groupPoint a) = groupPoint b :=
  f.act_map

variable (k H)

/-- Forgetting the point. -/
abbrev forgetPoint : Translation k H ⥤ TrivialTorsors k H where
  obj a := torsor a.base
  map f := ⟨f.base, f.elem, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {k H}

/-- A map of algebras carries exactly one map of the translation category. -/
def homOfBase {a b : Translation k H} (f : a.base ⟶ b.base) : a ⟶ b where
  base := f
  elem := groupPoint b * ((affineGroupFunctor k H).map f (groupPoint a))⁻¹
  act_map := inv_mul_cancel_right (G := (affineGroupFunctor k H).obj b.base) _ _

/-- Maps of the translation category are determined by their maps of algebras. -/
theorem hom_ext {a b : Translation k H} {f g : a ⟶ b} (h : f.base = g.base) : f = g := by
  refine ActedFunctor.QuotientPoint.Hom.ext h ?_
  have hf := act_groupPoint f
  have hg := act_groupPoint g
  rw [← h] at hg
  exact mul_right_cancel (G := (affineGroupFunctor k H).obj b.base) (hf.trans hg.symm)

/-- The identity point over the ground ring. -/
def origin : Translation k H := ⟨CommAlgCat.of k k, (1 : (affineGroupFunctor k H).obj _)⟩

/-- The identity point over the ground ring is initial. -/
def isInitialOrigin : IsInitial (origin : Translation k H) :=
  IsInitial.ofUniqueHom (fun b => homOfBase (CommAlgCat.ofHom (Algebra.ofId k b.base)))
    fun _ _ => hom_ext (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))

variable (k H)

/-- The universal point of the group, as an element of its functor of points. -/
def universalElement : (translationAction k H).space.Elements :=
  ⟨CommAlgCat.of k H, HopfAlgebra.universalPoint k H⟩

variable {k H}

/-- The universal point is initial among the points of the group. -/
def isInitialUniversalElement : IsInitial (universalElement k H) :=
  IsInitial.ofUniqueHom
    (fun y => CategoryOfElements.homMk _ _
      (CommAlgCat.ofHom (show HopfAlgebra.Points k H y.1 from y.2).val.ofConv) (Units.ext rfl))
    fun y f => Subtype.ext (CommAlgCat.hom_ext
      (congrArg (fun p : HopfAlgebra.Points k H y.1 => p.val.ofConv) f.2))

variable (k H)

/-- The universal point, over the tensor product with `H`. -/
def universalObj (a : TrivialTorsors k H) : Translation k H :=
  ⟨CommAlgCat.of k (a.base ⊗[k] H),
    (HopfAlgebra.Points.ofAlgHom k H Algebra.TensorProduct.includeRight :
      (affineGroupFunctor k H).obj _)⟩

variable {k H}

/-- The point classified by a map of trivial torsors to a point. -/
def descPoint {a : TrivialTorsors k H} {b : Translation k H}
    (h : a ⟶ (forgetPoint k H).obj b) : (affineGroupFunctor k H).obj b.base :=
  let e : (affineGroupFunctor k H).obj b.base := h.elem
  e⁻¹ * groupPoint b

/-- The map of algebras out of `R ⊗ H` of a map of trivial torsors to a point. -/
def descBase {a : TrivialTorsors k H} {b : Translation k H}
    (h : a ⟶ (forgetPoint k H).obj b) : (universalObj k H a).base ⟶ b.base :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift h.base.hom
    (show HopfAlgebra.Points k H b.base from descPoint h).val.ofConv fun _ _ => Commute.all _ _)

/-- The inclusion of an algebra as a map to its universal point. -/
def unitHom (a : TrivialTorsors k H) : a ⟶ (forgetPoint k H).obj (universalObj k H a) :=
  ⟨CommAlgCat.ofHom Algebra.TensorProduct.includeLeft, 1, rfl⟩

/-- A map to a point factors uniquely through the universal point. -/
def homEquiv (a : TrivialTorsors k H) (b : Translation k H) :
    (universalObj k H a ⟶ b) ≃ (a ⟶ (forgetPoint k H).obj b) where
  toFun f := unitHom a ≫ (forgetPoint k H).map f
  invFun h := homOfBase (descBase h)
  left_inv f := by
    refine hom_ext (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r x => ?_))
    have hf := act_groupPoint f
    have he : (unitHom a ≫ (forgetPoint k H).map f).elem = f.elem := by
      change f.elem * (affineGroupFunctor k H).map f.base 1 = f.elem
      rw [map_one, mul_one]
    have hd : descPoint (unitHom a ≫ (forgetPoint k H).map f) =
        (affineGroupFunctor k H).map f.base (groupPoint (universalObj k H a)) := by
      rw [descPoint, he, ← hf]
      exact inv_mul_cancel_left (G := (affineGroupFunctor k H).obj b.base) _ _
    let φ : a.base ⊗[k] H →ₐ[k] b.base := f.base.hom
    change φ (r ⊗ₜ[k] (1 : H)) * (show HopfAlgebra.Points k H b.base from
      descPoint (unitHom a ≫ (forgetPoint k H).map f)).val.ofConv x = φ (r ⊗ₜ[k] x)
    rw [hd]
    change φ (r ⊗ₜ[k] (1 : H)) * φ ((1 : a.base) ⊗ₜ[k] x) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  right_inv h := by
    have e : (affineGroupFunctor k H).map (descBase h) (groupPoint (universalObj k H a)) =
        descPoint h := by
      refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
      change Algebra.TensorProduct.lift h.base.hom _ (fun _ _ => Commute.all _ _)
        ((1 : a.base) ⊗ₜ[k] x) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    refine ActedFunctor.QuotientPoint.Hom.ext
      (CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)) ?_
    · change Algebra.TensorProduct.lift h.base.hom _ (fun _ _ => Commute.all _ _)
        (r ⊗ₜ[k] (1 : H)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change (groupPoint b * ((affineGroupFunctor k H).map (descBase h)
      (groupPoint (universalObj k H a)))⁻¹) * (affineGroupFunctor k H).map (descBase h) 1 = h.elem
    rw [e, map_one, mul_one, descPoint, mul_inv_rev]
    exact (congrArg (groupPoint b * ·) (by rw [inv_inv])).trans (mul_inv_cancel_left _ _)

theorem homEquiv_comp {a : TrivialTorsors k H} {b c : Translation k H}
    (g : b ⟶ c) (f : universalObj k H a ⟶ b) :
    homEquiv a c (f ≫ g) = homEquiv a b f ≫ (forgetPoint k H).map g :=
  (congrArg (unitHom a ≫ ·) ((forgetPoint k H).map_comp f g)).trans (Category.assoc _ _ _).symm

variable (k H)

/-- The universal point as a functor. -/
def universal : TrivialTorsors k H ⥤ Translation k H :=
  Adjunction.leftAdjointOfEquiv homEquiv fun _ _ _ g f => homEquiv_comp g f

/-- The universal point is left adjoint to forgetting the point. -/
def adjunction : universal k H ⊣ forgetPoint k H :=
  Adjunction.adjunctionOfEquivLeft homEquiv fun _ _ _ g f => homEquiv_comp g f

end Translation

end DerivedGeometry

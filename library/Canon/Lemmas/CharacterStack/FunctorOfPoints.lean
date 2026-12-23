import Canon.CharacterStack.Points
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The functor of points of an affine group scheme

## Main results

* `AffineGroup.exists_points_iso`: the functor of points is the functor that the group object
  `Spec H` represents.
-/

open CategoryTheory MonObj Opposite TensorProduct

universe u

namespace AffineGroup

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- **The functor of points of `Spec H`** is the functor represented by the group object `Spec H` in
the opposite of the category of commutative `k`-algebras: an `R`-valued point goes to the map
`Spec R → Spec H` that it is, and the product of points is the product of maps into a group
object. -/
theorem exists_points_iso :
    ∃ e : points k H ≅ opOp (CommAlgCat.{u} k) ⋙ yonedaGrpObj (op (CommAlgCat.of k H)),
      ∀ (R : CommAlgCat.{u} k) (g : (points k H).obj R),
        (e.hom.app R g : op R ⟶ op (CommAlgCat.of k H)) = (CommAlgCat.ofHom (Points.hom g)).op := by
  have hmul (R : CommAlgCat.{u} k) (g h : Points k H R) :
      (CommAlgCat.ofHom (g * h).hom).op = (show op R ⟶ op (CommAlgCat.of k H) from
        (CommAlgCat.ofHom g.hom).op) * (CommAlgCat.ofHom h.hom).op := by
    have e : (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map g.hom h.hom) =
        Algebra.TensorProduct.lift g.hom h.hom fun _ _ => Commute.all _ _ :=
      Algebra.TensorProduct.ext' fun a b => by simp
    exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun x =>
      DFunLike.congr_fun e (CoalgebraStruct.comul x)))
  let c (R : CommAlgCat.{u} k) : (points k H).obj R ≃* (op R ⟶ op (CommAlgCat.of k H)) :=
    { toFun := fun g => (CommAlgCat.ofHom (Points.hom g)).op
      invFun := fun φ => Points.of φ.unop.hom
      map_mul' := hmul R }
  exact ⟨NatIso.ofComponents (fun R => (c R).toGrpIso) fun _ => rfl, fun _ _ => rfl⟩

end AffineGroup

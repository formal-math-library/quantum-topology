import Canon.DerivedGeometry.DG.TensorProduct
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# The algebra of degree-zero cycles of a commutative dg algebra

## Main definitions

* `CommDGAlgCat.degreeZeroCycles`: the functor that takes a commutative dg algebra to the
  commutative algebra of its cycles of degree zero.
-/

universe u v

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- The cycles of degree zero, as a subalgebra. -/
noncomputable def zeroCycles (A : CommDGAlgCat.{v} k) : Subalgebra k A.obj.carrier where
  carrier := {x | x ∈ A.obj.deg 0 ∧ A.obj.d x = 0}
  one_mem' := ⟨SetLike.one_mem_graded A.obj.deg, DGAlgCat.d_unit A.obj⟩
  zero_mem' := ⟨zero_mem _, map_zero _⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  mul_mem' {x y} hx hy := ⟨by simpa using SetLike.mul_mem_graded hx.1 hy.1, by
    rw [A.obj.d_mul y hx.1, hx.2, hy.2, zero_mul, mul_zero, smul_zero, add_zero]⟩
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ c (SetLike.one_mem_graded A.obj.deg), by
      rw [map_smul, DGAlgCat.d_unit, smul_zero]⟩

/-- The cycles of degree zero commute with one another. -/
noncomputable instance zeroCyclesCommRing (A : CommDGAlgCat.{v} k) : CommRing (zeroCycles A) :=
  { (inferInstance : Ring (zeroCycles A)) with
    mul_comm := fun x y => Subtype.ext <| by
      have h := A.property x.2.1 y.2.1
      simpa using h }

/-- The map of degree-zero cycles induced by a map. -/
noncomputable def zeroCyclesMap {A B : CommDGAlgCat.{v} k} (f : A ⟶ B) :
    zeroCycles A →ₐ[k] zeroCycles B :=
  (f.hom.toAlgHom.comp (zeroCycles A).val).codRestrict (zeroCycles B) fun x =>
    ⟨f.hom.map_mem x.2.1, by
      show B.obj.d (f.hom.toAlgHom x.1) = 0
      rw [← f.hom.map_d, x.2.2, map_zero]⟩

/-- The commutative algebra of cycles of degree zero, functorially. -/
noncomputable def degreeZeroCycles : CommDGAlgCat.{v} k ⥤ CommAlgCat.{v} k where
  obj A := CommAlgCat.of k (zeroCycles A)
  map f := CommAlgCat.ofHom (zeroCyclesMap f)
  map_id _ := rfl
  map_comp _ _ := rfl

end CommDGAlgCat

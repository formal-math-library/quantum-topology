import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Sub dg algebras

A subalgebra of a commutative dg algebra that contains the homogeneous parts and the
differentials of its elements is a commutative dg algebra, and the inclusion is a map of such.

## Main definitions

* `CommDGAlgCat.ofSubalgebra`: the commutative dg algebra.
* `CommDGAlgCat.ofSubalgebraIncl`: the inclusion.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type v} [CommRing k] {A : CommDGAlgCat.{u} k} (B : Subalgebra k A.obj.carrier)

/-- The elements of degree `n` of a subalgebra. -/
def subDeg (n : ℤ) : Submodule k B :=
  (A.obj.deg n).comap B.val.toLinearMap

variable {B}

/-- Membership in a degree of a subalgebra. -/
theorem mem_subDeg {n : ℤ} {x : B} : x ∈ subDeg B n ↔ (x : A.obj.carrier) ∈ A.obj.deg n :=
  Iff.rfl

variable (hB : ∀ x ∈ B, ∀ n, (decompose A.obj.deg x n : A.obj.carrier) ∈ B)
  (hd : ∀ x ∈ B, A.obj.d x ∈ B)

include hB in
/-- The degrees of a homogeneous subalgebra decompose it. -/
theorem isInternal_subDeg : DirectSum.IsInternal (subDeg B) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (j) (_ : j ≠ n), subDeg B j) ≤
        (⨆ (j) (_ : j ≠ n), A.obj.deg j).comap B.val.toLinearMap :=
      iSup₂_le fun j hj y hy => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hy)
    exact Subtype.ext (Submodule.disjoint_def.1
      ((DirectSum.Decomposition.isInternal A.obj.deg).submodule_iSupIndep n) x hx (hle hx'))
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    have h : x = ∑ i ∈ (decompose A.obj.deg (x : A.obj.carrier)).support,
        (⟨_, hB x x.2 i⟩ : B) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      exact (sum_support_decompose A.obj.deg (x : A.obj.carrier)).symm
    rw [h]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
      (mem_subDeg.2 (decompose A.obj.deg (x : A.obj.carrier) i).2)

/-- The grading of a homogeneous subalgebra. -/
@[reducible] noncomputable def subGradedAlgebra : GradedAlgebra (subDeg B) :=
  { toGradedMonoid :=
      { one_mem := mem_subDeg.2 (SetLike.one_mem_graded A.obj.deg)
        mul_mem := fun _ _ _ _ hx hy => mem_subDeg.2 (SetLike.mul_mem_graded hx hy) }
    __ := (isInternal_subDeg hB).chooseDecomposition }

/-- A homogeneous subalgebra closed under the differential, as a commutative dg algebra. -/
noncomputable def ofSubalgebra : CommDGAlgCat.{u} k where
  obj :=
    { carrier := B
      deg := subDeg B
      gradedAlgebra := subGradedAlgebra hB
      d :=
        { toFun := fun x => ⟨A.obj.d x, hd x x.2⟩
          map_add' := fun x y => Subtype.ext (map_add A.obj.d (x : A.obj.carrier) y)
          map_smul' := fun c x => Subtype.ext (map_smul A.obj.d c (x : A.obj.carrier)) }
      d_mem := fun hx => A.obj.d_mem hx
      d_d := fun x => Subtype.ext (A.obj.d_d x)
      d_mul := fun y hx => Subtype.ext <| (A.obj.d_mul (y : A.obj.carrier) hx).trans (by simp) }
  property := fun hx hy => Subtype.ext <| (A.property hx hy).trans (by simp)

/-- The inclusion of a sub dg algebra. -/
noncomputable def ofSubalgebraIncl : ofSubalgebra hB hd ⟶ A :=
  ObjectProperty.homMk
    { toAlgHom := B.val
      map_mem := fun hx => hx
      map_d := fun _ => rfl }

/-- The homogeneous parts in a sub dg algebra are those in the algebra. -/
theorem coe_decompose_ofSubalgebra (x : (ofSubalgebra hB hd).obj.carrier) (n : ℤ) :
    (ofSubalgebraIncl hB hd).hom.toAlgHom
        (decompose (ofSubalgebra hB hd).obj.deg x n : (ofSubalgebra hB hd).obj.carrier) =
      (decompose A.obj.deg ((ofSubalgebraIncl hB hd).hom.toAlgHom x) n : A.obj.carrier) := by
  induction x using DirectSum.Decomposition.inductionOn (ofSubalgebra hB hd).obj.deg with
  | zero => simp
  | add x y hx hy => simp [decompose_add, hx, hy]
  | @homogeneous j x =>
    by_cases h : j = n
    · subst h
      rw [decompose_of_mem_same _ x.2,
        decompose_of_mem_same _ ((ofSubalgebraIncl hB hd).hom.map_mem x.2)]
    · rw [decompose_of_mem_ne _ x.2 h,
        decompose_of_mem_ne _ ((ofSubalgebraIncl hB hd).hom.map_mem x.2) h, map_zero]

end CommDGAlgCat

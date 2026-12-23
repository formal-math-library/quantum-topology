import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The product of two commutative dg algebras

The product of the underlying algebras, graded degree by degree and with the differential of each
factor, is a commutative dg algebra.

* `CommDGAlgCat.binaryProduct A B`: the product.
* `CommDGAlgCat.binaryFst`, `CommDGAlgCat.binarySnd`: the two projections.
-/

universe u v

open CategoryTheory DirectSum

namespace CommDGAlgCat

variable {k : Type v} [CommRing k] (A B : CommDGAlgCat.{u} k)

/-- The degree `n` of the product. -/
def prodDeg (n : ℤ) : Submodule k (A.obj.carrier × B.obj.carrier) :=
  (A.obj.deg n).prod (B.obj.deg n)

/-- The degrees of the product decompose it. -/
theorem isInternal_prodDeg : DirectSum.IsInternal (prodDeg A B) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hle : (⨆ (j) (_ : j ≠ n), prodDeg A B j) ≤
        (⨆ (j) (_ : j ≠ n), A.obj.deg j).prod (⨆ (j) (_ : j ≠ n), B.obj.deg j) :=
      iSup₂_le fun j hj => Submodule.prod_mono (le_iSup₂ (f := fun j (_ : j ≠ n) => A.obj.deg j) j hj)
        (le_iSup₂ (f := fun j (_ : j ≠ n) => B.obj.deg j) j hj)
    exact Prod.ext
      (Submodule.disjoint_def.1
        ((DirectSum.Decomposition.isInternal A.obj.deg).submodule_iSupIndep n) x.1 hx.1 (hle hx').1)
      (Submodule.disjoint_def.1
        ((DirectSum.Decomposition.isInternal B.obj.deg).submodule_iSupIndep n) x.2 hx.2 (hle hx').2)
  · refine Submodule.eq_top_iff'.2 fun x => ?_
    have h₁ : ((x.1, 0) : A.obj.carrier × B.obj.carrier) ∈ ⨆ n, prodDeg A B n := by
      rw [← sum_support_decompose A.obj.deg x.1]
      change LinearMap.inl k _ _ (∑ i ∈ _, (decompose A.obj.deg x.1 i : A.obj.carrier)) ∈ _
      rw [map_sum]
      exact sum_mem fun i _ =>
        Submodule.mem_iSup_of_mem i ⟨(decompose A.obj.deg x.1 i).2, zero_mem _⟩
    have h₂ : ((0, x.2) : A.obj.carrier × B.obj.carrier) ∈ ⨆ n, prodDeg A B n := by
      rw [← sum_support_decompose B.obj.deg x.2]
      change LinearMap.inr k _ _ (∑ i ∈ _, (decompose B.obj.deg x.2 i : B.obj.carrier)) ∈ _
      rw [map_sum]
      exact sum_mem fun i _ =>
        Submodule.mem_iSup_of_mem i ⟨zero_mem _, (decompose B.obj.deg x.2 i).2⟩
    have h : x = (x.1, 0) + (0, x.2) := by simp
    rw [h]
    exact add_mem h₁ h₂

/-- The grading of the product. -/
@[reducible] noncomputable def prodGradedAlgebra : GradedAlgebra (prodDeg A B) :=
  { toGradedMonoid :=
      { one_mem := ⟨SetLike.one_mem_graded A.obj.deg, SetLike.one_mem_graded B.obj.deg⟩
        mul_mem := fun _ _ _ _ hx hy =>
          ⟨SetLike.mul_mem_graded hx.1 hy.1, SetLike.mul_mem_graded hx.2 hy.2⟩ }
    __ := (isInternal_prodDeg A B).chooseDecomposition }

/-- The product of two commutative dg algebras. -/
noncomputable def binaryProduct : CommDGAlgCat.{u} k where
  obj :=
    { carrier := A.obj.carrier × B.obj.carrier
      deg := prodDeg A B
      gradedAlgebra := prodGradedAlgebra A B
      d := A.obj.d.prodMap B.obj.d
      d_mem := fun hx => ⟨A.obj.d_mem hx.1, B.obj.d_mem hx.2⟩
      d_d := fun x => Prod.ext (A.obj.d_d x.1) (B.obj.d_d x.2)
      d_mul := fun y hx => Prod.ext ((A.obj.d_mul y.1 hx.1).trans (by simp))
        ((B.obj.d_mul y.2 hx.2).trans (by simp)) }
  property := fun hx hy => Prod.ext ((A.property hx.1 hy.1).trans (by simp))
    ((B.property hx.2 hy.2).trans (by simp))

/-- The first projection of the product. -/
noncomputable def binaryFst : binaryProduct A B ⟶ A :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.fst k A.obj.carrier B.obj.carrier
      map_mem := fun hx => hx.1
      map_d := fun _ => rfl }

/-- The second projection of the product. -/
noncomputable def binarySnd : binaryProduct A B ⟶ B :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.snd k A.obj.carrier B.obj.carrier
      map_mem := fun hx => hx.2
      map_d := fun _ => rfl }

end CommDGAlgCat

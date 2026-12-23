/-
Subalgebras over a smaller ring of a graded algebra, graded by their homogeneous elements.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-!
# The grading of a subalgebra over a smaller ring

Let `B` be an algebra over a field `K`, graded by submodules `ℬ ν`, let `A` be a commutative
ring mapping to `K` and let `S` be an `A`-subalgebra of `B`.  The elements of `S` that lie in
`ℬ ν` form an `A`-submodule of `S`.  These submodules are independent, and they make `S` a
graded algebra over `A` as soon as they span it.

## Main definitions and results

* `Subalgebra.iSupIndep_comap_val`: the homogeneous parts of `S` are independent.
* `Subalgebra.gradedAlgebraOfISupEqTop`: `S` is a graded algebra when it is the sum of its
  homogeneous parts.
-/

namespace Subalgebra

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
  {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  {B : Type*} [Ring B] [Algebra K B] [Algebra A B] [IsScalarTower A K B]
  (ℬ : Γ → Submodule K B) (S : Subalgebra A B)

omit [DecidableEq Γ] [AddCommMonoid Γ] in
/-- The homogeneous parts of a subalgebra over a smaller ring of a graded algebra are
independent. -/
theorem iSupIndep_comap_val (h : iSupIndep ℬ) :
    iSupIndep fun ν => Submodule.comap S.val.toLinearMap ((ℬ ν).restrictScalars A) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at h ⊢
  intro s v hv hv0 i hi
  have h1 := h s (fun i => (v i : B)) hv (by
    rw [← AddSubmonoidClass.coe_finsetSum, hv0]
    rfl) i hi
  exact Subtype.ext h1

/-- A subalgebra over a smaller ring of a graded algebra that is the sum of its homogeneous
parts is a graded algebra. -/
@[instance_reducible]
noncomputable def gradedAlgebraOfISupEqTop [GradedAlgebra ℬ]
    (hS : ⨆ ν, Submodule.comap S.val.toLinearMap ((ℬ ν).restrictScalars A) = ⊤) :
    GradedAlgebra fun ν => Submodule.comap S.val.toLinearMap ((ℬ ν).restrictScalars A) :=
  letI : SetLike.GradedMonoid
      (fun ν => Submodule.comap S.val.toLinearMap ((ℬ ν).restrictScalars A)) :=
    { one_mem := (SetLike.GradedOne.one_mem : (1 : B) ∈ ℬ 0)
      mul_mem := fun _ _ _ _ hx hy => (SetLike.mul_mem_graded hx hy : _ ∈ ℬ _) }
  letI : DirectSum.Decomposition
      (fun ν => Submodule.comap S.val.toLinearMap ((ℬ ν).restrictScalars A)) :=
    DirectSum.IsInternal.chooseDecomposition _
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (iSupIndep_comap_val ℬ S (DirectSum.Decomposition.isInternal ℬ).submodule_iSupIndep) hS)
  { }

end Subalgebra

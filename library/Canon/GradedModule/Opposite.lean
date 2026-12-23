/-
The grading of the opposite of a graded ring.
-/
import Canon.GradedModule.Basic
import Mathlib.Algebra.Ring.Opposite

/-!
# The opposite of a graded ring

For a ring `A` with a `ℤ`-grading `𝒜`, the opposite ring `Aᵐᵒᵖ` is graded by the same
degrees. A graded left module over `Aᵐᵒᵖ` with this grading is a graded right module over `A`:
a right `A`-module, the element `a` acting as `MulOpposite.op a`, that is the internal direct
sum of its homogeneous components, an element of degree `i` of `A` sending the component of
degree `j` into the component of degree `i + j`.

## Main definitions

* `GradedModuleCatB.opGrading 𝒜`: the grading of `Aᵐᵒᵖ`, a graded ring.
-/

universe u w

open MulOpposite DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]

/-- The grading of the opposite ring `Aᵐᵒᵖ` of a graded ring `A`: the element `op a` has
degree `n` exactly when `a` has degree `n` in `A`. -/
def opGrading (𝒜 : ℤ → σ) (n : ℤ) : AddSubgroup Aᵐᵒᵖ where
  carrier := {b | unop b ∈ 𝒜 n}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem (𝒜 n)
  neg_mem' ha := neg_mem ha

/-- An element of the opposite ring has degree `n` exactly when the element of the ring under
it has degree `n`. -/
theorem mem_opGrading {𝒜 : ℤ → σ} {n : ℤ} {b : Aᵐᵒᵖ} : b ∈ opGrading 𝒜 n ↔ unop b ∈ 𝒜 n :=
  Iff.rfl

/-- The homogeneous component of degree `n` of a ring, sent into the opposite ring. -/
def opPiece (𝒜 : ℤ → σ) (n : ℤ) : 𝒜 n →+ opGrading 𝒜 n where
  toFun x := ⟨op (x : A), x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The decomposition of an element of the opposite ring into homogeneous components: the
components of the element of the ring under it. -/
def opDecompose (𝒜 : ℤ → σ) [GradedRing 𝒜] : Aᵐᵒᵖ →+ ⨁ n, opGrading 𝒜 n :=
  (DirectSum.map (opPiece 𝒜)).comp
    ((decomposeAddEquiv 𝒜).toAddMonoidHom.comp (opAddEquiv (α := A)).symm.toAddMonoidHom)

/-- The opposite of a graded ring is a graded ring for the grading `opGrading`. -/
instance instGradedRingOpGrading (𝒜 : ℤ → σ) [GradedRing 𝒜] : GradedRing (opGrading 𝒜) where
  one_mem := SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem {i j a b} ha hb := by
    have h : unop b * unop a ∈ 𝒜 (j + i) := SetLike.mul_mem_graded hb ha
    rwa [add_comm] at h
  toDecomposition := Decomposition.ofAddHom (ℳ := opGrading 𝒜) (opDecompose 𝒜)
    (AddMonoidHom.ext fun b => by
      obtain ⟨a, rfl⟩ := op_surjective b
      change DirectSum.coeAddMonoidHom (opGrading 𝒜)
        (DirectSum.map (opPiece 𝒜) (decompose 𝒜 a)) = op a
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous a =>
        rw [decompose_coe, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add a a' ha ha' => rw [decompose_add, map_add, map_add, ha, ha', op_add])
    (DirectSum.addHom_ext fun n b => by
      rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      change DirectSum.map (opPiece 𝒜) (decompose 𝒜 (unop (b : Aᵐᵒᵖ))) = _
      rw [decompose_of_mem 𝒜 b.2, DirectSum.map_of]
      rfl)

end GradedModuleCatB

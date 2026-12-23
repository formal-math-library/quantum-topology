import Canon.Algebra.Module.GradedModule.GradedCommutative
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.RingTheory.GradedAlgebra.Coalgebra

/-!
# Graded commutativity

A graded algebra is commutative in the graded sense when its product does not change under the
signed exchange of the factors of the tensor square.  On homogeneous elements this is the equation
`a b = (-1)^(i j) b a`.  So a differential graded algebra is graded commutative exactly when its
algebra is, and exactly when the ring of its graded pieces is.

## Main results

* `Checks.GradedCommutativity.isGradedComm_iff`: the equation on homogeneous elements.
* `Checks.GradedCommutativity.isGradedComm_iff_directSum`: the ring of the graded pieces.
* `Checks.GradedCommutativity.dgAlgCat_iff`: differential graded algebras.
-/

open scoped TensorProduct DirectSum

namespace Checks.GradedCommutativity

section Algebra

variable {R ι A : Type*} [CommRing R] [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]
  [Ring A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- A graded algebra is commutative in the graded sense when homogeneous elements commute up to
the sign of the product of their degrees. -/
theorem isGradedComm_iff : GradedAlgebra.IsGradedComm 𝒜 ↔
    ∀ ⦃i j : ι⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a) := by
  have key : ∀ (i j : ι) (a : 𝒜 i) (b : 𝒜 j),
      LinearMap.mul' R A ((GradedTensorProduct.of R 𝒜 𝒜).symm (GradedTensorProduct.comm 𝒜 𝒜
        (GradedTensorProduct.of R 𝒜 𝒜 ((a : A) ⊗ₜ[R] (b : A))))) =
      ((-1 : ℤˣ) ^ (i * j)) • ((b : A) * a) := by
    intro i j a b
    have h := GradedTensorProduct.comm_coe_tmul_coe (R := R) 𝒜 𝒜 a b
    change LinearMap.mul' R A ((GradedTensorProduct.of R 𝒜 𝒜).symm (GradedTensorProduct.comm 𝒜 𝒜
      (GradedTensorProduct.tmul R (a : A) (b : A)))) = _
    rw [h, Units.smul_def, map_zsmul, map_zsmul, Units.smul_def, mul_comm i j]
    rfl
  constructor
  · intro h i j a b ha hb
    exact (h.mul'_comm (a ⊗ₜ[R] b)).symm.trans (key i j ⟨a, ha⟩ ⟨b, hb⟩)
  · intro h
    refine ⟨fun x => ?_⟩
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
      | homogeneous a =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add b b' hb hb' => simp only [TensorProduct.tmul_add, map_add, hb, hb']
        | homogeneous b => exact (key _ _ a b).trans (h a.2 b.2).symm

/-- A graded algebra is commutative in the graded sense when the ring of its graded pieces is. -/
theorem isGradedComm_iff_directSum : GradedAlgebra.IsGradedComm 𝒜 ↔
    letI := SetLike.gnonUnitalRing 𝒜
    DirectSum.IsGradedCommutative fun i => 𝒜 i :=
  (isGradedComm_iff 𝒜).trans (DirectSum.isGradedCommutative_iff_internal 𝒜).symm

end Algebra

/-- A differential graded algebra is graded commutative when its graded algebra is commutative in
the graded sense. -/
theorem dgAlgCat_iff {R : Type*} [CommRing R] (A : DGAlgCat R) :
    A.IsGradedCommutative ↔ GradedAlgebra.IsGradedComm A.deg :=
  ⟨fun h => (isGradedComm_iff A.deg).2 fun _ _ _ _ ha hb => h ha hb,
    fun h _ _ _ _ ha hb => (isGradedComm_iff A.deg).1 h ha hb⟩

end Checks.GradedCommutativity

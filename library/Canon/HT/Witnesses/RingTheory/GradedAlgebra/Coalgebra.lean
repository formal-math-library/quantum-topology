import Canon.RingTheory.GradedAlgebra.Coalgebra
import Canon.RingTheory.GradedAlgebra.Coalgebra.Sanity
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open scoped TensorProduct DirectSum
open MvPolynomial

namespace HT.Witnesses.RingTheory.GradedAlgebra.Coalgebra

open GradedSanity

/-- The augmentation of the polynomial algebra `ℚ[X]`, `X` in degree `1`: `ε` is evaluation at
`0`, the constant coefficient, which vanishes on every homogeneous polynomial of positive
degree. -/
noncomputable def augPoly : GradedAlgebra.Augmentation degP where
  toAlgHom := aeval fun _ => (0 : ℚ)
  map_eq_zero_of_ne' := by
    intro n hn a ha
    have hh : a.IsHomogeneous n := (mem_homogeneousSubmodule n a).1 ha
    change eval (fun _ : Unit => (0 : ℚ)) a = 0
    rw [eval_zero', constantCoeff_eq]
    exact hh.coeff_eq_zero (by simpa using Ne.symm hn)

/-- The augmentation ideal of `augPoly` contains `X`, and not `1`. -/
theorem augPoly_ideal : (X () : P) ∈ augPoly.ideal ∧ (1 : P) ∉ augPoly.ideal := by
  simp [GradedAlgebra.Augmentation.ideal, augPoly, RingHom.mem_ker]

section Even

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- `H^*(ℂP^∞; ℚ) = ℚ[x]` with `|x| = 2` is graded-commutative: every degree is even, so the
Koszul sign is `+1` and `φγ = φ` is ordinary commutativity. -/
theorem evenPoly : GradedAlgebra.IsGradedComm degE := by
  have key : ∀ a b : P, GradedTensorProduct.comm degE degE
      (GradedTensorProduct.of ℚ degE degE (a ⊗ₜ b)) =
        GradedTensorProduct.of ℚ degE degE (b ⊗ₜ a) := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn degE with
    | zero => simp
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, map_add, ha, ha', TensorProduct.tmul_add, map_add]
    | homogeneous a =>
      induction b using DirectSum.Decomposition.inductionOn degE with
      | zero => simp
      | add b b' hb hb' =>
        rw [TensorProduct.tmul_add, map_add, map_add, hb, hb', TensorProduct.add_tmul, map_add]
      | homogeneous b =>
        rename_i i j
        rcases eq_or_ne (a : P) 0 with ha0 | ha0
        · simp [ha0]
        rw [show GradedTensorProduct.of ℚ degE degE ((a : P) ⊗ₜ (b : P)) =
          ((a : P) ᵍ⊗ₜ[ℚ] (b : P)) from rfl, GradedTensorProduct.comm_coe_tmul_coe,
          ((even_of_mem_degE a.2 ha0).mul_left j).neg_one_pow, one_smul]
  refine ⟨fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [key, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end Even

end HT.Witnesses.RingTheory.GradedAlgebra.Coalgebra


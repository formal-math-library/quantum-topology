import Canon.Algebra.Lie.CasimirGL2
import Canon.Lemmas.Lie.TensorPower
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Tests of the Casimir element of `U(gl_2)`

* The matrices `X₀`, `X₊`, `X₋` have trace zero, are linearly independent and span the matrices
  of trace zero: they form a basis of `sl_2`.  With the identity matrix they span `gl_2`.
* They satisfy `[X₀, X₊] = 2 X₊`, `[X₀, X₋] = -2 X₋`, `[X₊, X₋] = X₀`.
* The Casimir element commutes with the image of every matrix and lies in the centre of
  `U(gl_2)`; the product `X₊ X₋` alone does not.
* In the standard basis `H`, `E`, `F` of `sl_2` it is `(1/4) H H + (1/2) (E F + F E)`.
* It acts by `3/4` on the defining representation and by `0` on the trivial representation, so
  it is not a scalar.
-/

namespace LieAlgebra

namespace GLTwo

namespace CasimirSanity

open Matrix UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The basis of `sl_2` -/

/-- The three matrices have trace zero. -/
theorem trace_eq_zero :
    Matrix.trace xZero = 0 ∧ Matrix.trace xPlus = 0 ∧ Matrix.trace xMinus = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [xZero, trace_fin_two]
  · simp [xPlus, trace_fin_two]
  · simp [xMinus, trace_fin_two]

/-- Every matrix is a combination of `X₀`, `X₊`, `X₋` and the identity matrix. -/
theorem eq_smul_add (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = (-Complex.I * (M 0 1 - M 1 0) / 2) • xZero +
      (((M 0 0 - M 1 1) + Complex.I * (M 0 1 + M 1 0)) / 2) • xPlus +
      (((M 0 0 - M 1 1) - Complex.I * (M 0 1 + M 1 0)) / 2) • xMinus +
      ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero, xPlus, xMinus] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- The three matrices span the matrices of trace zero. -/
theorem span_eq_ker_trace :
    Submodule.span ℂ {xZero, xPlus, xMinus} = LinearMap.ker (traceLinearMap (Fin 2) ℂ ℂ) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun M hM => ?_
  · rintro M (rfl | rfl | rfl)
    · exact trace_eq_zero.1
    · exact trace_eq_zero.2.1
    · exact trace_eq_zero.2.2
  · have h : M 0 0 + M 1 1 = 0 := by
      rw [← trace_fin_two]
      exact hM
    rw [eq_smul_add M, h, zero_div, zero_smul, add_zero]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The three matrices are linearly independent. -/
theorem linearIndependent : LinearIndependent ℂ ![xZero, xPlus, xMinus] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have a := congrFun (congrFun hg 0) 0
  have b := congrFun (congrFun hg 0) 1
  have c := congrFun (congrFun hg 1) 0
  simp [xZero, xPlus, xMinus] at a b c
  intro i
  fin_cases i
  · change g 0 = 0
    linear_combination (-Complex.I / 2) * (b - c) + g 0 * Complex.I_sq
  · change g 1 = 0
    linear_combination a + (Complex.I / 2) * (b + c) + ((g 1 - g 2) / 2) * Complex.I_sq
  · change g 2 = 0
    linear_combination a - (Complex.I / 2) * (b + c) + ((g 2 - g 1) / 2) * Complex.I_sq

/-! ### The relations of `sl_2` -/

theorem lie_xZero_xPlus : ⁅xZero, xPlus⁆ = (2 : ℂ) • xPlus := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero, xPlus] <;> ring_nf <;> simp

theorem lie_xZero_xMinus : ⁅xZero, xMinus⁆ = (-2 : ℂ) • xMinus := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero, xMinus] <;> ring_nf <;> simp

theorem lie_xPlus_xMinus : ⁅xPlus, xMinus⁆ = xZero := by
  rw [LieRing.of_associative_ring_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero, xPlus, xMinus] <;> ring_nf

/-- The images of `X₀`, `X₊`, `X₋` in `U(gl_2)` satisfy the relations of `sl_2`. -/
theorem ι_relations :
    ι ℂ xZero * ι ℂ xPlus - ι ℂ xPlus * ι ℂ xZero = 2 • ι ℂ xPlus ∧
      ι ℂ xZero * ι ℂ xMinus - ι ℂ xMinus * ι ℂ xZero = -(2 • ι ℂ xMinus) ∧
      ι ℂ xPlus * ι ℂ xMinus - ι ℂ xMinus * ι ℂ xPlus = ι ℂ xZero := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, lie_xZero_xPlus, map_smul,
      ofNat_smul_eq_nsmul]
  · rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, lie_xZero_xMinus, map_smul,
      neg_smul, ofNat_smul_eq_nsmul]
  · rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, lie_xPlus_xMinus]

/-! ### The Casimir element is central -/

/-- In a ring with elements `h`, `e`, `f` that satisfy the relations of `sl_2`, the element
`h h + 2 (e f + f e)` commutes with `h`, `e` and `f`. -/
theorem commute_of_relations {A : Type*} [Ring A] (h e f : A) (h1 : h * e - e * h = 2 • e)
    (h2 : h * f - f * h = -(2 • f)) (h3 : e * f - f * e = h) :
    Commute h (h * h + 2 • (e * f + f * e)) ∧ Commute e (h * h + 2 • (e * f + f * e)) ∧
      Commute f (h * h + 2 • (e * f + f * e)) := by
  have r1 : h * e - e * h - 2 • e = 0 := by rw [h1, sub_self]
  have r2 : h * f - f * h + 2 • f = 0 := by rw [h2, neg_add_cancel]
  have r3 : e * f - f * e - h = 0 := by rw [h3, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · have key : h * (h * h + 2 • (e * f + f * e)) - (h * h + 2 • (e * f + f * e)) * h =
        2 • ((h * e - e * h - 2 • e) * f + e * (h * f - f * h + 2 • f) +
          (h * f - f * h + 2 • f) * e + f * (h * e - e * h - 2 • e)) := by noncomm_ring
    rw [r1, r2] at key
    exact (commute_iff_eq _ _).2 (sub_eq_zero.1 (key.trans (by simp)))
  · have key : e * (h * h + 2 • (e * f + f * e)) - (h * h + 2 • (e * f + f * e)) * e =
        -((h * e - e * h - 2 • e) * h + h * (h * e - e * h - 2 • e)) +
          2 • (e * (e * f - f * e - h) + (e * f - f * e - h) * e) := by noncomm_ring
    rw [r1, r3] at key
    exact (commute_iff_eq _ _).2 (sub_eq_zero.1 (key.trans (by simp)))
  · have key : f * (h * h + 2 • (e * f + f * e)) - (h * h + 2 • (e * f + f * e)) * f =
        -((h * f - f * h + 2 • f) * h + h * (h * f - f * h + 2 • f)) -
          2 • (f * (e * f - f * e - h) + (e * f - f * e - h) * f) := by noncomm_ring
    rw [r2, r3] at key
    exact (commute_iff_eq _ _).2 (sub_eq_zero.1 (key.trans (by simp)))

/-- Four times the Casimir element is `X₀ X₀ + 2 (X₊ X₋ + X₋ X₊)`. -/
theorem four_smul_casimir :
    (4 : ℂ) • casimir = ι ℂ xZero * ι ℂ xZero +
      2 • (ι ℂ xPlus * ι ℂ xMinus + ι ℂ xMinus * ι ℂ xPlus) := by
  have h4 : (4 : ℂ) * (1 / 4) = 1 := by norm_num
  have h2 : (4 : ℂ) * (1 / 2) = 2 := by norm_num
  rw [casimir, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h4, h2, one_smul, nsmul_add,
    ofNat_smul_eq_nsmul, ofNat_smul_eq_nsmul, add_assoc]
  rfl

/-- The Casimir element commutes with the image of every matrix of `gl_2`. -/
theorem ι_mul_casimir (x : Matrix (Fin 2) (Fin 2) ℂ) :
    ι ℂ x * casimir = casimir * ι ℂ x := by
  obtain ⟨h1, h2, h3⟩ := ι_relations
  obtain ⟨c0, c1, c2⟩ := commute_of_relations _ _ _ h1 h2 h3
  rw [← four_smul_casimir] at c0 c1 c2
  have hC : casimir = (1 / 4 : ℂ) • ((4 : ℂ) • casimir) := by rw [smul_smul]; norm_num
  have key : ∀ y : Matrix (Fin 2) (Fin 2) ℂ, Commute (ι ℂ y) ((4 : ℂ) • casimir) →
      Commute (ι ℂ y) casimir := fun y hy => by
    rw [hC]
    exact hy.smul_right _
  have hone : Commute (ι ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)) casimir := by
    have h : ∀ y : Matrix (Fin 2) (Fin 2) ℂ,
        Commute (ι ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ι ℂ y) := fun y => by
      rw [commute_iff_eq, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket,
        ← LieHom.map_lie, LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self,
        map_zero]
    rw [casimir]
    exact (((h _).mul_right (h _)).smul_right _).add_right (((h _).mul_right (h _)).smul_right _)
      |>.add_right (((h _).mul_right (h _)).smul_right _)
  rw [eq_smul_add x]
  simp only [map_add, map_smul]
  exact ((((key _ c0).smul_left _).add_left ((key _ c1).smul_left _)).add_left
    ((key _ c2).smul_left _)).add_left (hone.smul_left _)

/-- The Casimir element lies in the centre of `U(gl_2)`. -/
theorem casimir_mem_center :
    casimir ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  have h := algHom_mem_of_forall_ι (AlgHom.id ℂ _) (Subalgebra.centralizer ℂ {casimir})
    (fun x => by
      rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      exact (ι_mul_casimir x).symm) b
  rw [AlgHom.id_apply, Subalgebra.mem_centralizer_iff] at h
  exact (h casimir rfl).symm

/-! ### The standard basis -/

theorem xZero_eq : xZero = Complex.I • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) -
    Complex.I • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero]

theorem xPlus_eq : xPlus = (1 / 2 : ℂ) • ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) -
    Complex.I • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) -
    Complex.I • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xPlus]

theorem xMinus_eq : xMinus = (1 / 2 : ℂ) • ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) +
    Complex.I • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
    Complex.I • (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xMinus]

/-- The Casimir element in the standard basis `H = [[1, 0], [0, -1]]`, `E = [[0, 1], [0, 0]]`,
`F = [[0, 0], [1, 0]]` of `sl_2`: it is `(1/4) H H + (1/2) (E F + F E)`. -/
theorem casimir_eq_standard :
    casimir = (1 / 4 : ℂ) • (ι ℂ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) *
        ι ℂ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)) +
      (1 / 2 : ℂ) • (ι ℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
          ι ℂ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
        ι ℂ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
          ι ℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [casimir, xZero_eq, xPlus_eq, xMinus_eq]
  generalize (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = H
  generalize (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = E
  generalize (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = F
  simp only [map_add, map_sub, map_smul]
  generalize ι ℂ H = h
  generalize ι ℂ E = e
  generalize ι ℂ F = f
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add, smul_sub]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

/-! ### Values on representations -/

theorem xZero_mul_xZero : xZero * xZero = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xZero]

theorem xPlus_mul_xMinus : xPlus * xMinus = (1 / 2 : ℂ) • (1 + xZero) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xPlus, xMinus, xZero] <;> ring_nf <;> simp <;> norm_num

theorem xMinus_mul_xPlus : xMinus * xPlus = (1 / 2 : ℂ) • (1 - xZero) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xPlus, xMinus, xZero] <;> ring_nf <;> simp <;> norm_num

/-- On the defining representation `ℂ²` the Casimir element acts by the scalar `3/4`. -/
theorem lift_id_casimir :
    UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ _) casimir =
      (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [casimir, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul,
    lift_ι_apply, lift_ι_apply, lift_ι_apply, LieHom.id_apply, LieHom.id_apply, LieHom.id_apply,
    xZero_mul_xZero, xPlus_mul_xMinus, xMinus_mul_xPlus]
  module

/-- On the trivial representation the Casimir element acts by `0`. -/
theorem lift_zero_casimir :
    UniversalEnvelopingAlgebra.lift ℂ (0 : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ ℂ) casimir = 0 := by
  rw [casimir, map_add, map_add, map_smul, map_smul, map_smul, map_mul, map_mul, map_mul,
    lift_ι_apply, lift_ι_apply, lift_ι_apply]
  simp

/-- The Casimir element is not a scalar. -/
theorem casimir_ne_algebraMap (c : ℂ) :
    casimir ≠ algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) c := by
  intro h
  have h1 := lift_zero_casimir
  rw [h, AlgHom.commutes] at h1
  have h2 := lift_id_casimir
  rw [h, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] at h2
  have hc : c = 0 := by simpa using h1
  have h3 := congrFun (congrFun h2 0) 0
  rw [hc] at h3
  norm_num at h3

/-- The product `X₊ X₋` alone is not central: it does not commute with `X₊`. -/
theorem ι_xPlus_mul_ι_xMinus_not_mem_center :
    ι ℂ xPlus * ι ℂ xMinus ∉
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro h
  have h1 := congrArg
    (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ _))
    (Subalgebra.mem_center_iff.1 h (ι ℂ xPlus))
  simp only [map_mul, lift_ι_apply, LieHom.id_apply] at h1
  rw [xPlus_mul_xMinus] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp [xPlus, xZero, Matrix.mul_apply, Fin.sum_univ_two] at h2
  ring_nf at h2
  norm_num at h2

end CasimirSanity

end GLTwo

end LieAlgebra

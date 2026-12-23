import Canon.RepresentationTheory.QuantumGroup.TypeBSymmetriser
import Mathlib.Algebra.Lie.Classical

namespace LieAlgebra.Orthogonal

open Matrix

variable (k : Type*) [Field k]

section SoThree

/-- The coroot `h = diag(0; 2; -2)` of split `so_3` in the basis `u, v, v'` of Mathlib's `typeB`:
the coroot of the short simple root `ε_0`, which acts on `v` by `2`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soThreeH : Matrix (Unit ⊕ Fin 1 ⊕ Fin 1) (Unit ⊕ Fin 1 ⊕ Fin 1) k :=
  diagonal (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 2) (fun _ => -2)))

/-- The raising generator `e = 2 E_{v,u} - E_{u,v'}` of split `so_3` (root `ε_0`).

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soThreeE : Matrix (Unit ⊕ Fin 1 ⊕ Fin 1) (Unit ⊕ Fin 1 ⊕ Fin 1) k :=
  of fun a b =>
    if a = .inr (.inl 0) ∧ b = .inl () then 2
    else if a = .inl () ∧ b = .inr (.inr 0) then -1 else 0

/-- The lowering generator `f = E_{u,v} - 2 E_{v',u}` of split `so_3` (root `-ε_0`).

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soThreeF : Matrix (Unit ⊕ Fin 1 ⊕ Fin 1) (Unit ⊕ Fin 1 ⊕ Fin 1) k :=
  of fun a b =>
    if a = .inl () ∧ b = .inr (.inl 0) then 1
    else if a = .inr (.inr 0) ∧ b = .inl () then -2 else 0

/-- The matrices `h`, `e`, `f` lie in Mathlib's split `so_3`: each is skew-adjoint for `JB`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soThree_mem :
    soThreeH k ∈ typeB (Fin 1) k ∧ soThreeE k ∈ typeB (Fin 1) k ∧
      soThreeF k ∈ typeB (Fin 1) k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  refine ⟨?_, ?_, ?_⟩ <;> ext a b <;>
    rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [soThreeH, soThreeE, soThreeF, JB, JD, mul_apply, fromBlocks, one_apply,
      diagonal_apply, Fin.fin_one_eq_zero]

/-- The brackets of `h`, `e`, `f` as matrices: `[e, f] = h`, `[h, e] = 2 e`, `[h, f] = -2 f`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soThree_brackets :
    soThreeE k * soThreeF k - soThreeF k * soThreeE k = soThreeH k ∧
      soThreeH k * soThreeE k - soThreeE k * soThreeH k = (2 : k) • soThreeE k ∧
      soThreeH k * soThreeF k - soThreeF k * soThreeH k = -((2 : k) • soThreeF k) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a b <;>
    rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp [soThreeH, soThreeE, soThreeF, mul_apply, diagonal_apply, Fin.fin_one_eq_zero]

variable [CharZero k]

/-- The split `so_3`-matrix `x ∈ typeB (Fin 1) k` is `(x_{v,u}/2) e + x_{u,v} f + (x_{v,v}/2) h`:
skew-adjointness for `JB` forces every other entry.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soThree_eq_combination (x : Matrix (Unit ⊕ Fin 1 ⊕ Fin 1) (Unit ⊕ Fin 1 ⊕ Fin 1) k)
    (hx : x ∈ typeB (Fin 1) k) :
    x = (x (.inr (.inl 0)) (.inl ()) / 2) • soThreeE k + x (.inl ()) (.inr (.inl 0)) • soThreeF k +
      (x (.inr (.inl 0)) (.inr (.inl 0)) / 2) • soThreeH k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hx
  have e1 := congrFun (congrFun hx (.inl ())) (.inl ())
  have e2 := congrFun (congrFun hx (.inr (.inl 0))) (.inr (.inl 0))
  have e3 := congrFun (congrFun hx (.inr (.inr 0))) (.inr (.inr 0))
  have e4 := congrFun (congrFun hx (.inr (.inl 0))) (.inr (.inr 0))
  have e5 := congrFun (congrFun hx (.inl ())) (.inr (.inl 0))
  have e6 := congrFun (congrFun hx (.inr (.inr 0))) (.inl ())
  simp [JB, JD, mul_apply, Fintype.sum_sum_type, fromBlocks, one_apply] at e1 e2 e3 e4 e5 e6
  ext a b
  rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b <;>
    simp [soThreeH, soThreeE, soThreeF, Fin.fin_one_eq_zero] <;>
    first
    | linear_combination e1 / 4 | linear_combination e2 / 2 | linear_combination e3 / 2
    | linear_combination e4 | linear_combination e5 | linear_combination e6 / 2

end SoThree

section SoFive

/-- The coroots of split `so_5` in the basis `u; v_0, v_1; v_0', v_1'` of Mathlib's `typeB`:
`h_0 = diag(0; 1, -1; -1, 1)` for the long root `ε_0 - ε_1` and `h_1 = diag(0; 0, 2; 0, -2)` for the
short root `ε_1` (`α^∨ = 2α/(α, α)`).

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveH : Fin 2 → Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  ![single (.inr (.inl 0)) (.inr (.inl 0)) 1 - single (.inr (.inl 1)) (.inr (.inl 1)) 1 -
      single (.inr (.inr 0)) (.inr (.inr 0)) 1 + single (.inr (.inr 1)) (.inr (.inr 1)) 1,
    single (.inr (.inl 1)) (.inr (.inl 1)) 2 - single (.inr (.inr 1)) (.inr (.inr 1)) 2]

/-- The raising generators of split `so_5`: `e_0 = E_{v_0,v_1} - E_{v_1',v_0'}` (root `ε_0 - ε_1`)
and `e_1 = 2 E_{v_1,u} - E_{u,v_1'}` (root `ε_1`).

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveE : Fin 2 → Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  ![single (.inr (.inl 0)) (.inr (.inl 1)) 1 - single (.inr (.inr 1)) (.inr (.inr 0)) 1,
    single (.inr (.inl 1)) (.inl ()) 2 - single (.inl ()) (.inr (.inr 1)) 1]

/-- The lowering generators of split `so_5`: `f_0 = E_{v_1,v_0} - E_{v_0',v_1'}` (root
`ε_1 - ε_0`) and `f_1 = E_{u,v_1} - 2 E_{v_1',u}` (root `-ε_1`).

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveF : Fin 2 → Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  ![single (.inr (.inl 1)) (.inr (.inl 0)) 1 - single (.inr (.inr 0)) (.inr (.inr 1)) 1,
    single (.inl ()) (.inr (.inl 1)) 1 - single (.inr (.inr 1)) (.inl ()) 2]

/-- The root vector `2 E_{v_0,u} - E_{u,v_0'}` of split `so_5` for the short root `ε_0`; it is
`⁅e_0, e_1⁆`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveX : Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  single (.inr (.inl 0)) (.inl ()) 2 - single (.inl ()) (.inr (.inr 0)) 1

/-- The root vector `E_{v_0,v_1'} - E_{v_1,v_0'}` of split `so_5` for the long root `ε_0 + ε_1`;
it is the iterated bracket of `e_1` with `⁅e_0, e_1⁆`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1
(the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveX2 : Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  single (.inr (.inl 0)) (.inr (.inr 1)) 1 - single (.inr (.inl 1)) (.inr (.inr 0)) 1

/-- The root vector `2 E_{v_0',u} - E_{u,v_0}` of split `so_5` for the root `-ε_0`; it is
`⁅f_0, f_1⁆`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveY : Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  single (.inr (.inr 0)) (.inl ()) 2 - single (.inl ()) (.inr (.inl 0)) 1

/-- The root vector `E_{v_1',v_0} - E_{v_0',v_1}` of split `so_5` for the root `-ε_0 - ε_1`; it is
the iterated bracket of `f_1` with `⁅f_0, f_1⁆`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1
(the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
def soFiveY2 : Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k :=
  single (.inr (.inr 1)) (.inr (.inl 0)) 1 - single (.inr (.inr 0)) (.inr (.inl 1)) 1

/-- `⁅h_i, e_j⁆ = a_ij e_j` in split `so_5`, with `a = CartanMatrix.C 2`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_lie_h_e (i j : Fin 2) :
    soFiveH k i * soFiveE k j - soFiveE k j * soFiveH k i =
      ((CartanMatrix.C 2 i j : ℤ) : k) • soFiveE k j := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, soFiveE, CartanMatrix.C, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- `⁅h_i, f_j⁆ = -a_ij f_j` in split `so_5`, with `a = CartanMatrix.C 2`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_lie_h_f (i j : Fin 2) :
    soFiveH k i * soFiveF k j - soFiveF k j * soFiveH k i =
      -(((CartanMatrix.C 2 i j : ℤ) : k) • soFiveF k j) := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, soFiveF, CartanMatrix.C, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- `⁅e_i, f_j⁆ = δ_ij h_i` in split `so_5`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_lie_e_f (i j : Fin 2) :
    soFiveE k i * soFiveF k j - soFiveF k j * soFiveE k i =
      if i = j then soFiveH k i else 0 := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, soFiveE, soFiveF, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- The coroots of split `so_5` commute.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_lie_h_h (i j : Fin 2) :
    soFiveH k i * soFiveH k j - soFiveH k j * soFiveH k i = 0 := by
  fin_cases i <;> fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- The positive root vectors of split `so_5` from the raising generators: `⁅e_0, e_1⁆ = X`,
`⁅e_1, X⁆ = 2 X₂`, and the Serre relations `⁅e_0, X⁆ = 0`, `⁅e_1, X₂⁆ = 0`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_root_vectors :
    soFiveE k 0 * soFiveE k 1 - soFiveE k 1 * soFiveE k 0 = soFiveX k ∧
    soFiveE k 1 * soFiveX k - soFiveX k * soFiveE k 1 = (2 : k) • soFiveX2 k ∧
    soFiveE k 0 * soFiveX k - soFiveX k * soFiveE k 0 = 0 ∧
    soFiveE k 1 * soFiveX2 k - soFiveX2 k * soFiveE k 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveE, soFiveX, soFiveX2, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- The negative root vectors of split `so_5` from the lowering generators: `⁅f_0, f_1⁆ = Y`,
`⁅f_1, Y⁆ = 2 Y₂`, and the Serre relations `⁅f_0, Y⁆ = 0`, `⁅f_1, Y₂⁆ = 0`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_root_vectors_neg :
    soFiveF k 0 * soFiveF k 1 - soFiveF k 1 * soFiveF k 0 = soFiveY k ∧
    soFiveF k 1 * soFiveY k - soFiveY k * soFiveF k 1 = (2 : k) • soFiveY2 k ∧
    soFiveF k 0 * soFiveY k - soFiveY k * soFiveF k 0 = 0 ∧
    soFiveF k 1 * soFiveY2 k - soFiveY2 k * soFiveF k 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveF, soFiveY, soFiveY2, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- The coroots of split `so_5` lie in Mathlib's `typeB (Fin 2) k`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFiveH_mem (i : Fin 2) : soFiveH k i ∈ typeB (Fin 2) k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, JB, JD, mul_apply, Fintype.sum_sum_type, fromBlocks,
      one_apply, Matrix.single_apply, Fin.sum_univ_two]

/-- The raising generators of split `so_5` lie in Mathlib's `typeB (Fin 2) k`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFiveE_mem (i : Fin 2) : soFiveE k i ∈ typeB (Fin 2) k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveE, JB, JD, mul_apply, Fintype.sum_sum_type, fromBlocks,
      one_apply, Matrix.single_apply, Fin.sum_univ_two]

/-- The lowering generators of split `so_5` lie in Mathlib's `typeB (Fin 2) k`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFiveF_mem (i : Fin 2) : soFiveF k i ∈ typeB (Fin 2) k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveF, JB, JD, mul_apply, Fintype.sum_sum_type, fromBlocks,
      one_apply, Matrix.single_apply, Fin.sum_univ_two]

/-- The four further root vectors of split `so_5` lie in Mathlib's `typeB (Fin 2) k`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_root_mem :
    soFiveX k ∈ typeB (Fin 2) k ∧ soFiveX2 k ∈ typeB (Fin 2) k ∧
      soFiveY k ∈ typeB (Fin 2) k ∧ soFiveY2 k ∈ typeB (Fin 2) k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveX, soFiveX2, soFiveY, soFiveY2, JB, JD, mul_apply, Fintype.sum_sum_type,
      fromBlocks, one_apply, Matrix.single_apply, Fin.sum_univ_two]

variable [CharZero k]

/-- Every `x ∈ typeB (Fin 2) k` is a combination of the ten matrices `e_i, f_i, h_i, X, X₂, Y, Y₂`,
with coefficients read off its entries: skew-adjointness for `JB` forces the other entries.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464 (the matrices in Mathlib's `JB` basis are this library's).
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem soFive_eq_combination (x : Matrix (Unit ⊕ Fin 2 ⊕ Fin 2) (Unit ⊕ Fin 2 ⊕ Fin 2) k)
    (hx : x ∈ typeB (Fin 2) k) :
    x = x (.inr (.inl 0)) (.inr (.inl 1)) • soFiveE k 0 +
      (x (.inr (.inl 1)) (.inl ()) / 2) • soFiveE k 1 +
      x (.inr (.inl 1)) (.inr (.inl 0)) • soFiveF k 0 +
      x (.inl ()) (.inr (.inl 1)) • soFiveF k 1 +
      x (.inr (.inl 0)) (.inr (.inl 0)) • soFiveH k 0 +
      ((x (.inr (.inl 0)) (.inr (.inl 0)) + x (.inr (.inl 1)) (.inr (.inl 1))) / 2) • soFiveH k 1 +
      (x (.inr (.inl 0)) (.inl ()) / 2) • soFiveX k +
      x (.inr (.inl 0)) (.inr (.inr 1)) • soFiveX2 k +
      (-x (.inl ()) (.inr (.inl 0))) • soFiveY k +
      x (.inr (.inr 1)) (.inr (.inl 0)) • soFiveY2 k := by
  simp only [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hx
  have E (a b : Unit ⊕ Fin 2 ⊕ Fin 2) := congrFun (congrFun hx a) b
  ext a b
  have h := E b (Sum.map id Sum.swap a)
  fin_cases a <;> fin_cases b <;>
    simp [soFiveH, soFiveE, soFiveF, soFiveX, soFiveX2, soFiveY, soFiveY2, JB, JD, mul_apply,
      Fintype.sum_sum_type, fromBlocks, one_apply, Matrix.single_apply, Fin.sum_univ_two] at h ⊢
  all_goals first
    | linear_combination h | linear_combination -h | linear_combination h / 2
    | linear_combination -h / 2 | linear_combination h / 4 | linear_combination -h / 4
    | linear_combination 2 * h | linear_combination -2 * h

end SoFive

end LieAlgebra.Orthogonal

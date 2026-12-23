import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The cyclic order splits over a field with a root of the cubic polynomial

Over a field `E` that contains a root of `X³ + X² - 2X - 1`, and in which `14` is not `0`, the order
`CyclicOrder O` becomes the algebra of matrices with three rows and columns.
-/

open Polynomial TensorProduct

noncomputable section

namespace ComplementaryLemmas.CyclicCubic

section Split

variable {O : Type*} [CommRing O] {E : Type*} [Field E] [Algebra O E] (s : E)
  (hs : s ^ 3 + s ^ 2 - 2 * s - 1 = 0)

/-- The three roots of the cubic polynomial, from one of them. -/
def roots : Fin 3 → E := ![s, s ^ 2 - 2, (s ^ 2 - 2) ^ 2 - 2]

theorem matrixOf_ofCubic (x : CubicRing O) :
    CyclicOrder.matrixOf (evalAt s hs) (CyclicOrder.ofCubic x) =
      Matrix.diagonal
        ![evalAt s hs x, evalAt s hs (rotate x), evalAt s hs (rotate (rotate x))] := by
  rw [CyclicOrder.matrixOf, Matrix.diagonal_fin_three]
  simp only [CyclicOrder.ofCubic_a, CyclicOrder.ofCubic_b, CyclicOrder.ofCubic_c,
    map_zero, mul_zero]
  rfl

theorem matrixOf_ofCubic_theta :
    CyclicOrder.matrixOf (evalAt s hs) (CyclicOrder.ofCubic (theta O)) =
      Matrix.diagonal (roots s) := by
  rw [matrixOf_ofCubic, roots]
  simp only [rotate_theta, map_sub, map_pow, map_ofNat, evalAt_theta]

theorem sq_sub_two_ne (h7 : (7 : E) ≠ 0) {s : E} (hs : s ^ 3 + s ^ 2 - 2 * s - 1 = 0) :
    s ^ 2 - 2 ≠ s := fun h => h7 (by
  linear_combination (2 * s ^ 2 - s - 6) * h - (2 * s - 5) * hs)

theorem sq_sub_two_isRoot {s : E} (hs : s ^ 3 + s ^ 2 - 2 * s - 1 = 0) :
    (s ^ 2 - 2) ^ 3 + (s ^ 2 - 2) ^ 2 - 2 * (s ^ 2 - 2) - 1 = 0 := by
  linear_combination (s ^ 3 - s ^ 2 - 2 * s + 1) * hs

include hs in
theorem roots_injective (h7 : (7 : E) ≠ 0) : Function.Injective (roots s) := by
  have h1 := sq_sub_two_ne h7 hs
  have h2 := sq_sub_two_ne h7 (sq_sub_two_isRoot hs)
  have h3 := sq_sub_two_ne h7 (sq_sub_two_isRoot (sq_sub_two_isRoot hs))
  rw [show ((s ^ 2 - 2) ^ 2 - 2) ^ 2 - 2 = s by
    linear_combination (s ^ 5 - s ^ 4 - 5 * s ^ 3 + 4 * s ^ 2 + 5 * s - 2) * hs] at h3
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h.symm h1
  · exact absurd h h3
  · exact absurd h h1
  · rfl
  · exact absurd h.symm h2
  · exact absurd h.symm h3
  · exact absurd h h2
  · rfl

/-- The order becomes a matrix algebra over a field with a root of the cubic polynomial. -/
def splitHom : E ⊗[O] CyclicOrder O →ₐ[E] Matrix (Fin 3) (Fin 3) E :=
  Algebra.TensorProduct.lift (Algebra.ofId E _) (CyclicOrder.toMatrix (evalAt s hs))
    fun x _ => by rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left x _

theorem splitHom_tmul (c : E) (x : CyclicOrder O) :
    splitHom s hs (c ⊗ₜ x) = c • CyclicOrder.matrixOf (evalAt s hs) x := by
  rw [splitHom, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]
  rfl

theorem exists_splitHom_eq_diagonal (h7 : (7 : E) ≠ 0) (d : Fin 3 → E) :
    ∃ x, splitHom (O := O) s hs x = Matrix.diagonal d := by
  refine ⟨aeval (1 ⊗ₜ CyclicOrder.ofCubic (theta O)) (Lagrange.interpolate Finset.univ (roots s) d),
    ?_⟩
  rw [← aeval_algHom_apply, splitHom_tmul, one_smul, matrixOf_ofCubic_theta]
  change aeval (Matrix.diagonalAlgHom E (roots s)) _ = Matrix.diagonalAlgHom E d
  rw [aeval_algHom_apply]
  congr 1
  rw [aeval_pi_apply]
  funext i
  exact Lagrange.eval_interpolate_at_node d (roots_injective s hs h7).injOn (Finset.mem_univ i)

theorem matrixOf_uniformizer : CyclicOrder.matrixOf (evalAt s hs) (CyclicOrder.uniformizer O) =
    !![0, 1, 0; 0, 0, 1; 2, 0, 0] := by
  rw [CyclicOrder.matrixOf]
  simp only [CyclicOrder.uniformizer_a, CyclicOrder.uniformizer_b,
    CyclicOrder.uniformizer_c, map_zero, map_one, mul_zero, mul_one]

theorem splitHom_surjective (h2 : (2 : E) ≠ 0) (h7 : (7 : E) ≠ 0) :
    Function.Surjective (splitHom (O := O) s hs) := by
  intro M
  obtain ⟨a, ha⟩ := exists_splitHom_eq_diagonal (O := O) s hs h7 ![M 0 0, M 1 1, M 2 2]
  obtain ⟨b, hb⟩ := exists_splitHom_eq_diagonal (O := O) s hs h7 ![M 0 1, M 1 2, M 2 0 / 2]
  obtain ⟨c, hc⟩ := exists_splitHom_eq_diagonal (O := O) s hs h7 ![M 0 2, M 1 0 / 2, M 2 1 / 2]
  refine ⟨a + b * (1 ⊗ₜ CyclicOrder.uniformizer O) +
    c * ((1 ⊗ₜ CyclicOrder.uniformizer O) * (1 ⊗ₜ CyclicOrder.uniformizer O)), ?_⟩
  rw [map_add, map_add, map_mul, map_mul, map_mul, ha, hb, hc, splitHom_tmul, one_smul,
    matrixOf_uniformizer, Matrix.diagonal_fin_three, Matrix.diagonal_fin_three,
    Matrix.diagonal_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three, Matrix.mul_fin_three]
  conv_rhs => rw [M.eta_fin_three]
  simp only [Matrix.of_add_of, Matrix.cons_add_cons, Matrix.empty_add_empty, Matrix.cons_val]
  refine CyclicOrder.matrix_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring

theorem finrank_cubicRing [Nontrivial O] : Module.finrank O (CubicRing O) = 3 := by
  rw [(AdjoinRoot.powerBasis' monic_cubic).finrank, AdjoinRoot.powerBasis'_dim, natDegree_cubic]

theorem finrank_cyclicOrder [Nontrivial O] : Module.finrank O (CyclicOrder O) = 9 := by
  rw [((CyclicOrder.coeffs O).linearEquiv O).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    finrank_cubicRing]

theorem splitHom_bijective (h2 : (2 : E) ≠ 0) (h7 : (7 : E) ≠ 0) :
    Function.Bijective (splitHom (O := O) s hs) := by
  have : Nontrivial O := (algebraMap O E).domain_nontrivial
  refine ⟨?_, splitHom_surjective s hs h2 h7⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (splitHom (O := O) s hs).toLinearMap) ?_).2 (splitHom_surjective s hs h2 h7)
  rw [Module.finrank_baseChange, finrank_cyclicOrder, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin]

/-- The order is split by a field with a root of the cubic polynomial in which `14` is not `0`. -/
def splitEquiv (h2 : (2 : E) ≠ 0) (h7 : (7 : E) ≠ 0) :
    E ⊗[O] CyclicOrder O ≃ₐ[E] Matrix (Fin 3) (Fin 3) E :=
  AlgEquiv.ofBijective (splitHom s hs) (splitHom_bijective s hs h2 h7)

end Split
end ComplementaryLemmas.CyclicCubic

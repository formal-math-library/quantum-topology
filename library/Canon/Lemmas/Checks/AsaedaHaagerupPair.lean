/-
The two graphs of the Asaeda–Haagerup pair with their common odd vertices.
-/
import Canon.PrincipalGraph.AsaedaHaagerup
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Asaeda–Haagerup pair of graphs and its common labels

In the figure of Asaeda and Haagerup the vertices at odd distance from the base vertex have the
same labels `a`, `c`, `e`, `g`, `ã`, `c̃` in both graphs: they stand for the same bimodules, between
the two algebras of the subfactor.  Walks of length two between these vertices are counted by two
matrices, one from each graph.  One matrix describes a multiplication from the left and the other
one a multiplication from the right, so they have to commute.  They do, and therefore the two graphs
have the same numbers of closed walks at their base vertices, of every length.

## Main results

* `Checks.AsaedaHaagerup.commute_twoSteps`: the two matrices commute.
* `Checks.AsaedaHaagerup.closedWalks_eq`: the numbers of closed walks are equal.
-/

open PointedGraph

namespace Checks.AsaedaHaagerup

/-- The vertices `a`, `c`, `e`, `g`, `ã`, `c̃` of the first graph. -/
def odd : Fin 6 → Fin 15 := ![1, 3, 5, 12, 9, 7]

/-- The vertices `a`, `c`, `e`, `g`, `ã`, `c̃` of the second graph. -/
def oddDual : Fin 6 → Fin 12 := ![1, 3, 5, 7, 9, 11]

/-- The numbers of walks of length two between the vertices `a`, `c`, `e`, `g`, `ã`, `c̃` of the
first graph. -/
def twoSteps : Matrix (Fin 6) (Fin 6) ℕ :=
  (Matrix.of asaedaHaagerup.adj ^ 2).submatrix odd odd

/-- The numbers of walks of length two between the vertices `a`, `c`, `e`, `g`, `ã`, `c̃` of the
second graph. -/
def twoStepsDual : Matrix (Fin 6) (Fin 6) ℕ :=
  (Matrix.of asaedaHaagerupDual.adj ^ 2).submatrix oddDual oddDual

/-- **The pair is consistent.**  With the common labels of the odd vertices, the matrix of the walks
of length two in the first graph commutes with that of the second graph. -/
theorem commute_twoSteps : Commute twoSteps twoStepsDual := by
  unfold Commute SemiconjBy
  decide

/-- The powers of the two matrices have the same first row. -/
theorem twoSteps_pow_zero (k : ℕ) : (twoSteps ^ k) 0 = (twoStepsDual ^ k) 0 := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih =>
    have h0 : twoSteps 0 = twoStepsDual 0 := by decide
    ext j
    calc (twoSteps ^ (k + 1)) 0 j = (twoStepsDual * twoSteps ^ k) 0 j := by
          rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, h0]
      _ = (twoStepsDual ^ (k + 1)) 0 j := by
          rw [← (commute_twoSteps.pow_left k).eq, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ih]

section

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : Matrix n n ℕ} {R : Matrix m m ℕ} {b : n} {f : m → n} {i : m}

/-- Walks of odd length from the base vertex are counted on the odd vertices: `A` is the adjacency
matrix, `f` lists the odd vertices, the square of `A` preserves them and acts there as `R`, and the
base vertex `b` is joined to `f i` only. -/
theorem pow_odd_apply (h₀ : ∀ v, A b v = if v = f i then 1 else 0)
    (h₁ : ∀ j v, (A ^ 2) (f j) v = ∑ l, R j l * if v = f l then 1 else 0) (k : ℕ) (v : n) :
    (A ^ (2 * k + 1)) b v = ∑ l, (R ^ k) i l * if v = f l then 1 else 0 := by
  induction k generalizing v with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, pow_zero, h₀, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add, Matrix.mul_apply, pow_succ R]
    simp only [ih, Finset.sum_mul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, h₁]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    exact Finset.sum_comm

/-- Closed walks at the base vertex are counted on the odd vertices. -/
theorem pow_even_apply (h₀ : ∀ v, A b v = if v = f i then 1 else 0)
    (h₁ : ∀ j v, (A ^ 2) (f j) v = ∑ l, R j l * if v = f l then 1 else 0)
    (h₂ : ∀ l, A (f l) b = if l = i then 1 else 0) (k : ℕ) :
    (A ^ (2 * k + 2)) b b = (R ^ k) i i := by
  rw [pow_succ, Matrix.mul_apply]
  simp only [pow_odd_apply h₀ h₁, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [h₂]

end

/-- **Closed walks.**  There are equally many closed walks of every length at the two base
vertices. -/
theorem closedWalks_eq (k : ℕ) :
    (Matrix.of asaedaHaagerup.adj ^ k) asaedaHaagerup.base asaedaHaagerup.base =
      (Matrix.of asaedaHaagerupDual.adj ^ k) asaedaHaagerupDual.base asaedaHaagerupDual.base := by
  have h₀ : ∀ v, Matrix.of asaedaHaagerup.adj asaedaHaagerup.base v =
      if v = odd 0 then 1 else 0 := by decide
  have h₀' : ∀ v, Matrix.of asaedaHaagerupDual.adj asaedaHaagerupDual.base v =
      if v = oddDual 0 then 1 else 0 := by decide
  have h₁ : ∀ j v, (Matrix.of asaedaHaagerup.adj ^ 2) (odd j) v =
      ∑ l, twoSteps j l * if v = odd l then 1 else 0 := by decide
  have h₁' : ∀ j v, (Matrix.of asaedaHaagerupDual.adj ^ 2) (oddDual j) v =
      ∑ l, twoStepsDual j l * if v = oddDual l then 1 else 0 := by decide
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · obtain - | m := m
    · simp
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_even_apply h₀ h₁ (by decide),
        pow_even_apply h₀' h₁' (by decide), twoSteps_pow_zero]
  · rw [pow_odd_apply h₀ h₁, pow_odd_apply h₀' h₁', Finset.sum_eq_zero, Finset.sum_eq_zero]
    · exact fun l _ => by rw [if_neg (by revert l; decide), mul_zero]
    · exact fun l _ => by rw [if_neg (by revert l; decide), mul_zero]

end Checks.AsaedaHaagerup

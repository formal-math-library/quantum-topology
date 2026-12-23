import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionAlgebra
import Canon.QuantumGroup.QuantumQuiver.BigCell

/-!
# The corner of the reflection equation algebra that is central up to powers of `q`

In every solution of the reflection equation of the R-matrix of `gl_N` the lower right entry
commutes with all entries up to a power of `q ^ 2`. So the big cell `B₊ B₋`, on which the lower
right corner minors do not vanish, is the one whose corner entry can be inverted in the reflection
equation algebra.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

namespace Checks.ReflectionCorner

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- The product of the R-matrix and a matrix, row by row. -/
theorem rMat_mul_apply {m : Type*} (M : Matrix (Fin N × Fin N) m B) (a b : Fin N) (y : m) :
    ((rMat q N : Matrix _ _ B) * M) (a, b) y = (if a = b then (q : k) else 1) • M (a, b) y +
      if b < a then ((q : k) - ↑q⁻¹) • M (b, a) y else 0 := by
  have h : ∀ c d : Fin N, (rMat q N : Matrix _ _ B) (a, b) (c, d) =
      (if c = a then if d = b then algebraMap k B (if a = b then (q : k) else 1) else 0 else 0) +
        if c = b then if d = a then if b < a then algebraMap k B ((q : k) - ↑q⁻¹) else 0 else 0
          else 0 := fun c d => by
    simp only [rMat, Matrix.map_apply, glRMatrix, Matrix.of_apply, map_add,
      apply_ite (algebraMap k B), map_zero, Prod.mk.injEq]
    congr 1
    · by_cases h1 : c = a <;> by_cases h2 : d = b <;> simp [h1, h2]
    · by_cases h1 : c = b
      · subst h1
        by_cases h2 : d = a <;> by_cases h3 : c < a <;> simp [h2, h3]
      · simp [h1, Ne.symm h1]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.mem_univ, if_true, Finset.sum_const_zero, Algebra.smul_def]

/-- The product of a matrix and the R-matrix, column by column. -/
theorem mul_rMat_apply {m : Type*} (M : Matrix m (Fin N × Fin N) B) (x : m) (c d : Fin N) :
    (M * (rMat q N : Matrix _ _ B)) x (c, d) = (if c = d then (q : k) else 1) • M x (c, d) +
      if c < d then ((q : k) - ↑q⁻¹) • M x (d, c) else 0 := by
  have h : ∀ a b : Fin N, (rMat q N : Matrix _ _ B) (a, b) (c, d) =
      (if c = a then if d = b then algebraMap k B (if c = d then (q : k) else 1) else 0 else 0) +
        if d = a then if c = b then if c < d then algebraMap k B ((q : k) - ↑q⁻¹) else 0 else 0
          else 0 := fun a b => by
    simp only [rMat, Matrix.map_apply, glRMatrix, Matrix.of_apply, map_add,
      apply_ite (algebraMap k B), map_zero, Prod.mk.injEq]
    congr 1
    · by_cases h1 : c = a <;> by_cases h2 : d = b <;> simp [h1, h2]
    · by_cases h1 : d = a
      · subst h1
        by_cases h2 : c = b
        · subst h2
          simp
        · simp [h2, Ne.symm h2]
      · simp [h1]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_irrel, Finset.mem_univ, if_true, Finset.sum_const_zero, Algebra.smul_def,
    Algebra.commutes]

/-- The product of the flipped R-matrix and a matrix, row by row. -/
theorem rMat21_mul_apply {m : Type*} (M : Matrix (Fin N × Fin N) m B) (a b : Fin N) (y : m) :
    ((rMat21 q N : Matrix _ _ B) * M) (a, b) y = (if a = b then (q : k) else 1) • M (a, b) y +
      if a < b then ((q : k) - ↑q⁻¹) • M (b, a) y else 0 := by
  have h : ((rMat21 q N : Matrix _ _ B) * M) (a, b) y =
      ((rMat q N : Matrix _ _ B) * M.submatrix Prod.swap id) (b, a) y := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => rfl
  rw [h, rMat_mul_apply]
  simp only [eq_comm (a := b), Matrix.submatrix_apply, Prod.swap_prod_mk, id]

/-- The entries of `A₁ R A₂`. -/
theorem legOne_mul_rMat_mul_legTwo (A : Matrix (Fin N) (Fin N) B) (a b j l : Fin N) :
    (legOne A N * (rMat q N * legTwo N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) B)
        (a, b) (j, l) =
      (if j = b then (q : k) else 1) • (A a j * A b l) +
        if b = j then ∑ c, (if b < c then ((q : k) - ↑q⁻¹) • (A a c * A c l) else 0) else 0 := by
  have h : (legOne A N * (rMat q N * legTwo N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) B)
      (a, b) (j, l) = ∑ c, A a c *
        (rMat q N * legTwo N A : Matrix (Fin N × Fin N) (Fin N × Fin N) B) (c, b) (j, l) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro d _ hd
      simp [Matrix.one_apply_ne hd.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h]
  simp only [rMat_mul_apply, mul_add, Finset.sum_add_distrib, mul_smul_comm, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hd
      simp [Matrix.one_apply_ne hd]
    · exact fun h => absurd (Finset.mem_univ _) h
  · split_ifs with hb
    · subst hb
      simp
    · refine Finset.sum_eq_zero fun c _ => ?_
      simp [Matrix.one_apply_ne hb]

/-- The entries of `A₂ R₂₁ A₁`. -/
theorem legTwo_mul_rMat21_mul_legOne (A : Matrix (Fin N) (Fin N) B) (a b c d : Fin N) :
    (legTwo N A * (rMat21 q N * legOne A N) : Matrix (Fin N × Fin N) (Fin N × Fin N) B)
        (a, b) (c, d) =
      (if a = d then (q : k) else 1) • (A b d * A a c) +
        if a = d then ∑ e, (if a < e then ((q : k) - ↑q⁻¹) • (A b e * A e c) else 0) else 0 := by
  have h : (legTwo N A * (rMat21 q N * legOne A N) : Matrix (Fin N × Fin N) (Fin N × Fin N) B)
      (a, b) (c, d) = ∑ e, A b e *
        (rMat21 q N * legOne A N : Matrix (Fin N × Fin N) (Fin N × Fin N) B) (a, e) (c, d) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp
    · intro e _ he
      simp [Matrix.one_apply_ne he.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [h]
  simp only [rMat21_mul_apply, mul_add, Finset.sum_add_distrib, mul_smul_comm, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ he
      simp [Matrix.one_apply_ne he]
    · exact fun h => absurd (Finset.mem_univ _) h
  · split_ifs with hb
    · subst hb
      simp
    · refine Finset.sum_eq_zero fun c _ => ?_
      simp [Matrix.one_apply_ne hb]

/-- In every solution of the reflection equation of the R-matrix of `gl_N` the lower right entry
commutes with every entry up to a power of `q ^ 2`: exactly with those outside its row and its
column, and up to `q ^ 2` with the others. -/
theorem last_commutes {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) B} (h : IsReflection q A) :
    (∀ i j, i ≠ Fin.last N → j ≠ Fin.last N →
        A (Fin.last N) (Fin.last N) * A i j = A i j * A (Fin.last N) (Fin.last N)) ∧
      (∀ i, i ≠ Fin.last N → A (Fin.last N) (Fin.last N) * A i (Fin.last N) =
        (q : k) ^ 2 • (A i (Fin.last N) * A (Fin.last N) (Fin.last N))) ∧
      ∀ j, j ≠ Fin.last N → A (Fin.last N) j * A (Fin.last N) (Fin.last N) =
        (q : k) ^ 2 • (A (Fin.last N) (Fin.last N) * A (Fin.last N) j) := by
  have key := fun i j => congrFun (congrFun h (i, Fin.last N)) (j, Fin.last N)
  simp only [mul_assoc, rMat21_mul_apply, mul_rMat_apply, legOne_mul_rMat_mul_legTwo,
    legTwo_mul_rMat21_mul_legOne] at key
  have h0 : ∀ c : Fin (N + 1), ¬ Fin.last N < c := fun c => not_lt.2 (Fin.le_last c)
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  refine ⟨fun i j hi hj => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · have h1 := key i j
    simp only [hi, hj, hj.symm, Fin.lt_last_iff_ne_last.2 hi, Fin.lt_last_iff_ne_last.2 hj, if_true,
      if_false, one_smul, add_zero, eq_comm (a := j)] at h1
    exact (add_right_cancel h1).symm
  · have h1 := key i (Fin.last N)
    simp only [hi, hi.symm, h0, Fin.lt_last_iff_ne_last.2 hi, if_true, if_false, one_smul, add_zero,
      Finset.sum_const_zero, sub_smul] at h1
    have h2 : (q : k) • (A i (Fin.last N) * A (Fin.last N) (Fin.last N)) =
        (↑q⁻¹ : k) • (A (Fin.last N) (Fin.last N) * A i (Fin.last N)) := by
      rw [← sub_eq_zero] at h1 ⊢
      rw [← h1]
      abel
    rw [pow_two, mul_smul, h2, smul_smul, hq, one_smul]
  · have h1 := key (Fin.last N) j
    simp only [hj, hj.symm, h0, Fin.lt_last_iff_ne_last.2 hj, if_true, if_false, one_smul, add_zero,
      Finset.sum_const_zero, sub_smul] at h1
    have h2 : (q : k) • (A (Fin.last N) (Fin.last N) * A (Fin.last N) j) =
        (↑q⁻¹ : k) • (A (Fin.last N) j * A (Fin.last N) (Fin.last N)) := by
      rw [← sub_eq_zero] at h1 ⊢
      rw [← neg_eq_zero, ← h1]
      abel
    rw [pow_two, mul_smul, h2, smul_smul, hq, one_smul]

end Checks.ReflectionCorner

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# The projection onto the nonpositive directions of a symmetric matrix

For a symmetric matrix `H` and a rank `r`, a negative projection is an orthogonal projection of
rank `r` which commutes with `H`, such that `H` is nonpositive on its range and nonnegative on its
kernel.  The pairs of a matrix and a negative projection form a closed set with compact fibres, so
where the projection is unique it is continuous, and a condition open in the projection is open in
the matrix.  It is unique as soon as one of the two inequalities is strict: at a nondegenerate
matrix for its index, and at a degenerate one for the index and for the index with the nullity.

## Main definitions

* `CobordismGeneral.IsNegativeProjection H r P`.
* `CobordismGeneral.IsPositiveOff H P`, `IsNegativeOn H P`: the strict inequalities.

## Main results

* `CobordismGeneral.IsNegativeProjection.eq_of_isPositiveOff`, `eq_of_isNegativeOn`: uniqueness.
* `CobordismGeneral.exists_isNegativeProjection`: existence from the eigenvalues.
* `CobordismGeneral.eventually_forall_isNegativeProjection`: open conditions stay open.
* `CobordismGeneral.continuousAt_negativeProjection`: continuity.
-/

open Matrix Filter Set
open scoped Topology

noncomputable section

namespace CobordismGeneral

variable {ι : Type*} [Fintype ι] {H P Q : Matrix ι ι ℝ} {r : ℕ}

/-- An orthogonal projection of rank `r` commuting with `H`, with `H` nonpositive on the range and
nonnegative on the kernel. -/
structure IsNegativeProjection (H : Matrix ι ι ℝ) (r : ℕ) (P : Matrix ι ι ℝ) : Prop where
  /-- The projection is orthogonal. -/
  transpose_eq : Pᵀ = P
  /-- It is idempotent. -/
  mul_self : P * P = P
  /-- It commutes with the matrix. -/
  commute : H * P = P * H
  /-- Its rank, read as its trace. -/
  trace_eq : P.trace = r
  /-- The matrix is nonpositive on the range. -/
  nonpos : ∀ v, (P *ᵥ v) ⬝ᵥ H *ᵥ (P *ᵥ v) ≤ 0
  /-- The matrix is nonnegative on the kernel. -/
  nonneg : ∀ v, 0 ≤ (v - P *ᵥ v) ⬝ᵥ H *ᵥ (v - P *ᵥ v)

/-- The matrix is positive on the nonzero vectors killed by the projection. -/
def IsPositiveOff (H P : Matrix ι ι ℝ) : Prop :=
  ∀ v, P *ᵥ v = 0 → v ≠ 0 → 0 < v ⬝ᵥ H *ᵥ v

/-- The matrix is negative on the nonzero vectors fixed by the projection. -/
def IsNegativeOn (H P : Matrix ι ι ℝ) : Prop :=
  ∀ v, P *ᵥ v = v → v ≠ 0 → v ⬝ᵥ H *ᵥ v < 0

/-- The trace of a congruent matrix is the sum of the form on the columns. -/
theorem trace_transpose_mul_mul (H B : Matrix ι ι ℝ) :
    (Bᵀ * H * B).trace = ∑ j, B.col j ⬝ᵥ H *ᵥ B.col j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, dotProduct, mulVec]

/-- A symmetric idempotent matrix of trace zero is zero. -/
theorem eq_zero_of_trace_eq_zero {E : Matrix ι ι ℝ} (hE : Eᵀ = E) (hE' : E * E = E)
    (h : E.trace = 0) : E = 0 := by
  rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_eq_transpose_of_trivial, hE, hE', h]

namespace IsNegativeProjection

variable (hP : IsNegativeProjection H r P)
include hP

/-- The projection moves across the inner product. -/
theorem dotProduct_comm_mulVec (x y : ι → ℝ) : P *ᵥ x ⬝ᵥ y = x ⬝ᵥ P *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP.transpose_eq]

/-- The projection is a star projection in Mathlib's sense; the further conditions are on the rank
and on the signs of the matrix. -/
theorem isStarProjection : IsStarProjection P :=
  ⟨hP.mul_self, (conjTranspose_eq_transpose_of_trivial P).trans hP.transpose_eq⟩

/-- A vector fixed by the projection is not positive. -/
theorem nonpos_of_eq {v : ι → ℝ} (hv : P *ᵥ v = v) : v ⬝ᵥ H *ᵥ v ≤ 0 := by
  simpa [hv] using hP.nonpos v

/-- A vector killed by the projection is not negative. -/
theorem nonneg_of_eq_zero {v : ι → ℝ} (hv : P *ᵥ v = 0) : 0 ≤ v ⬝ᵥ H *ᵥ v := by
  simpa [hv] using hP.nonneg v

/-- The range of a projection on which the matrix is nonpositive lies in that of one off which it
is positive. -/
theorem mul_eq_of_isPositiveOff {s : ℕ} (hQ : IsNegativeProjection H s Q)
    (hpos : IsPositiveOff H P) : P * Q = Q := by
  classical
  set B := Q - P * Q with hB
  have hPB : P * B = 0 := by rw [hB, Matrix.mul_sub, ← Matrix.mul_assoc, hP.mul_self, sub_self]
  set C := Q - Q * P with hC
  have hQC : Q * C = C := by rw [hC, Matrix.mul_sub, ← Matrix.mul_assoc, hQ.mul_self]
  have hBt : Bᵀ = C := by
    rw [hB, hC, transpose_sub, transpose_mul, hP.transpose_eq, hQ.transpose_eq]
  have hCt : Cᵀ = B := by rw [← hBt, transpose_transpose]
  have hHB : H * B = B * H := by
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, hQ.commute, ← Matrix.mul_assoc, hP.commute,
      Matrix.mul_assoc, hQ.commute, Matrix.mul_assoc]
  -- the two traces agree
  have hTr : (Bᵀ * H * B).trace = (Cᵀ * H * C).trace := by
    rw [hBt, hCt, Matrix.mul_assoc, hHB, ← Matrix.mul_assoc, trace_mul_comm (C * B) H,
      ← hHB, Matrix.mul_assoc H B C]
    have hHC : H * C = C * H := by
      rw [hC, Matrix.mul_sub, Matrix.sub_mul, hQ.commute, ← Matrix.mul_assoc, hQ.commute,
        Matrix.mul_assoc, hP.commute, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H C B, hHC, trace_mul_comm (C * H) B, ← Matrix.mul_assoc,
      trace_mul_comm (B * C) H]
  have hle : (Cᵀ * H * C).trace ≤ 0 := by
    rw [trace_transpose_mul_mul]
    refine Finset.sum_nonpos fun j _ ↦ hQ.nonpos_of_eq ?_
    rw [← mulVec_single_one, mulVec_mulVec, hQC]
  have hcol : ∀ j, P *ᵥ B.col j = 0 := fun j ↦ by
    rw [← mulVec_single_one, mulVec_mulVec, hPB, zero_mulVec]
  rw [← hTr, trace_transpose_mul_mul] at hle
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hP.nonneg_of_eq_zero (hcol j)).1
    (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hP.nonneg_of_eq_zero (hcol j)))
  have : B = 0 := by
    ext i j
    by_contra hne
    have hc : B.col j ≠ 0 := fun e ↦ hne (congrFun e i)
    exact (hpos _ (hcol j) hc).ne' (hzero j (Finset.mem_univ j))
  rw [hB, sub_eq_zero] at this
  exact this.symm

/-- Where the matrix is positive off one negative projection the difference from another is an
orthogonal projection. -/
theorem transpose_and_mul_self_sub {s : ℕ} (hQ : IsNegativeProjection H s Q)
    (hpos : IsPositiveOff H P) : (P - Q)ᵀ = P - Q ∧ (P - Q) * (P - Q) = P - Q := by
  have h := hP.mul_eq_of_isPositiveOff hQ hpos
  have h' : Q * P = Q := by
    simpa [transpose_mul, hP.transpose_eq, hQ.transpose_eq] using congrArg transpose h
  refine ⟨by rw [transpose_sub, hP.transpose_eq, hQ.transpose_eq], ?_⟩
  simp only [Matrix.mul_sub, Matrix.sub_mul, hP.mul_self, hQ.mul_self, h, h']; abel

/-- Where the matrix is positive off one negative projection there is no other of the rank. -/
theorem eq_of_isPositiveOff (hQ : IsNegativeProjection H r Q) (hpos : IsPositiveOff H P) :
    Q = P := by
  obtain ⟨hEt, hE⟩ := hP.transpose_and_mul_self_sub hQ hpos
  have := eq_zero_of_trace_eq_zero (E := P - Q) hEt hE
    (by rw [trace_sub, hP.trace_eq, hQ.trace_eq, sub_self])
  exact (sub_eq_zero.1 this).symm

/-- The entries of an orthogonal projection are at most one in absolute value. -/
theorem abs_apply_le_one (i j : ι) : |P i j| ≤ 1 := by
  have h : P i i = ∑ k, P i k * P i k := by
    conv_lhs => rw [← hP.mul_self]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg (P i k * ·) (congrFun (congrFun hP.transpose_eq i) k)
  have hii : P i i * P i i ≤ P i i := h ▸ Finset.single_le_sum
    (fun k _ ↦ mul_self_nonneg (P i k)) (Finset.mem_univ i)
  have hij : P i j * P i j ≤ P i i := h ▸ Finset.single_le_sum
    (fun k _ ↦ mul_self_nonneg (P i k)) (Finset.mem_univ j)
  have hone : P i i ≤ 1 := by nlinarith
  rw [← one_pow 2] at hone
  exact abs_le_one_iff_mul_self_le_one.2 (hij.trans (by simpa using hone))

/-- The rank of a projection is at most the number of coordinates. -/
theorem rank_le_card : r ≤ Fintype.card ι := by
  have : (r : ℝ) ≤ Fintype.card ι := by
    rw [← hP.trace_eq]
    exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hP.abs_apply_le_one i i)).trans_eq
      (by simp)
  exact_mod_cast this

/-- The complement is a negative projection of the opposite matrix. -/
theorem compl [DecidableEq ι] : IsNegativeProjection (-H) (Fintype.card ι - r) (1 - P) where
  transpose_eq := by rw [transpose_sub, transpose_one, hP.transpose_eq]
  mul_self := by simp [Matrix.mul_sub, Matrix.sub_mul, hP.mul_self]
  commute := by simp [Matrix.mul_sub, Matrix.sub_mul, hP.commute]
  trace_eq := by
    have hle : r ≤ Fintype.card ι := hP.rank_le_card
    rw [trace_sub, trace_one, hP.trace_eq, Nat.cast_sub hle]
  nonpos v := by
    rw [sub_mulVec, one_mulVec, neg_mulVec, dotProduct_neg]
    linarith [hP.nonneg v]
  nonneg v := by
    rw [sub_mulVec, one_mulVec, sub_sub_cancel, neg_mulVec, dotProduct_neg]
    linarith [hP.nonpos v]

/-- Where the matrix is negative on one negative projection there is no other of the rank. -/
theorem eq_of_isNegativeOn (hQ : IsNegativeProjection H r Q) (hneg : IsNegativeOn H P) :
    Q = P := by
  classical
  refine sub_right_injective (hP.compl.eq_of_isPositiveOff hQ.compl fun v hv hv0 ↦ ?_)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
  rw [neg_mulVec, dotProduct_neg]
  exact neg_pos.2 (hneg v hv.symm hv0)

/-- The rank of a projection off which the matrix is positive is at least that of each. -/
theorem rank_le_of_isPositiveOff {s : ℕ} (hQ : IsNegativeProjection H s Q)
    (hpos : IsPositiveOff H P) : s ≤ r := by
  obtain ⟨hEt, hE⟩ := hP.transpose_and_mul_self_sub hQ hpos
  have hnn : 0 ≤ (P - Q).trace := by
    have he : ((P - Q)ᵀ * (P - Q)).trace = (P - Q).trace := by rw [hEt, hE]
    rw [← he]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  rw [trace_sub, hP.trace_eq, hQ.trace_eq, sub_nonneg] at hnn
  exact_mod_cast hnn

/-- The rank of a projection on which the matrix is negative is at most that of each. -/
theorem rank_le_of_isNegativeOn {s : ℕ} (hQ : IsNegativeProjection H s Q)
    (hneg : IsNegativeOn H P) : r ≤ s := by
  classical
  have := hP.compl.rank_le_of_isPositiveOff hQ.compl fun v hv hv0 ↦ by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    rw [neg_mulVec, dotProduct_neg]
    exact neg_pos.2 (hneg v hv.symm hv0)
  have := hP.rank_le_card
  omega

omit hP in
/-- A nonzero vector on which the matrix is not positive has a nonzero projection. -/
theorem mulVec_ne_zero (hpos : IsPositiveOff H P) {v : ι → ℝ} (hv : v ≠ 0)
    (hneg : v ⬝ᵥ H *ᵥ v ≤ 0) : P *ᵥ v ≠ 0 :=
  fun h ↦ (hpos v h hv).not_ge hneg

end IsNegativeProjection

/-- **Existence.** A set of eigenvalues of a symmetric matrix which are nonpositive, with the
others nonnegative, gives a negative projection of its cardinality, strict where they are. -/
theorem exists_isNegativeProjection [DecidableEq ι] (hH : H.IsHermitian) (s : Finset ι)
    (hin : ∀ i ∈ s, hH.eigenvalues i ≤ 0) (hout : ∀ i ∉ s, 0 ≤ hH.eigenvalues i) :
    ∃ P, IsNegativeProjection H s.card P ∧
      ((∀ i ∉ s, 0 < hH.eigenvalues i) → IsPositiveOff H P) ∧
        ((∀ i ∈ s, hH.eigenvalues i < 0) → IsNegativeOn H P) := by
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    simpa [hU, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hUU
  have hspec : H = U * diagonal hH.eigenvalues * Uᵀ := by
    simpa [hU, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  set c : ι → ℝ := fun i ↦ if i ∈ s then 1 else 0 with hc
  set P := U * diagonal c * Uᵀ with hPdef
  have hconj : ∀ a b : ι → ℝ, (U * diagonal a * Uᵀ) * (U * diagonal b * Uᵀ) =
      U * diagonal (fun i ↦ a i * b i) * Uᵀ := fun a b ↦ by
    calc _ = U * diagonal a * (Uᵀ * U) * diagonal b * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  have hform : ∀ v, v ⬝ᵥ H *ᵥ v = ∑ i, hH.eigenvalues i * (Uᵀ *ᵥ v) i ^ 2 := fun v ↦ by
    conv_lhs => rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hUP : ∀ v i, (Uᵀ *ᵥ (P *ᵥ v)) i = c i * (Uᵀ *ᵥ v) i := fun v i ↦ by
    rw [mulVec_mulVec, hPdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      ← mulVec_mulVec, mulVec_diagonal]
  have hne : ∀ v, v ≠ 0 → ∃ i, (Uᵀ *ᵥ v) i ≠ 0 := fun v hv ↦ by
    by_contra h
    push Not at h
    exact hv (by rw [← one_mulVec v, ← hUU', ← mulVec_mulVec, funext h]; exact mulVec_zero _)
  refine ⟨P, ⟨?_, ?_, ?_, ?_, fun v ↦ ?_, fun v ↦ ?_⟩, fun hpos v hv hv0 ↦ ?_,
    fun hneg v hv hv0 ↦ ?_⟩
  · simp [hPdef, transpose_mul, Matrix.mul_assoc]
  · rw [hPdef, hconj]
    congr 3
    funext i
    by_cases h : i ∈ s <;> simp [hc, h]
  · rw [hPdef]
    conv_lhs => rw [hspec, hconj]
    conv_rhs => rw [hspec, hconj]
    simp only [mul_comm]
  · rw [hPdef, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, trace_diagonal]
    simp [hc]
  · rw [hform]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [hUP]
    by_cases h : i ∈ s
    · exact mul_nonpos_of_nonpos_of_nonneg (hin i h) (sq_nonneg _)
    · simp [hc, h]
  · rw [hform]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mulVec_sub, Pi.sub_apply, hUP]
    by_cases h : i ∈ s
    · simp [hc, h]
    · exact mul_nonneg (hout i h) (sq_nonneg _)
  · obtain ⟨i, hi⟩ := hne v hv0
    have hzero : ∀ j ∈ s, (Uᵀ *ᵥ v) j = 0 := fun j hj ↦ by
      simpa [hc, hj, hv] using (hUP v j).symm
    rw [hform]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, mul_pos
      (hpos i fun h ↦ hi (hzero i h)) (by positivity)⟩
    by_cases h : j ∈ s
    · simp [hzero j h]
    · exact mul_nonneg (hpos j h).le (sq_nonneg _)
  · obtain ⟨i, hi⟩ := hne v hv0
    have hzero : ∀ j ∉ s, (Uᵀ *ᵥ v) j = 0 := fun j hj ↦ by
      simpa [hc, hj, hv] using hUP v j
    rw [hform, ← neg_pos, ← Finset.sum_neg_distrib]
    refine Finset.sum_pos' (fun j _ ↦ neg_nonneg.2 ?_) ⟨i, Finset.mem_univ _, neg_pos.2
      (mul_neg_of_neg_of_pos (hneg i (by_contra fun h ↦ hi (hzero i h))) (by positivity))⟩
    by_cases h : j ∈ s
    · exact mul_nonpos_of_nonpos_of_nonneg (hneg j h).le (sq_nonneg _)
    · simp [hzero j h]

/-- Each symmetric matrix has a negative projection on which it is negative. -/
theorem exists_isNegativeOn [DecidableEq ι] (hH : H.IsHermitian) :
    ∃ r P, IsNegativeProjection H r P ∧ IsNegativeOn H P := by
  obtain ⟨P, hP, -, hneg⟩ := exists_isNegativeProjection hH
    (Finset.univ.filter fun i ↦ hH.eigenvalues i < 0) (fun i hi ↦ (Finset.mem_filter.1 hi).2.le)
    fun i hi ↦ not_lt.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  exact ⟨_, P, hP, hneg fun i hi ↦ (Finset.mem_filter.1 hi).2⟩

/-- Each symmetric matrix has a negative projection off which it is positive. -/
theorem exists_isPositiveOff [DecidableEq ι] (hH : H.IsHermitian) :
    ∃ r P, IsNegativeProjection H r P ∧ IsPositiveOff H P := by
  obtain ⟨P, hP, hpos, -⟩ := exists_isNegativeProjection hH
    (Finset.univ.filter fun i ↦ hH.eigenvalues i ≤ 0) (fun i hi ↦ (Finset.mem_filter.1 hi).2)
    fun i hi ↦ (not_le.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)).le
  exact ⟨_, P, hP, hpos fun i hi ↦
    not_le.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)⟩

/-- Negative projections form a closed set of pairs. -/
theorem isClosed_isNegativeProjection (r : ℕ) :
    IsClosed {z : Matrix ι ι ℝ × Matrix ι ι ℝ | IsNegativeProjection z.1 r z.2} := by
  have h : {z : Matrix ι ι ℝ × Matrix ι ι ℝ | IsNegativeProjection z.1 r z.2} =
      (({z | z.2ᵀ = z.2} ∩ {z | z.2 * z.2 = z.2}) ∩
        ({z | z.1 * z.2 = z.2 * z.1} ∩ {z | z.2.trace = (r : ℝ)})) ∩
      ((⋂ v : ι → ℝ, {z | (z.2 *ᵥ v) ⬝ᵥ z.1 *ᵥ (z.2 *ᵥ v) ≤ 0}) ∩
        ⋂ v : ι → ℝ, {z | 0 ≤ (v - z.2 *ᵥ v) ⬝ᵥ z.1 *ᵥ (v - z.2 *ᵥ v)}) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h ↦ ⟨⟨⟨h.1, h.2⟩, h.3, h.4⟩, h.5, h.6⟩, fun h ↦
      ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩⟩
  rw [h]
  refine ((IsClosed.inter ?_ ?_).inter (IsClosed.inter ?_ ?_)).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_eq continuous_snd.matrix_transpose continuous_snd
  · exact isClosed_eq (continuous_snd.matrix_mul continuous_snd) continuous_snd
  · exact isClosed_eq (continuous_fst.matrix_mul continuous_snd)
      (continuous_snd.matrix_mul continuous_fst)
  · exact isClosed_eq continuous_snd.matrix_trace continuous_const
  · exact isClosed_iInter fun v ↦ isClosed_le
      ((continuous_snd.matrix_mulVec continuous_const).dotProduct
        (continuous_fst.matrix_mulVec (continuous_snd.matrix_mulVec continuous_const)))
      continuous_const
  · exact isClosed_iInter fun v ↦ isClosed_le continuous_const
      ((continuous_const.sub (continuous_snd.matrix_mulVec continuous_const)).dotProduct
        (continuous_fst.matrix_mulVec
          (continuous_const.sub (continuous_snd.matrix_mulVec continuous_const))))

variable {X : Type*} [TopologicalSpace X] {Hf : X → Matrix ι ι ℝ} {x₀ : X}

/-- **Open conditions stay open.** A condition which holds near all negative projections of one
matrix holds for all negative projections of the matrices near it. -/
theorem eventually_forall_isNegativeProjection (hH : ContinuousAt Hf x₀)
    {R : X → Matrix ι ι ℝ → Prop}
    (hR : ∀ P, IsNegativeProjection (Hf x₀) r P →
      ∀ᶠ z : X × Matrix ι ι ℝ in 𝓝 (x₀, P), R z.1 z.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ P, IsNegativeProjection (Hf x) r P → R x P := by
  set K : Set (Matrix ι ι ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Icc (-1) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h : ∀ᶠ x in 𝓝 x₀, ∀ P ∈ K, IsNegativeProjection (Hf x) r P → R x P := by
    refine hK.eventually_forall_of_forall_eventually fun P _ ↦ ?_
    by_cases hP : IsNegativeProjection (Hf x₀) r P
    · exact (hR P hP).mono fun z hz _ ↦ hz
    · have hc : ContinuousAt (fun z : X × Matrix ι ι ℝ ↦ (Hf z.1, z.2)) (x₀, P) :=
        (hH.comp continuousAt_fst).prodMk continuousAt_snd
      exact ((hc.eventually ((isClosed_isNegativeProjection r).isOpen_compl.mem_nhds
        (x := (Hf x₀, P)) hP))).mono fun z hz hz' ↦ absurd hz' hz
  exact h.mono fun x hx P hP ↦ hx P (fun i _ j _ ↦ abs_le.1 (hP.abs_apply_le_one i j)) hP

/-- A negative projection depending on a point is continuous where it is the only one. -/
theorem continuousAt_negativeProjection (hH : ContinuousAt Hf x₀) {Pf : X → Matrix ι ι ℝ}
    (hP : ∀ᶠ x in 𝓝 x₀, IsNegativeProjection (Hf x) r (Pf x))
    (huniq : ∀ Q, IsNegativeProjection (Hf x₀) r Q → Q = Pf x₀) : ContinuousAt Pf x₀ := by
  refine tendsto_nhds.2 fun V hV hmem ↦ ?_
  have h := eventually_forall_isNegativeProjection (r := r) hH (R := fun _ Q ↦ Q ∈ V) fun Q hQ ↦
    continuousAt_snd.eventually (hV.mem_nhds (huniq Q hQ ▸ hmem))
  exact (h.and hP).mono fun x hx ↦ hx.1 _ hx.2

end CobordismGeneral

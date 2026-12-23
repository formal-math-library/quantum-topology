import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.Lemmas.CobordismGeneral.Sites.NegativeProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# The negative directions at framed critical points

At a framed critical point the projection to the negative directions is the negative projection of
the matrix of the Hessian, and at a birth also that to the negative directions and the kernel.
These are unique and vary continuously, so the conditions of the filtration are open in continuous
families of data, and the rows of a framing vary continuously.

## Main definitions

* `CobordismGeneral.CriticalData.hessianMatrix`, `IsRegular`.
* `CobordismGeneral.CriticalData.framingProjection J k`, `framingRows J k`.
* `CobordismGeneral.Generation.IsContinuousFamily`: data varying continuously.

## Main results

* `CobordismGeneral.CriticalData.isMorse_iff`, `isBirth_iff`: the classes in terms of
  negative projections.
* `CobordismGeneral.CriticalData.IsMorse.eq_index`, `IsMorse.not_isBirth`,
  `IsBirth.eq_index`: the classes are disjoint.
* `CobordismGeneral.Generation.IsContinuousFamily.isOpen_setOf_isMorse`, `isOpen_setOf_isAllowed`,
  `isOpen_setOf_isBeforeBirths`, `isOpen_setOf_isInFiltration`: openness.
* `CobordismGeneral.Generation.IsContinuousFamily.continuousOn_framingProjection`.
-/

open Matrix Filter Set
open scoped Topology

noncomputable section

namespace CobordismGeneral

namespace CriticalData

open Generation (Coord)

variable {n : ℕ}

variable (J : CriticalData n)

/-- The matrix of the Hessian. -/
def hessianMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ J.hessian (Pi.single i 1) (Pi.single j 1)

/-- The Hessian is a symmetric bilinear form and the cubic term is homogeneous of degree three. -/
structure IsRegular : Prop where
  /-- The Hessian is the form of its matrix. -/
  hessian_eq : ∀ u w, J.hessian u w = u ⬝ᵥ J.hessianMatrix *ᵥ w
  /-- The matrix is symmetric. -/
  transpose_eq : J.hessianMatrixᵀ = J.hessianMatrix
  /-- The cubic term is homogeneous. -/
  cubic_smul : ∀ (t : ℝ) u, J.cubic (t • u) = t ^ 3 * J.cubic u

/-- The negative projection of rank `k` of the Hessian, where there is one. -/
def framingProjection (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Classical.epsilon (IsNegativeProjection J.hessianMatrix k)

/-- The rows of a framing: the first `k` covectors on the directions of rank `k`. -/
def framingRows (k : ℕ) (i : Fin k) : Coord n :=
  if h : k ≤ n then J.framingProjection k *ᵥ J.label (i.castLE h) else 0

variable {J} {k : ℕ}

/-- A form with a symmetric matrix is symmetric. -/
theorem IsRegular.symm (hJ : J.IsRegular) (u w : Coord n) : J.hessian u w = J.hessian w u := by
  rw [hJ.hessian_eq, hJ.hessian_eq, dotProduct_mulVec, ← mulVec_transpose, hJ.transpose_eq,
    dotProduct_comm]

/-- The matrix of a symmetric form is Hermitian. -/
theorem IsRegular.isHermitian (hJ : J.IsRegular) : J.hessianMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact hJ.transpose_eq

/-- The trace of a projection is the dimension of its image. -/
theorem trace_eq_finrank_range {P : Coord n →ₗ[ℝ] Coord n} (h : ∀ u, P (P u) = P u) :
    (LinearMap.toMatrix' P).trace = Module.finrank ℝ (LinearMap.range P) := by
  have hP : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun u ↦ LinearMap.mem_range_self P u, fun u ⟨w, hw⟩ ↦ hw ▸ h w⟩
  rw [← hP.trace, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)),
    LinearMap.toMatrix_eq_toMatrix']

/-- An entry of a matrix as a value of its form. -/
theorem apply_eq_dotProduct (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M i j = Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 := by
  simp [single_dotProduct]

/-- The form of the Hessian on two projected vectors. -/
theorem IsRegular.hessian_mulVec (hJ : J.IsRegular) (A B : Matrix (Fin n) (Fin n) ℝ)
    (u w : Coord n) :
    J.hessian (A *ᵥ u) (B *ᵥ w) = u ⬝ᵥ (Aᵀ * J.hessianMatrix * B) *ᵥ w := by
  rw [hJ.hessian_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose]

/-- A splitting with the Hessian nonnegative on the kernel is a negative projection. -/
theorem IsSplitting.isNegativeProjection {P : Coord n →ₗ[ℝ] Coord n} (hJ : J.IsRegular)
    (hP : J.IsSplitting k P) (hker : ∀ u, P u = 0 → 0 ≤ J.hessian u u) :
    IsNegativeProjection J.hessianMatrix k (LinearMap.toMatrix' P) ∧
      IsNegativeOn J.hessianMatrix (LinearMap.toMatrix' P) := by
  set M := LinearMap.toMatrix' P with hM
  have hMv : ∀ u, M *ᵥ u = P u := LinearMap.toMatrix'_mulVec P
  have hsymm : Mᵀ = M := by
    ext i j
    simpa [hM, LinearMap.toMatrix'_apply, single_dotProduct, dotProduct_single] using
      hP.symm (Pi.single i 1) (Pi.single j 1)
  have hidem : M * M = M := by
    refine Matrix.ext_iff_mulVec.2 fun u ↦ ?_
    rw [← mulVec_mulVec, hMv, hMv, hP.idempotent]
  have hz : ∀ u w : Coord n, J.hessian (M *ᵥ u) ((1 - M) *ᵥ w) = 0 := fun u w ↦ by
    rw [sub_mulVec, one_mulVec, hMv, hMv]
    exact (hP.orth u w).1
  have hblock : M * J.hessianMatrix * (1 - M) = 0 := by
    ext i j
    rw [Matrix.zero_apply, apply_eq_dotProduct (M * _ * _)]
    simpa only [hJ.hessian_mulVec, hsymm] using hz (Pi.single i 1) (Pi.single j 1)
  have hblock' : (1 - M) * J.hessianMatrix * M = 0 := by
    simpa [transpose_mul, hsymm, hJ.transpose_eq, Matrix.mul_assoc] using congrArg transpose hblock
  refine ⟨⟨hsymm, hidem, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩, fun u hu hu0 ↦ ?_⟩
  · have h₁ : M * J.hessianMatrix = M * J.hessianMatrix * M := by
      rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hblock
    have h₂ : J.hessianMatrix * M = M * J.hessianMatrix * M := by
      rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at hblock'
    rw [h₂, ← h₁]
  · rw [trace_eq_finrank_range hP.idempotent, hP.finrank_range]
  · rw [← hJ.hessian_eq, hMv]
    by_cases h : P u = 0
    · rw [h, hJ.hessian_eq]
      simp
    · exact (hP.neg u h).le
  · rw [← hJ.hessian_eq]
    refine hker _ ?_
    rw [map_sub, hMv, hP.idempotent, sub_self]
  · rw [← hJ.hessian_eq]
    rw [hMv] at hu
    simpa [hu] using hP.neg u (by rwa [hu])

/-- A strict negative projection is a splitting. -/
theorem isSplitting_toLin' (hJ : J.IsRegular) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNegativeProjection J.hessianMatrix k M) (hneg : IsNegativeOn J.hessianMatrix M) :
    J.IsSplitting k (Matrix.toLin' M) where
  idempotent u := by simp [hM.mul_self]
  symm u w := by
    simp only [Matrix.toLin'_apply]
    rw [dotProduct_mulVec u M, ← mulVec_transpose, hM.transpose_eq]
  finrank_range := by
    have h := trace_eq_finrank_range (P := Matrix.toLin' M) fun u ↦ by simp [hM.mul_self]
    rw [LinearMap.toMatrix'_toLin', hM.trace_eq] at h
    exact_mod_cast h.symm
  orth u w := by
    have h : M * J.hessianMatrix * (1 - M) = 0 := by
      rw [← hM.commute, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hM.mul_self, sub_self,
        Matrix.mul_zero]
    have hw : w - M *ᵥ w = (1 - M) *ᵥ w := by rw [sub_mulVec, one_mulVec]
    have h₀ : J.hessian (M *ᵥ u) (w - M *ᵥ w) = 0 := by
      rw [hw, hJ.hessian_mulVec, hM.transpose_eq, h, zero_mulVec, dotProduct_zero]
    simp only [Matrix.toLin'_apply]
    exact ⟨h₀, hJ.symm _ _ ▸ h₀⟩
  neg u hu := by
    simp only [Matrix.toLin'_apply] at hu ⊢
    rw [hJ.hessian_eq]
    exact hneg _ (by rw [mulVec_mulVec, hM.mul_self]) hu

/-- **Morse points** in terms of a negative projection. -/
theorem isMorse_iff (hJ : J.IsRegular) :
    J.IsMorse k ↔ ∃ (h : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ),
      IsNegativeProjection J.hessianMatrix k M ∧ IsNegativeOn J.hessianMatrix M ∧
        IsPositiveOff J.hessianMatrix M ∧
        LinearIndependent ℝ fun i : Fin k ↦ M *ᵥ J.label (i.castLE h) := by
  constructor
  · rintro ⟨h, P, hP, hpos, hlin⟩
    obtain ⟨h₁, h₂⟩ := hP.isNegativeProjection hJ fun u hu ↦ by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [hJ.hessian_eq]
      · exact (hpos u hu hu0).le
    refine ⟨h, _, h₁, h₂, fun u hu hu0 ↦ ?_, by simpa [LinearMap.toMatrix'_mulVec] using hlin⟩
    rw [← hJ.hessian_eq]
    exact hpos u ((LinearMap.toMatrix'_mulVec P u).symm.trans hu) hu0
  · rintro ⟨h, M, h₁, h₂, h₃, hlin⟩
    refine ⟨h, _, isSplitting_toLin' hJ h₁ h₂, fun u hu hu0 ↦ ?_, by
      simpa [Matrix.toLin'_apply] using hlin⟩
    rw [hJ.hessian_eq]
    exact h₃ u hu hu0

/-- The rank one projection to a nonzero vector. -/
def lineProjection (v : Coord n) : Matrix (Fin n) (Fin n) ℝ :=
  (v ⬝ᵥ v)⁻¹ • vecMulVec v v

/-- The projection to the line of a vector, applied. -/
theorem lineProjection_mulVec (v u : Coord n) :
    lineProjection v *ᵥ u = ((v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ u)) • v := by
  rw [lineProjection, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- A nonzero vector has positive square. -/
theorem dotProduct_self_pos {v : Coord n} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rcases (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv

/-- The projection to the line of a nonzero vector fixes it. -/
theorem lineProjection_mulVec_self {v : Coord n} (hv : v ≠ 0) : lineProjection v *ᵥ v = v := by
  rw [lineProjection_mulVec, inv_mul_cancel₀ (dotProduct_self_pos hv).ne', one_smul]

/-- The projection to a line is symmetric. -/
theorem transpose_lineProjection (v : Coord n) : (lineProjection v)ᵀ = lineProjection v := by
  simp [lineProjection, transpose_vecMulVec]

/-- The projection to the line of a nonzero vector is idempotent. -/
theorem lineProjection_mul_self {v : Coord n} (hv : v ≠ 0) :
    lineProjection v * lineProjection v = lineProjection v :=
  Matrix.ext_iff_mulVec.2 fun u ↦ by
    rw [← mulVec_mulVec, lineProjection_mulVec v u, mulVec_smul, lineProjection_mulVec_self hv]

/-- The projection to the line of a nonzero vector is a star projection in Mathlib's sense. -/
theorem isStarProjection_lineProjection {v : Coord n} (hv : v ≠ 0) :
    IsStarProjection (lineProjection v) :=
  ⟨lineProjection_mul_self hv,
    (conjTranspose_eq_transpose_of_trivial _).trans (transpose_lineProjection v)⟩

/-- A matrix with a vector in its kernel is zero after the projection to the line of it. -/
theorem mul_lineProjection_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} {v : Coord n}
    (hA : A *ᵥ v = 0) : A * lineProjection v = 0 :=
  Matrix.ext_iff_mulVec.2 fun u ↦ by
    rw [← mulVec_mulVec, lineProjection_mulVec v u, mulVec_smul, hA, smul_zero, zero_mulVec]

/-- A negative projection and the line of a kernel vector across it make a negative projection of
the next rank. -/
theorem IsRegular.isNegativeProjection_add_lineProjection (hJ : J.IsRegular)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsNegativeProjection J.hessianMatrix k M) {v : Coord n}
    (hv : v ≠ 0) (hMv : M *ᵥ v = 0) (hHv : J.hessianMatrix *ᵥ v = 0) :
    IsNegativeProjection J.hessianMatrix (k + 1) (M + lineProjection v) := by
  have hML := mul_lineProjection_eq_zero hMv
  have hLM : lineProjection v * M = 0 := by
    simpa [transpose_mul, hM.transpose_eq, transpose_lineProjection] using congrArg transpose hML
  have hHL := mul_lineProjection_eq_zero hHv
  have hLH : lineProjection v * J.hessianMatrix = 0 := by
    simpa [transpose_mul, transpose_lineProjection, hJ.transpose_eq] using congrArg transpose hHL
  refine ⟨?_, ?_, ?_, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [transpose_add, hM.transpose_eq, transpose_lineProjection]
  · simp [Matrix.add_mul, Matrix.mul_add, hM.mul_self, hML, hLM, lineProjection_mul_self hv]
  · simp [Matrix.add_mul, Matrix.mul_add, hM.commute, hHL, hLH]
  · rw [trace_add, hM.trace_eq, lineProjection, trace_smul, trace_vecMulVec, smul_eq_mul,
      inv_mul_cancel₀ (dotProduct_self_pos hv).ne']
    push_cast
    ring
  · have e : J.hessianMatrix *ᵥ ((M + lineProjection v) *ᵥ u) =
        J.hessianMatrix *ᵥ (M *ᵥ u) := by
      rw [add_mulVec, mulVec_add, mulVec_mulVec _ _ (lineProjection v), hHL, zero_mulVec, add_zero]
    rw [e, add_mulVec, add_dotProduct]
    have : (lineProjection v *ᵥ u) ⬝ᵥ J.hessianMatrix *ᵥ (M *ᵥ u) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hJ.transpose_eq, mulVec_mulVec, hHL,
        zero_mulVec, zero_dotProduct]
    linarith [hM.nonpos u]
  · refine hM.nonneg_of_eq_zero ?_
    rw [mulVec_sub, mulVec_mulVec, Matrix.mul_add, hM.mul_self, hML, add_zero, sub_self]

/-- An orthogonal projection of trace one which fixes a nonzero vector is that to its line. -/
theorem eq_lineProjection {E : Matrix (Fin n) (Fin n) ℝ} (hE : Eᵀ = E) (hE' : E * E = E)
    (htr : E.trace = 1) {v : Coord n} (hv : v ≠ 0) (hEv : E *ᵥ v = v) : E = lineProjection v := by
  have hs := (dotProduct_self_pos hv).ne'
  have hsymm := transpose_lineProjection v
  have hidem := lineProjection_mul_self hv
  have hEL : E * lineProjection v = lineProjection v :=
    Matrix.ext_iff_mulVec.2 fun u ↦ by
      rw [← mulVec_mulVec, lineProjection_mulVec v u, mulVec_smul, hEv]
  have hLE : lineProjection v * E = lineProjection v := by
    simpa [transpose_mul, hE, hsymm] using congrArg transpose hEL
  refine sub_eq_zero.1 (eq_zero_of_trace_eq_zero (by rw [transpose_sub, hE, hsymm])
    (by simp only [Matrix.mul_sub, Matrix.sub_mul, hE', hidem, hEL, hLE]; abel) ?_)
  rw [trace_sub, htr, lineProjection, trace_smul, trace_vecMulVec, smul_eq_mul,
    inv_mul_cancel₀ hs, sub_self]

/-- A birth has two negative projections with a vector seen by its last label. -/
theorem exists_projections_of_isBirth (hJ : J.IsRegular) (hb : J.IsBirth k) :
    ∃ (h : k < n) (P P' : Matrix (Fin n) (Fin n) ℝ) (z : Coord n),
      IsNegativeProjection J.hessianMatrix k P ∧ IsNegativeOn J.hessianMatrix P ∧
        IsNegativeProjection J.hessianMatrix (k + 1) P' ∧ IsPositiveOff J.hessianMatrix P' ∧
        LinearIndependent ℝ (fun i : Fin k ↦ P *ᵥ J.label (i.castLE h.le)) ∧
        P' *ᵥ z = z ∧ (∀ i : Fin k, J.label (i.castLE h.le) ⬝ᵥ z = 0) ∧
        J.label ⟨k, h⟩ ⬝ᵥ z = 1 ∧ 0 < J.cubic (z - P *ᵥ z) := by
  obtain ⟨h, P, v, z, hP, hPv, hv0, hHv, hpos, hlin, ⟨c, hc⟩, hzero, hone, hcub⟩ := id hb
  set M := LinearMap.toMatrix' P with hM
  have hMv : ∀ u, M *ᵥ u = P u := LinearMap.toMatrix'_mulVec P
  have hHv' : J.hessianMatrix *ᵥ v = 0 := funext fun i ↦ by
    have := (hJ.symm (Pi.single i 1) v).trans (hHv _)
    simpa [hJ.hessian_eq, single_dotProduct] using this
  obtain ⟨h₁, h₂⟩ : IsNegativeProjection J.hessianMatrix k M ∧
      IsNegativeOn J.hessianMatrix M := hP.isNegativeProjection hJ fun u hu ↦ by
    set r := (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ u) with hr
    have hd : (u - r • v) ⬝ᵥ v = 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hr, mul_comm _ (v ⬝ᵥ u), mul_assoc,
        inv_mul_cancel₀ (dotProduct_self_pos hv0).ne', mul_one, dotProduct_comm, sub_self]
    have he : J.hessian u u = J.hessian (u - r • v) (u - r • v) := by
      have hvH : ∀ w, v ⬝ᵥ J.hessianMatrix *ᵥ w = 0 := fun w ↦ by
        rw [← hJ.hessian_eq, hHv]
      simp [hJ.hessian_eq, mulVec_sub, mulVec_smul, hHv', sub_dotProduct, hvH]
    rw [he]
    rcases eq_or_ne (u - r • v) 0 with e | e
    · simp [e, hJ.hessian_eq]
    · exact (hpos _ (by simp [hu, hPv]) hd e).le
  have hMvv : M *ᵥ v = 0 := by rw [hMv, hPv]
  set L := lineProjection v with hL
  have hML : M * L = 0 := mul_lineProjection_eq_zero hMvv
  have hcv : c • v ≠ 0 ∧ 0 < c * J.cubic v := by
    have hzv : z ⬝ᵥ v = c * (v ⬝ᵥ v) := by
      have hPz : P z ⬝ᵥ v = 0 := by rw [hP.symm, hPv, dotProduct_zero]
      rw [← smul_eq_mul, ← smul_dotProduct, ← hc, sub_dotProduct, hPz, sub_zero]
    rw [hzv] at hcub
    have hcc : 0 < c * J.cubic v := by
      rcases lt_trichotomy c 0 with h' | h' | h'
      · nlinarith [dotProduct_self_pos hv0, mul_neg_of_neg_of_pos h' (dotProduct_self_pos hv0)]
      · simp [h'] at hcub
      · nlinarith [dotProduct_self_pos hv0, mul_pos h' (dotProduct_self_pos hv0)]
    exact ⟨smul_ne_zero (left_ne_zero_of_mul hcc.ne') hv0, hcc⟩
  refine ⟨h, M, M + L, z, h₁, h₂,
    hJ.isNegativeProjection_add_lineProjection h₁ hv0 hMvv hHv', fun u hu hu0 ↦ ?_,
    by simpa [hMv] using hlin, ?_, hzero, hone, ?_⟩
  · rw [← hJ.hessian_eq]
    have hM0 : M *ᵥ u = 0 := by
      have h0 := congrArg (M *ᵥ ·) hu
      simpa only [mulVec_mulVec, Matrix.mul_add, h₁.mul_self, hML, add_zero, mulVec_zero]
        using h0
    refine hpos u (by rw [← hMv, hM0]) ?_ hu0
    rw [add_mulVec, hM0, zero_add, hL, lineProjection_mulVec] at hu
    have := (smul_eq_zero.1 hu).resolve_right hv0
    rw [dotProduct_comm]
    simpa [(dotProduct_self_pos hv0).ne'] using this
  · rw [add_mulVec, hMv, hL, lineProjection_mulVec]
    have hvz : v ⬝ᵥ z = c * (v ⬝ᵥ v) := by
      have hPz : v ⬝ᵥ P z = 0 := by rw [dotProduct_comm, hP.symm, hPv, dotProduct_zero]
      rw [← smul_eq_mul, ← dotProduct_smul, ← hc, dotProduct_sub, hPz, sub_zero]
    rw [hvz, mul_left_comm, inv_mul_cancel₀ (dotProduct_self_pos hv0).ne', mul_one, ← hc]
    abel
  · rw [hMv, hc, hJ.cubic_smul]
    have hc0 : c ≠ 0 := fun e ↦ by simp [e] at hcv
    have : c ^ 3 * J.cubic v = c ^ 2 * (c * J.cubic v) := by ring
    rw [this]
    exact mul_pos (by positivity) hcv.2

/-- Two negative projections with a vector seen by the last label make a birth. -/
theorem isBirth_of_projections (hJ : J.IsRegular) (h : k < n)
    {P P' : Matrix (Fin n) (Fin n) ℝ} {z : Coord n}
    (hP : IsNegativeProjection J.hessianMatrix k P) (hneg : IsNegativeOn J.hessianMatrix P)
    (hP' : IsNegativeProjection J.hessianMatrix (k + 1) P')
    (hpos : IsPositiveOff J.hessianMatrix P')
    (hlin : LinearIndependent ℝ fun i : Fin k ↦ P *ᵥ J.label (i.castLE h.le))
    (hz : P' *ᵥ z = z) (hzero : ∀ i : Fin k, J.label (i.castLE h.le) ⬝ᵥ z = 0)
    (hone : J.label ⟨k, h⟩ ⬝ᵥ z = 1) (hcub : 0 < J.cubic (z - P *ᵥ z)) : J.IsBirth k := by
  set E := P' - P with hEdef
  have hPP : P' * P = P := hP'.mul_eq_of_isPositiveOff hP hpos
  have hPP' : P * P' = P := by
    simpa [transpose_mul, hP.transpose_eq, hP'.transpose_eq] using congrArg transpose hPP
  have hE : Eᵀ = E := by rw [hEdef, transpose_sub, hP.transpose_eq, hP'.transpose_eq]
  have hE' : E * E = E := by
    simp [hEdef, Matrix.mul_sub, Matrix.sub_mul, hP.mul_self, hP'.mul_self, hPP, hPP']
  have hHE : J.hessianMatrix * E = E * J.hessianMatrix := by
    rw [hEdef, Matrix.mul_sub, Matrix.sub_mul, hP.commute, hP'.commute]
  have hquad : ∀ u : Coord n, (E *ᵥ u) ⬝ᵥ J.hessianMatrix *ᵥ (E *ᵥ u) = 0 := fun u ↦
    le_antisymm (hP'.nonpos_of_eq (by
        rw [mulVec_mulVec, hEdef, Matrix.mul_sub, hP'.mul_self, hPP]))
      (hP.nonneg_of_eq_zero (by
        rw [mulVec_mulVec, hEdef, Matrix.mul_sub, hP.mul_self, hPP', sub_self, zero_mulVec]))
  have hHE0 : J.hessianMatrix * E = 0 := by
    have hB : ∀ u w : Coord n, (E *ᵥ u) ⬝ᵥ J.hessianMatrix *ᵥ (E *ᵥ w) = 0 := fun u w ↦ by
      have hsum := hquad (u + w)
      rw [mulVec_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hquad u,
        hquad w, ← hJ.hessian_eq, ← hJ.hessian_eq, hJ.symm (E *ᵥ w)] at hsum
      rw [← hJ.hessian_eq]
      linarith
    ext i j
    rw [Matrix.zero_apply, apply_eq_dotProduct (J.hessianMatrix * E)]
    have h0 := hB (Pi.single i 1) (Pi.single j 1)
    rw [← hJ.hessian_eq, hJ.hessian_mulVec, hE, ← hHE, Matrix.mul_assoc, hE'] at h0
    exact h0
  set v := z - P *ᵥ z with hv
  have hv0 : v ≠ 0 := fun e ↦ by
    have h0 := hJ.cubic_smul 0 0
    rw [smul_zero] at h0
    rw [e, h0] at hcub
    simp at hcub
  have hEz : E *ᵥ z = v := by rw [hEdef, sub_mulVec, hz]
  have hEv : E *ᵥ v = v := by rw [← hEz, mulVec_mulVec, hE']
  have hPv : P *ᵥ v = 0 := by rw [hv, mulVec_sub, mulVec_mulVec, hP.mul_self, sub_self]
  refine ⟨h, Matrix.toLin' P, v, z, isSplitting_toLin' hJ hP hneg, by
    rw [Matrix.toLin'_apply, hPv], hv0, fun w ↦ ?_, fun u hu hud hu0 ↦ ?_, by
    simpa [Matrix.toLin'_apply] using hlin, ⟨1, by rw [one_smul, Matrix.toLin'_apply, hv]⟩,
    hzero, hone, ?_⟩
  · rw [hJ.symm, hJ.hessian_eq, ← hEv, mulVec_mulVec, hHE0, zero_mulVec, dotProduct_zero]
  · rw [Matrix.toLin'_apply] at hu
    rw [hJ.hessian_eq]
    refine hpos u ?_ hu0
    have hEu : E *ᵥ u = 0 := by
      rw [eq_lineProjection hE hE' (by
          rw [hEdef, trace_sub, hP'.trace_eq, hP.trace_eq]; push_cast; ring) hv0 hEv,
        lineProjection_mulVec, dotProduct_comm v u, hud, mul_zero, zero_smul]
    rwa [hEdef, sub_mulVec, hu, sub_zero] at hEu
  · have hzv : z ⬝ᵥ v = v ⬝ᵥ v := by
      rw [← sub_eq_zero, ← sub_dotProduct, hv, sub_sub_cancel, ← hv, dotProduct_comm,
        dotProduct_mulVec, ← mulVec_transpose, hP.transpose_eq, hPv, zero_dotProduct]
    rw [hzv]
    exact mul_pos (dotProduct_self_pos hv0) hcub

/-- **Births** in terms of two negative projections. -/
theorem isBirth_iff (hJ : J.IsRegular) :
    J.IsBirth k ↔ ∃ (h : k < n) (P P' : Matrix (Fin n) (Fin n) ℝ) (z : Coord n),
      IsNegativeProjection J.hessianMatrix k P ∧ IsNegativeOn J.hessianMatrix P ∧
        IsNegativeProjection J.hessianMatrix (k + 1) P' ∧ IsPositiveOff J.hessianMatrix P' ∧
        LinearIndependent ℝ (fun i : Fin k ↦ P *ᵥ J.label (i.castLE h.le)) ∧
        P' *ᵥ z = z ∧ (∀ i : Fin k, J.label (i.castLE h.le) ⬝ᵥ z = 0) ∧
        J.label ⟨k, h⟩ ⬝ᵥ z = 1 ∧ 0 < J.cubic (z - P *ᵥ z) :=
  ⟨exists_projections_of_isBirth hJ,
    fun ⟨h, _, _, _, hP, hneg, hP', hpos, hlin, hz, hzero, hone, hcub⟩ ↦
      isBirth_of_projections hJ h hP hneg hP' hpos hlin hz hzero hone hcub⟩

/-- Two Morse points of one datum have the same index. -/
theorem IsMorse.eq_index (hJ : J.IsRegular) {i j : ℕ} (hi : J.IsMorse i) (hj : J.IsMorse j) :
    i = j := by
  obtain ⟨_, P, hP, -, hPpos, -⟩ := (isMorse_iff hJ).1 hi
  obtain ⟨_, Q, hQ, -, hQpos, -⟩ := (isMorse_iff hJ).1 hj
  exact le_antisymm (hQ.rank_le_of_isPositiveOff hP hQpos) (hP.rank_le_of_isPositiveOff hQ hPpos)

/-- A Morse point is no birth. -/
theorem IsMorse.not_isBirth (hJ : J.IsRegular) {i j : ℕ} (hi : J.IsMorse i) : ¬ J.IsBirth j := by
  intro hj
  obtain ⟨_, P, hP, hPneg, hPpos, -⟩ := (isMorse_iff hJ).1 hi
  obtain ⟨_, Q, Q', _, hQ, -, hQ', -⟩ := (isBirth_iff hJ).1 hj
  have := hP.rank_le_of_isPositiveOff hQ' hPpos
  have := hP.rank_le_of_isNegativeOn hQ hPneg
  omega

/-- Two births of one datum have the same index. -/
theorem IsBirth.eq_index (hJ : J.IsRegular) {i j : ℕ} (hi : J.IsBirth i) (hj : J.IsBirth j) :
    i = j := by
  obtain ⟨_, P, P', _, hP, hPneg, hP', hP'pos, -⟩ := (isBirth_iff hJ).1 hi
  obtain ⟨_, Q, Q', _, hQ, hQneg, hQ', hQ'pos, -⟩ := (isBirth_iff hJ).1 hj
  exact le_antisymm (hP.rank_le_of_isNegativeOn hQ hPneg) (hQ.rank_le_of_isNegativeOn hP hQneg)

/-- A birth is in the middle of a step only from the second index after it on. -/
theorem IsBirth.index_lt_of_isBeforeBirths (hJ : J.IsRegular) {i j : ℕ} (hi : J.IsBirth i)
    (hj : J.IsBeforeBirths j) : i + 1 < j := by
  rcases hj with ⟨l, -, hm⟩ | ⟨l, hl, hb⟩
  · exact absurd hi (hm.not_isBirth hJ)
  · exact hi.eq_index hJ hb ▸ hl

/-- The classes read the cubic term only on the kernel. -/
theorem IsMorse.congr {J' : CriticalData n} (hh : J'.hessian = J.hessian)
    (hl : J'.label = J.label) (h : J.IsMorse k) : J'.IsMorse k := by
  obtain ⟨hk, P, ⟨h₁, h₂, h₃, h₄, h₅⟩, hpos, hlin⟩ := h
  exact ⟨hk, P, ⟨h₁, h₂, h₃, by rwa [hh], by rwa [hh]⟩, by rwa [hh], by rwa [hl]⟩

/-- A birth reads the cubic term only on the kernel. -/
theorem IsBirth.congr {J' : CriticalData n} (hh : J'.hessian = J.hessian)
    (hl : J'.label = J.label) (hc : ∀ v, (∀ w, J.hessian v w = 0) → J'.cubic v = J.cubic v)
    (h : J.IsBirth k) : J'.IsBirth k := by
  obtain ⟨hk, P, v, z, ⟨h₁, h₂, h₃, h₄, h₅⟩, hPv, hv0, hker, hpos, hlin, hz, hzero, hone, hcub⟩ := h
  exact ⟨hk, P, v, z, ⟨h₁, h₂, h₃, by rwa [hh], by rwa [hh]⟩, hPv, hv0, by rwa [hh], by rwa [hh],
    by rwa [hl], hz, by rwa [hl], by rwa [hl], by rwa [hc v hker]⟩

/-- The allowed points read the cubic term only on the kernel. -/
theorem IsAllowed.congr {J' : CriticalData n} (hh : J'.hessian = J.hessian)
    (hl : J'.label = J.label) (hc : ∀ v, (∀ w, J.hessian v w = 0) → J'.cubic v = J.cubic v)
    (h : J.IsAllowed k) : J'.IsAllowed k :=
  h.imp (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi, hm.congr hh hl⟩) fun ⟨i, hi, hb⟩ ↦ ⟨i, hi, hb.congr hh hl hc⟩

/-- The middle of a step reads the cubic term only on the kernel. -/
theorem IsBeforeBirths.congr {J' : CriticalData n} (hh : J'.hessian = J.hessian)
    (hl : J'.label = J.label) (hc : ∀ v, (∀ w, J.hessian v w = 0) → J'.cubic v = J.cubic v)
    (h : J.IsBeforeBirths k) : J'.IsBeforeBirths k :=
  h.imp (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi, hm.congr hh hl⟩) fun ⟨i, hi, hb⟩ ↦ ⟨i, hi, hb.congr hh hl hc⟩

/-- The filtration reads the cubic term only on the kernel. -/
theorem IsInFiltration.congr {J' : CriticalData n} (hh : J'.hessian = J.hessian)
    (hl : J'.label = J.label) (hc : ∀ v, (∀ w, J.hessian v w = 0) → J'.cubic v = J.cubic v)
    (h : IsInFiltration k J) : IsInFiltration k J' :=
  let ⟨i, hi, ha⟩ := h
  ⟨i, hi, ha.congr hh hl hc⟩

/-- The chosen negative projection is one, where there is one. -/
theorem framingProjection_spec {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNegativeProjection J.hessianMatrix k M) :
    IsNegativeProjection J.hessianMatrix k (J.framingProjection k) :=
  Classical.epsilon_spec ⟨M, hM⟩

/-- A negative projection which is strict is the chosen one. -/
theorem framingProjection_eq {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsNegativeProjection J.hessianMatrix k M)
    (h : IsNegativeOn J.hessianMatrix M ∨ IsPositiveOff J.hessianMatrix M) :
    J.framingProjection k = M :=
  h.elim (fun h ↦ hM.eq_of_isNegativeOn (framingProjection_spec hM) h)
    fun h ↦ hM.eq_of_isPositiveOff (framingProjection_spec hM) h

/-- The rows of a framing at an index within the dimension. -/
theorem framingRows_eq (h : k ≤ n) (i : Fin k) :
    J.framingRows k i = J.framingProjection k *ᵥ J.label (i.castLE h) :=
  dif_pos h

end CriticalData

namespace Generation

open CriticalData

variable {n : ℕ}

/-- Data which vary continuously with a point: the matrix of the Hessian, the cubic term as a
function of the vector as well, and the label. -/
structure IsContinuousFamily {X : Type*} [TopologicalSpace X] (J : X → CriticalData n) : Prop where
  /-- The data are regular. -/
  regular : ∀ x, (J x).IsRegular
  /-- The Hessian varies continuously. -/
  continuous_hessian : Continuous fun x ↦ (J x).hessianMatrix
  /-- The cubic term varies continuously. -/
  continuous_cubic : Continuous fun p : X × Coord n ↦ (J p.1).cubic p.2
  /-- The label varies continuously. -/
  continuous_label : Continuous fun x ↦ (J x).label

/-- Near a point and a projection on which the projections of continuously varying vectors are
independent there is, continuously, a vector in the image of a projection with given products with
the vectors. -/
theorem exists_continuousAt_correction {X : Type*} [TopologicalSpace X] {m : ℕ}
    {w : X → Fin m → Coord n} (hwc : Continuous w) {x₀ : X} {P' : Matrix (Fin n) (Fin n) ℝ}
    (hlin : LinearIndependent ℝ fun i ↦ P' *ᵥ w x₀ i) {z : Coord n} (hz : P' *ᵥ z = z)
    {t : Fin m → ℝ} (hdot : ∀ i, (P' *ᵥ w x₀ i) ⬝ᵥ z = t i) :
    ∃ ζ : X × Matrix (Fin n) (Fin n) ℝ → Coord n, ContinuousAt ζ (x₀, P') ∧ ζ (x₀, P') = z ∧
      ∀ᶠ q in 𝓝 (x₀, P'), q.2ᵀ = q.2 → q.2 * q.2 = q.2 →
        q.2 *ᵥ ζ q = ζ q ∧ ∀ i, w q.1 i ⬝ᵥ ζ q = t i := by
  have hwi : ∀ i, Continuous fun x ↦ w x i := fun i ↦ (continuous_apply i).comp hwc
  set G : X × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun q ↦ Matrix.of fun i j ↦ (q.2 *ᵥ w q.1 i) ⬝ᵥ (q.2 *ᵥ w q.1 j) with hG
  set ζ : X × Matrix (Fin n) (Fin n) ℝ → Coord n := fun q ↦ q.2 *ᵥ z +
    ∑ i, ((G q)⁻¹ *ᵥ fun j ↦ t j - (q.2 *ᵥ w q.1 j) ⬝ᵥ (q.2 *ᵥ z)) i •
      q.2 *ᵥ w q.1 i with hζ
  have hGdet : (G (x₀, P')).det ≠ 0 := by
    refine fun h0 ↦ ?_
    obtain ⟨c, hc, hcG⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hc (funext fun i ↦ Fintype.linearIndependent_iff.1 hlin c ?_ i)
    set u := ∑ i, c i • P' *ᵥ w x₀ i with hu
    have hu0 : u ⬝ᵥ u = 0 := by
      have hGc : G (x₀, P') *ᵥ c = fun i ↦ (P' *ᵥ w x₀ i) ⬝ᵥ u := funext fun i ↦ by
        rw [hu, dotProduct_sum]
        change ∑ j, G (x₀, P') i j * c j = _
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
        rfl
      have : c ⬝ᵥ G (x₀, P') *ᵥ c = u ⬝ᵥ u := by
        conv_rhs => arg 1; rw [hu]
        rw [hGc, sum_dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul]
      rw [← this, hcG, dotProduct_zero]
    by_contra hne
    exact (dotProduct_self_pos hne).ne' hu0
  have hGc : Continuous G := continuous_matrix fun i j ↦
    (continuous_snd.matrix_mulVec ((hwi i).comp continuous_fst)).dotProduct
      (continuous_snd.matrix_mulVec ((hwi j).comp continuous_fst))
  have hζ₀ : ζ (x₀, P') = z := by
    have h0 : (fun j ↦ t j -
        (P' *ᵥ w x₀ j) ⬝ᵥ (P' *ᵥ z)) = 0 := funext fun j ↦ by
      rw [hz, hdot, sub_self, Pi.zero_apply]
    simp only [hζ]
    rw [h0]
    simp [hz]
  have hζc : ContinuousAt ζ (x₀, P') := by
    have hinv : ContinuousAt (fun q ↦ (G q)⁻¹) (x₀, P') :=
      (continuousAt_matrix_inv _ (by simpa using (continuousAt_inv₀ hGdet))).comp hGc.continuousAt
    have hvec : Continuous fun q : X × Matrix (Fin n) (Fin n) ℝ ↦ fun j : Fin m ↦
        t j - (q.2 *ᵥ w q.1 j) ⬝ᵥ (q.2 *ᵥ z) :=
      continuous_pi fun j ↦ continuous_const.sub
        ((continuous_snd.matrix_mulVec ((hwi j).comp continuous_fst)).dotProduct
          (continuous_snd.matrix_mulVec continuous_const))
    have hmv : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ) ↦
        p.1 *ᵥ p.2 := continuous_fst.matrix_mulVec continuous_snd
    have hcoef := hmv.continuousAt.comp (hinv.prodMk hvec.continuousAt)
    refine (continuous_snd.matrix_mulVec continuous_const).continuousAt.add ?_
    exact tendsto_finsetSum _ fun i _ ↦ ((continuous_apply i).continuousAt.comp hcoef).smul
      (continuous_snd.matrix_mulVec ((hwi i).comp continuous_fst)).continuousAt
  have hζval : ∀ q : X × Matrix (Fin n) (Fin n) ℝ, q.2ᵀ = q.2 → q.2 * q.2 = q.2 →
      (G q).det ≠ 0 → q.2 *ᵥ ζ q = ζ q ∧ ∀ i, w q.1 i ⬝ᵥ ζ q = t i := by
    intro q hsymm hidem hdet
    have hfix : q.2 *ᵥ ζ q = ζ q := by
      simp [hζ, mulVec_add, mulVec_sum, mulVec_smul, mulVec_mulVec, hidem]
    refine ⟨hfix, fun i ↦ ?_⟩
    have hwd : w q.1 i ⬝ᵥ ζ q = (q.2 *ᵥ w q.1 i) ⬝ᵥ ζ q := by
      conv_lhs => rw [← hfix, dotProduct_mulVec, ← mulVec_transpose, hsymm]
    rw [hwd, hζ, dotProduct_add, dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul]
    have hsolve := congrFun (Matrix.mulVec_mulVec
      (fun j ↦ t j - (q.2 *ᵥ w q.1 j) ⬝ᵥ (q.2 *ᵥ z))
      (G q) (G q)⁻¹) i
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec] at hsolve
    have hcomm : ∀ j, (((G q)⁻¹ *ᵥ fun l ↦ t l -
        (q.2 *ᵥ w q.1 l) ⬝ᵥ (q.2 *ᵥ z)) j) * ((q.2 *ᵥ w q.1 i) ⬝ᵥ (q.2 *ᵥ w q.1 j)) =
        G q i j * (((G q)⁻¹ *ᵥ fun l ↦ t l -
        (q.2 *ᵥ w q.1 l) ⬝ᵥ (q.2 *ᵥ z)) j) := fun j ↦ by rw [mul_comm]; rfl
    simp only [hcomm]
    rw [show (∑ j, G q i j * _) = (G q *ᵥ ((G q)⁻¹ *ᵥ _)) i from rfl, hsolve]
    ring
  exact ⟨ζ, hζc, hζ₀, (hGc.matrix_det.continuousAt.eventually_ne hGdet).mono
    fun q hq hs hi ↦ hζval q hs hi hq⟩

namespace IsContinuousFamily

variable {X : Type*} [TopologicalSpace X] {J : X → CriticalData n} (hJ : IsContinuousFamily J)
  {k : ℕ} {x₀ : X}
include hJ

/-- Projected labels stay independent. -/
theorem eventually_linearIndependent {ι : Type} [Fintype ι] (e : ι → Fin n)
    {P : Matrix (Fin n) (Fin n) ℝ} (h : LinearIndependent ℝ fun i ↦ P *ᵥ (J x₀).label (e i)) :
    ∀ᶠ z : X × Matrix (Fin n) (Fin n) ℝ in 𝓝 (x₀, P),
      LinearIndependent ℝ fun i ↦ z.2 *ᵥ (J z.1).label (e i) := by
  have hc : Continuous fun z : X × Matrix (Fin n) (Fin n) ℝ ↦
      fun i ↦ z.2 *ᵥ (J z.1).label (e i) :=
    continuous_pi fun i ↦ continuous_snd.matrix_mulVec
      ((continuous_apply (e i)).comp (hJ.continuous_label.comp continuous_fst))
  have ho : IsOpen {f : ι → Coord n | LinearIndependent ℝ f} := isOpen_setOfPred_linearIndependent
  exact (hc.tendsto (x₀, P)) (ho.mem_nhds h)

/-- Near a point the ranks of negative projections are among those at the point. -/
theorem eventually_ranks (S : Set ℕ)
    (hS : ∀ r P, IsNegativeProjection (J x₀).hessianMatrix r P → r ∈ S) :
    ∀ᶠ x in 𝓝 x₀, ∀ r P, IsNegativeProjection (J x).hessianMatrix r P → r ∈ S := by
  have h : ∀ᶠ x in 𝓝 x₀, ∀ r : Fin (n + 1), ∀ P, IsNegativeProjection (J x).hessianMatrix r P →
      (r : ℕ) ∈ S := eventually_all.2 fun r ↦ eventually_forall_isNegativeProjection
    hJ.continuous_hessian.continuousAt fun P hP ↦ Eventually.of_forall fun _ ↦ hS r P hP
  refine h.mono fun x hx r P hP ↦ hx ⟨r, Nat.lt_succ_of_le ?_⟩ P hP
  simpa using hP.rank_le_card

/-- **Morse points are stable.** -/
theorem eventually_isMorse (h : (J x₀).IsMorse k) : ∀ᶠ x in 𝓝 x₀, (J x).IsMorse k := by
  obtain ⟨hk, P, hP, hneg, hpos, hlin⟩ := (isMorse_iff (hJ.regular x₀)).1 h
  filter_upwards [hJ.eventually_ranks {k} fun r Q hQ ↦ le_antisymm
      (hP.rank_le_of_isPositiveOff hQ hpos) (hP.rank_le_of_isNegativeOn hQ hneg),
    eventually_forall_isNegativeProjection (r := k) hJ.continuous_hessian.continuousAt
      (R := fun x Q ↦ LinearIndependent ℝ fun i : Fin k ↦ Q *ᵥ (J x).label (i.castLE hk))
      fun Q hQ ↦ (hP.eq_of_isPositiveOff hQ hpos) ▸ hJ.eventually_linearIndependent _ hlin]
    with x hx hlinx
  obtain ⟨r, Q, hQ, hQneg⟩ := exists_isNegativeOn (hJ.regular x).isHermitian
  obtain ⟨r', Q', hQ', hQ'pos⟩ := exists_isPositiveOff (hJ.regular x).isHermitian
  obtain rfl : k = r := (hx r Q hQ).symm
  obtain rfl : k = r' := (hx r' Q' hQ').symm
  obtain rfl : Q' = Q := hQ.eq_of_isNegativeOn hQ' hQneg
  exact (isMorse_iff (hJ.regular x)).2 ⟨hk, _, hQ, hQneg, hQ'pos, hlinx _ hQ⟩

/-- **Near a birth** the points are Morse points of its two indices and births of its index. -/
theorem eventually_of_isBirth (h : (J x₀).IsBirth k) :
    ∀ᶠ x in 𝓝 x₀, (J x).IsMorse k ∨ (J x).IsMorse (k + 1) ∨ (J x).IsBirth k := by
  obtain ⟨hk, P, P', z, hP, hneg, hP', hpos, hlin, hz, hzero, hone, hcub⟩ :=
    (isBirth_iff (hJ.regular x₀)).1 h
  -- the labels on the directions of rank `k + 1`
  set w : X → Fin (k + 1) → Coord n := fun x i ↦ (J x).label (i.castLE hk) with hw
  have hwc : ∀ i, Continuous fun x ↦ w x i := fun i ↦
    (continuous_apply _).comp hJ.continuous_label
  have hPP' : P * P' = P := by
    simpa [transpose_mul, hP.transpose_eq, hP'.transpose_eq] using
      congrArg transpose (hP'.mul_eq_of_isPositiveOff hP hpos)
  have hdot : ∀ (i : Fin (k + 1)), (P' *ᵥ w x₀ i) ⬝ᵥ z = if i = Fin.last k then 1 else 0 := by
    intro i
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hP'.transpose_eq, hz,
      dotProduct_comm]
    induction i using Fin.lastCases with
    | last => rw [if_pos rfl]; exact hone
    | cast i => simpa [hw, Fin.castSucc_ne_last] using hzero i
  have hlin' : LinearIndependent ℝ fun i : Fin (k + 1) ↦ P' *ᵥ w x₀ i := by
    refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
    have hlast : c (Fin.last k) = 0 := by
      have h0 := congrArg (· ⬝ᵥ z) hc
      simpa [sum_dotProduct, smul_dotProduct, hdot] using h0
    have h0 : ∑ i : Fin k, c i.castSucc • P *ᵥ w x₀ i.castSucc = 0 := by
      have := congrArg (P *ᵥ ·) hc
      simpa [mulVec_sum, mulVec_smul, mulVec_mulVec, hPP', Fin.sum_univ_castSucc, hlast] using this
    have := Fintype.linearIndependent_iff.1 hlin (fun i ↦ c i.castSucc) (by simpa [hw] using h0)
    exact Fin.lastCases hlast this
  -- the correction of the oriented vector
  obtain ⟨ζ, hζc, hζ₀, hζ⟩ := exists_continuousAt_correction (continuous_pi hwc) hlin' hz hdot
  -- the conditions near the point
  have hH := hJ.continuous_hessian.continuousAt (x := x₀)
  have hor : ∀ᶠ x in 𝓝 x₀, ∀ Q, IsNegativeProjection (J x).hessianMatrix k Q →
      ∀ Q', IsNegativeProjection (J x).hessianMatrix (k + 1) Q' →
        (Q'ᵀ = Q' → Q' * Q' = Q' → Q' *ᵥ ζ (x, Q') = ζ (x, Q') ∧
          ∀ i, w x i ⬝ᵥ ζ (x, Q') = if i = Fin.last k then 1 else 0) ∧
        0 < (J x).cubic (ζ (x, Q') - Q *ᵥ ζ (x, Q')) := by
    refine eventually_forall_isNegativeProjection hH fun Q hQ ↦ ?_
    obtain rfl := hP.eq_of_isNegativeOn hQ hneg
    refine eventually_forall_isNegativeProjection (X := X × Matrix (Fin n) (Fin n) ℝ)
      (Hf := fun q ↦ (J q.1).hessianMatrix) (x₀ := (x₀, Q))
      (R := fun q Q' ↦ (Q'ᵀ = Q' → Q' * Q' = Q' → Q' *ᵥ ζ (q.1, Q') = ζ (q.1, Q') ∧
          ∀ i, w q.1 i ⬝ᵥ ζ (q.1, Q') = if i = Fin.last k then 1 else 0) ∧
        0 < (J q.1).cubic (ζ (q.1, Q') - q.2 *ᵥ ζ (q.1, Q')))
      (hJ.continuous_hessian.comp continuous_fst).continuousAt fun Q' hQ' ↦ ?_
    obtain rfl := hP'.eq_of_isPositiveOff hQ' hpos
    have hr : Continuous fun a : (X × Matrix (Fin n) (Fin n) ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
        (a.1.1, a.2) := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    refine Eventually.and ((hr.tendsto ((x₀, Q), Q')).eventually hζ) ?_
    have hmv : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Coord n ↦ p.2 - p.1 *ᵥ p.2 :=
      continuous_snd.sub (continuous_fst.matrix_mulVec continuous_snd)
    have hζr := ContinuousAt.comp (x := ((x₀, Q), Q')) (g := ζ) hζc hr.continuousAt
    have hvec := hmv.continuousAt.comp
      ((continuous_snd.comp continuous_fst).continuousAt.prodMk hζr)
    refine ((hJ.continuous_cubic.continuousAt.comp
      ((continuous_fst.comp continuous_fst).continuousAt.prodMk hvec)).eventually_const_lt ?_)
    simpa [hζ₀] using hcub
  filter_upwards [hJ.eventually_ranks {k, k + 1} fun r Q hQ ↦ by
      have := hP'.rank_le_of_isPositiveOff hQ hpos
      have := hP.rank_le_of_isNegativeOn hQ hneg
      simp only [mem_insert_iff, mem_singleton_iff]
      omega,
    eventually_forall_isNegativeProjection (r := k) hH
      (R := fun x Q ↦ LinearIndependent ℝ fun i : Fin k ↦ Q *ᵥ (J x).label (i.castLE hk.le))
      fun Q hQ ↦ (hP.eq_of_isNegativeOn hQ hneg) ▸ hJ.eventually_linearIndependent _ hlin,
    eventually_forall_isNegativeProjection (r := k + 1) hH
      (R := fun x Q ↦ LinearIndependent ℝ fun i : Fin (k + 1) ↦ Q *ᵥ (J x).label (i.castLE hk))
      fun Q hQ ↦ (hP'.eq_of_isPositiveOff hQ hpos) ▸ hJ.eventually_linearIndependent _ hlin',
    hor] with x hx hlinx hlinx' horx
  obtain ⟨r, Q, hQ, hQneg⟩ := exists_isNegativeOn (hJ.regular x).isHermitian
  obtain ⟨r', Q', hQ', hQ'pos⟩ := exists_isPositiveOff (hJ.regular x).isHermitian
  have hle := hQ'.rank_le_of_isPositiveOff hQ hQ'pos
  rcases hx r Q hQ with hr | hr <;> rcases hx r' Q' hQ' with hr' | hr' <;>
    subst r <;> subst r'
  · obtain rfl : Q' = Q := hQ.eq_of_isNegativeOn hQ' hQneg
    exact Or.inl ((isMorse_iff (hJ.regular x)).2 ⟨hk.le, _, hQ, hQneg, hQ'pos, hlinx _ hQ⟩)
  · obtain ⟨hcor, hcubx⟩ := horx _ hQ _ hQ'
    obtain ⟨hfix, hval⟩ := hcor hQ'.transpose_eq hQ'.mul_self
    refine Or.inr (Or.inr ((isBirth_iff (hJ.regular x)).2
      ⟨hk, Q, Q', ζ (x, Q'), hQ, hQneg, hQ', hQ'pos, hlinx _ hQ, hfix, fun i ↦ ?_, ?_, hcubx⟩))
    · simpa [hw, Fin.castSucc_ne_last] using hval i.castSucc
    · have := hval (Fin.last k)
      rw [if_pos rfl] at this
      exact this
  · omega
  · obtain rfl : Q' = Q := hQ.eq_of_isNegativeOn hQ' hQneg
    exact Or.inr (Or.inl ((isMorse_iff (hJ.regular x)).2 ⟨hk, _, hQ, hQneg, hQ'pos, hlinx' _ hQ⟩))

/-- The Morse points of an index form an open set. -/
theorem isOpen_setOf_isMorse (k : ℕ) : IsOpen {x | (J x).IsMorse k} :=
  isOpen_iff_eventually.2 fun _ ↦ hJ.eventually_isMorse

/-- The allowed points form an open set. -/
theorem isOpen_setOf_isAllowed (k : ℕ) : IsOpen {x | (J x).IsAllowed k} := by
  refine isOpen_iff_eventually.2 fun x₀ hx ↦ ?_
  rcases hx with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · exact (hJ.eventually_isMorse hm).mono fun x h ↦ Or.inl ⟨i, hi, h⟩
  · refine (hJ.eventually_of_isBirth hb).mono fun x h ↦ ?_
    rcases h with h | h | h
    exacts [Or.inl ⟨i, hi.le, h⟩, Or.inl ⟨i + 1, hi, h⟩, Or.inr ⟨i, hi, h⟩]

/-- The points of the middle of a step form an open set. -/
theorem isOpen_setOf_isBeforeBirths (k : ℕ) : IsOpen {x | (J x).IsBeforeBirths k} := by
  refine isOpen_iff_eventually.2 fun x₀ hx ↦ ?_
  rcases hx with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · exact (hJ.eventually_isMorse hm).mono fun x h ↦ Or.inl ⟨i, hi, h⟩
  · refine (hJ.eventually_of_isBirth hb).mono fun x h ↦ ?_
    rcases h with h | h | h
    exacts [Or.inl ⟨i, by omega, h⟩, Or.inl ⟨i + 1, by omega, h⟩, Or.inr ⟨i, hi, h⟩]

/-- The conditions of the filtration are open. -/
theorem isOpen_setOf_isInFiltration (k : ℕ) :
    IsOpen {x | CriticalData.IsInFiltration k (J x)} := by
  cases k with
  | zero => simp [not_isInFiltration_zero]
  | succ k => simpa [isInFiltration_succ] using hJ.isOpen_setOf_isAllowed k

/-- **The framing projection is continuous** on the points where it is strict. -/
theorem continuousOn_framingProjection {s : Set X}
    (hs : ∀ x ∈ s, ∃ M, IsNegativeProjection (J x).hessianMatrix k M ∧
      (IsNegativeOn (J x).hessianMatrix M ∨ IsPositiveOff (J x).hessianMatrix M)) :
    ContinuousOn (fun x ↦ (J x).framingProjection k) s := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
  refine continuousAt_negativeProjection (r := k) (Hf := fun y : s ↦ (J y).hessianMatrix)
    (hJ.continuous_hessian.comp continuous_subtype_val).continuousAt
    (Eventually.of_forall fun y ↦ ?_) fun Q hQ ↦ ?_
  · obtain ⟨M, hM, -⟩ := hs y y.2
    exact framingProjection_spec hM
  · obtain ⟨M, hM, hstrict⟩ := hs x x.2
    change Q = (J x.1).framingProjection k
    rw [framingProjection_eq hM hstrict]
    exact hstrict.elim (hM.eq_of_isNegativeOn hQ) (hM.eq_of_isPositiveOff hQ)

/-- The framing rows of Morse points of index `k` and of the births at index `k` vary
continuously. -/
theorem continuousOn_framingRows (i : Fin k) : ContinuousOn (fun x ↦ (J x).framingRows k i)
    {x | (J x).IsMorse k ∨ (J x).IsBirth k ∨ ∃ j, j + 1 = k ∧ (J x).IsBirth j} := by
  by_cases hk : k ≤ n
  · simp only [framingRows, dif_pos hk]
    refine ContinuousOn.congr (f := fun x ↦ (J x).framingProjection k *ᵥ (J x).label (i.castLE hk))
      ?_ fun _ _ ↦ rfl
    have hm : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Coord n ↦ p.1 *ᵥ p.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    refine hm.comp_continuousOn ((hJ.continuousOn_framingProjection fun x hx ↦ ?_).prodMk
      ((continuous_apply _).comp hJ.continuous_label).continuousOn)
    rcases hx with h | h | ⟨j, rfl, h⟩
    · obtain ⟨_, M, hM, hneg, -⟩ := (isMorse_iff (hJ.regular x)).1 h
      exact ⟨M, hM, Or.inl hneg⟩
    · obtain ⟨_, M, _, _, hM, hneg, -⟩ := (isBirth_iff (hJ.regular x)).1 h
      exact ⟨M, hM, Or.inl hneg⟩
    · obtain ⟨_, _, M, _, -, -, hM, hpos, -⟩ := (isBirth_iff (hJ.regular x)).1 h
      exact ⟨M, hM, Or.inr hpos⟩
  · simp only [framingRows, dif_neg hk]
    exact continuousOn_const

end IsContinuousFamily

end Generation

end CobordismGeneral

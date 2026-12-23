import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Models.Profile
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Topology.Instances.Matrix

/-!
# Framings, their timed rows and the forms of the standard models

A framing is a list of independent vectors of the frame coordinates, with the orthogonal projection
on its span through the inverse of its Gram matrix, continuously.  The last vector of a framing
gives the time before the last and the others the times before it in
their order; the lower times which they do not reach are zero, and when there are as many vectors
as times the first one has no time.  The form of a standard model is the square of the part
orthogonal to the span less the squares of the values of the first `c` vectors.

## Main definitions

* `CobordismGeneral.Generation.FramingSpace k n`, `framingSimplices`: the parameters.
* `CobordismGeneral.Generation.frameProjection`, `framingForm`: projection and standard form.
* `CobordismGeneral.Generation.timedRows`, `modelForm`: rows and form of a family of framings.
* `CobordismGeneral.Generation.standardFrame`, `framingLabel`: frame and label on the members.

## Main results

* `CobordismGeneral.Generation.timedRow_apply_row`: the time of a vector.
* `CobordismGeneral.Generation.modelBilin_eq_framingForm`: all vectors negative.
* `CobordismGeneral.Generation.modelForm_nondeg`: the form is nondegenerate where the rows vanish.
-/

open Set Matrix CobordismLow
open scoped Matrix

noncomputable section

namespace CobordismGeneral.Generation

section Framings

variable {k n : ℕ}

/-- The lists of `k` independent vectors of the frame coordinates. -/
abbrev FramingSpace (k n : ℕ) : Type := {B : Fin k → Coord n // LinearIndependent ℝ B}

/-- Their singular simplicial set, the parameters of a step. -/
abbrev framingSimplices (k n : ℕ) : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (FramingSpace k n))

variable (B : Fin k → Coord n)

/-- The products with the vectors of a list. -/
def framingRows (u : Coord n) : Fin k → ℝ := Matrix.of B *ᵥ u

/-- The Gram matrix of a list. -/
def gramMatrix : Matrix (Fin k) (Fin k) ℝ := Matrix.of B * (Matrix.of B)ᵀ

/-- A product with a vector of the list. -/
theorem framingRows_apply (u : Coord n) (i : Fin k) : framingRows B u i = B i ⬝ᵥ u := rfl

/-- It is Mathlib's Gram matrix of the vectors read in Euclidean space. -/
theorem gramMatrix_eq_gram : gramMatrix B = Matrix.gram ℝ fun i ↦ WithLp.toLp 2 (B i) := by
  ext i j
  simp [gramMatrix, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- The Gram matrix of independent vectors is invertible. -/
theorem isUnit_det_gramMatrix {B : Fin k → Coord n} (hB : LinearIndependent ℝ B) :
    IsUnit (gramMatrix B).det := by
  rw [gramMatrix_eq_gram, isUnit_iff_ne_zero, det_gram_ne_zero_iff_linearIndependent]
  exact hB.map' (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap (LinearEquiv.ker _)

/-- The matrix of the orthogonal projection onto the span. -/
def projectionMatrix : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of B)ᵀ * (gramMatrix B)⁻¹ * Matrix.of B

/-- The orthogonal projection onto the span of independent vectors. -/
def frameProjection : Coord n →ₗ[ℝ] Coord n := (projectionMatrix B).mulVecLin

/-- The projection matrix is symmetric. -/
theorem transpose_projectionMatrix : (projectionMatrix B)ᵀ = projectionMatrix B := by
  have hG : (gramMatrix B)ᵀ = gramMatrix B := by simp [gramMatrix]
  simp [projectionMatrix, transpose_nonsing_inv, hG, Matrix.mul_assoc]

/-- The projection is symmetric. -/
theorem dotProduct_frameProjection (u w : Coord n) :
    frameProjection B u ⬝ᵥ w = u ⬝ᵥ frameProjection B w := by
  simp only [frameProjection, mulVecLin_apply]
  conv_rhs => rw [dotProduct_mulVec, ← mulVec_transpose, transpose_projectionMatrix]

variable {B} (hB : LinearIndependent ℝ B)
include hB

/-- Projecting keeps the products with the vectors. -/
theorem framingRows_frameProjection (u : Coord n) :
    framingRows B (frameProjection B u) = framingRows B u := by
  simp only [framingRows, frameProjection, mulVecLin_apply, mulVec_mulVec, projectionMatrix]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← gramMatrix,
    mul_nonsing_inv _ (isUnit_det_gramMatrix hB), Matrix.one_mul]

/-- What is left after projecting is orthogonal to the vectors. -/
theorem dotProduct_sub_frameProjection (i : Fin k) (u : Coord n) :
    B i ⬝ᵥ (u - frameProjection B u) = 0 := by
  rw [dotProduct_sub, sub_eq_zero, ← framingRows_apply, ← framingRows_apply,
    framingRows_frameProjection hB]

/-- The projection is idempotent. -/
theorem frameProjection_idempotent (u : Coord n) :
    frameProjection B (frameProjection B u) = frameProjection B u := by
  have h : ∀ w, frameProjection B w =
      ((Matrix.of B)ᵀ * (gramMatrix B)⁻¹) *ᵥ framingRows B w := fun w ↦
    (mulVec_mulVec w ((Matrix.of B)ᵀ * (gramMatrix B)⁻¹) (Matrix.of B)).symm
  conv_lhs => rw [h, framingRows_frameProjection hB, ← h]

/-- The vectors are fixed. -/
theorem frameProjection_framing (i : Fin k) : frameProjection B (B i) = B i := by
  have hrow : (Matrix.of B)ᵀ *ᵥ Pi.single i 1 = B i := by ext l; simp
  calc frameProjection B (B i)
      = ((Matrix.of B)ᵀ * ((gramMatrix B)⁻¹ * gramMatrix B)) *ᵥ Pi.single i 1 := by
        rw [← hrow]
        simp only [frameProjection, projectionMatrix, gramMatrix, mulVecLin_apply, mulVec_mulVec,
          Matrix.mul_assoc]
    _ = B i := by rw [nonsing_inv_mul _ (isUnit_det_gramMatrix hB), Matrix.mul_one, hrow]

omit hB in
/-- The projection kills what is orthogonal to the vectors. -/
theorem frameProjection_eq_zero_of_rows {u : Coord n} (h : framingRows B u = 0) :
    frameProjection B u = 0 := by
  simp [frameProjection, projectionMatrix,
    show Matrix.of B *ᵥ u = 0 from h]

/-- The projection vanishes exactly on what is orthogonal to the vectors. -/
theorem frameProjection_eq_zero_iff {u : Coord n} :
    frameProjection B u = 0 ↔ framingRows B u = 0 :=
  ⟨fun h ↦ by rw [← framingRows_frameProjection hB, h]; simp [framingRows],
    frameProjection_eq_zero_of_rows⟩

omit hB in
/-- The values of the projection are combinations of the vectors. -/
theorem frameProjection_eq_sum (u : Coord n) :
    frameProjection B u = ∑ i, ((gramMatrix B)⁻¹ *ᵥ framingRows B u) i • B i := by
  rw [show frameProjection B u = (Matrix.of B)ᵀ *ᵥ ((gramMatrix B)⁻¹ *ᵥ framingRows B u) by
    simp only [frameProjection, projectionMatrix, framingRows, mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_assoc], mulVec_transpose, vecMul_eq_sum]
  rfl

/-- It is Mathlib's orthogonal projection to the span of the vectors read in Euclidean space. -/
theorem frameProjection_eq_starProjection (u : Coord n) :
    WithLp.toLp 2 (frameProjection B u) =
      (Submodule.span ℝ (Set.range fun i ↦ WithLp.toLp 2 (B i))).starProjection
        (WithLp.toLp 2 u) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · rw [frameProjection_eq_sum, WithLp.toLp_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [WithLp.toLp_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · refine (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [← WithLp.toLp_sub, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      exact dotProduct_sub_frameProjection hB i u
    | zero => exact inner_zero_left _
    | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul c _ _ h => rw [real_inner_smul_left, h, mul_zero]

/-- The image has the dimension of the list. -/
theorem finrank_range_frameProjection :
    Module.finrank ℝ (LinearMap.range (frameProjection B)) = k := by
  have e : LinearMap.range (frameProjection B) = Submodule.span ℝ (Set.range B) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨u, rfl⟩
      rw [frameProjection_eq_sum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      exact ⟨B i, frameProjection_framing hB i⟩
  rw [e, finrank_span_eq_card hB, Fintype.card_fin]

omit hB

variable (B)

/-- The matrix of the standard form. -/
def framingFormMatrix : Matrix (Fin n) (Fin n) ℝ :=
  1 - projectionMatrix B - (Matrix.of B)ᵀ * Matrix.of B

/-- The standard form: minus the squares of the products with the vectors, plus the square of the
length orthogonally to them. -/
def framingForm : Coord n →L[ℝ] Coord n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toLinearMap₂' ℝ (framingFormMatrix B)))

/-- The values of the standard form. -/
theorem framingForm_apply (u w : Coord n) :
    framingForm B u w =
      (u - frameProjection B u) ⬝ᵥ w - framingRows B u ⬝ᵥ framingRows B w := by
  have e : framingForm B u w = u ⬝ᵥ (framingFormMatrix B *ᵥ w) :=
    Matrix.toLinearMap₂'_apply' _ u w
  rw [e, framingFormMatrix, sub_mulVec, sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_sub,
    sub_dotProduct, dotProduct_frameProjection, ← mulVec_mulVec,
    dotProduct_mulVec u (Matrix.of B)ᵀ, vecMul_transpose]
  rfl

/-- The standard form is symmetric. -/
theorem framingForm_comm (u w : Coord n) : framingForm B u w = framingForm B w u := by
  simp only [framingForm_apply, sub_dotProduct]
  rw [dotProduct_frameProjection, dotProduct_comm u, dotProduct_comm (frameProjection B w),
    dotProduct_comm w u, dotProduct_comm (framingRows B w)]

variable {B}

/-- The standard form is the square of the length orthogonally to the vectors. -/
theorem framingForm_self_of_rows {u : Coord n} (h : framingRows B u = 0) :
    framingForm B u u = u ⬝ᵥ u := by
  simp [framingForm_apply, h, frameProjection_eq_zero_of_rows h]

/-- The standard form is minus the squares of the products on the span. -/
theorem framingForm_self_of_mem {u : Coord n} (h : frameProjection B u = u) :
    framingForm B u u = -(framingRows B u ⬝ᵥ framingRows B u) := by
  simp [framingForm_apply, h]

variable {X : Type*} [TopologicalSpace X] {f : X → Fin k → Coord n}

/-- The inverse Gram matrix is continuous in independent vectors. -/
theorem continuous_inv_gramMatrix (hf : Continuous f) (hi : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous fun x ↦ (gramMatrix (f x))⁻¹ :=
  continuous_iff_continuousAt.2 fun x ↦
    ContinuousAt.comp (g := fun G : Matrix (Fin k) (Fin k) ℝ ↦ G⁻¹)
      (continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (isUnit_det_gramMatrix (hi x)).ne_zero))
      (hf.matrixOf.matrix_mul hf.matrixOf.matrix_transpose).continuousAt

/-- The projection matrix is continuous in independent vectors. -/
theorem continuous_projectionMatrix (hf : Continuous f) (hi : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous fun x ↦ projectionMatrix (f x) :=
  (hf.matrixOf.matrix_transpose.matrix_mul (continuous_inv_gramMatrix hf hi)).matrix_mul
    hf.matrixOf

/-- The projection is continuous in independent vectors. -/
theorem continuous_frameProjection (hf : Continuous f) (hi : ∀ x, LinearIndependent ℝ (f x))
    {u : X → Coord n} (hu : Continuous u) : Continuous fun x ↦ frameProjection (f x) (u x) :=
  (continuous_projectionMatrix hf hi).matrix_mulVec hu

/-- The standard form is continuous in independent vectors. -/
theorem continuous_framingForm (hf : Continuous f) (hi : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous fun x ↦ framingForm (f x) := by
  refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun w ↦ ?_
  simp only [framingForm_apply, sub_dotProduct]
  refine ((continuous_const (y := u)).dotProduct continuous_const).sub ?_ |>.sub ?_
  · exact (continuous_frameProjection hf hi continuous_const).dotProduct continuous_const
  · exact (hf.matrixOf.matrix_mulVec continuous_const).dotProduct
      (hf.matrixOf.matrix_mulVec continuous_const)

end Framings

variable {d k n : ℕ}

/-- A complete framing spans everything. -/
theorem frameProjection_eq_self {B : Fin k → Coord n} (hB : LinearIndependent ℝ B) (h : k = n)
    (u : Coord n) : frameProjection B u = u := by
  subst h
  have hu : IsUnit (Matrix.of B) := linearIndependent_rows_iff_isUnit.1 hB
  exact (mulVec_injective_iff_isUnit.2 hu) (framingRows_frameProjection hB u)

/-- The combinations of a framing with given values on its vectors, linearly in the values. -/
theorem exists_framingSection {B : Fin k → Coord n} (hB : LinearIndependent ℝ B) :
    ∃ f : (Fin k → ℝ) →ₗ[ℝ] Coord n,
      ∀ x, (∀ a, B a ⬝ᵥ f x = x a) ∧ frameProjection B (f x) = f x := by
  refine ⟨frameProjection B ∘ₗ ((Matrix.of B)ᵀ * (gramMatrix B)⁻¹).mulVecLin,
    fun x ↦ ⟨fun a ↦ ?_, frameProjection_idempotent hB _⟩⟩
  rw [← framingRows_apply, LinearMap.comp_apply, framingRows_frameProjection hB, framingRows,
    mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← gramMatrix,
    mul_nonsing_inv _ (isUnit_det_gramMatrix hB), one_mulVec]

/-- Some vector of the span takes any given values on independent vectors. -/
theorem exists_framingRows_eq {B : Fin k → Coord n} (hB : LinearIndependent ℝ B)
    (w : Fin k → ℝ) : ∃ v, frameProjection B v = v ∧ framingRows B v = w :=
  let ⟨f, hf⟩ := exists_framingSection hB
  ⟨f w, (hf w).2, funext (hf w).1⟩

/-- The rows of the lower times: the vector `i` gives the time `j` with `j + k = d + i`, and the
lower times reached by none are zero. -/
def timedRow (B : Fin k → Coord (d + 1)) : Coord (d + 1) →L[ℝ] Coord d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u j ↦ if h : d ≤ j + k then B ⟨j + k - d, by omega⟩ ⬝ᵥ u else 0
      map_add' := fun u v ↦ funext fun j ↦ by by_cases h : d ≤ j + k <;> simp [h]
      map_smul' := fun c u ↦ funext fun j ↦ by by_cases h : d ≤ j + k <;> simp [h] }

/-- The value of a row. -/
theorem timedRow_apply (B : Fin k → Coord (d + 1)) (u : Coord (d + 1)) (j : Fin d) :
    timedRow B u j = if h : d ≤ j + k then B ⟨j + k - d, by omega⟩ ⬝ᵥ u else 0 :=
  rfl

/-- The time of the vector `i` is its value. -/
theorem timedRow_apply_row (B : Fin k → Coord (d + 1)) (u : Coord (d + 1)) {j : Fin d}
    {i : Fin k} (h : (j : ℕ) + k = d + i) : timedRow B u j = B i ⬝ᵥ u := by
  rw [timedRow_apply, dif_pos (by omega)]
  exact congrArg (fun i : Fin k ↦ B i ⬝ᵥ u) (Fin.ext (show (j : ℕ) + k - d = i by omega))

/-- The lower times without a vector are zero. -/
theorem timedRow_apply_untimed (B : Fin k → Coord (d + 1)) (u : Coord (d + 1)) {j : Fin d}
    (h : (j : ℕ) + k < d) : timedRow B u j = 0 := by
  rw [timedRow_apply, dif_neg (by omega)]

/-- The standard form with the first `c` vectors negative. -/
def modelBilin (c : ℕ) (B : Fin k → Coord n) : Coord n →L[ℝ] Coord n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <| LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun u v ↦ (u - frameProjection B u) ⬝ᵥ v -
      ∑ i : Fin k, if (i : ℕ) < c then (B i ⬝ᵥ u) * (B i ⬝ᵥ v) else 0)
      (fun u u' v ↦ by
        simp only [map_add, add_sub_add_comm, add_dotProduct, dotProduct_add, add_mul,
          ite_add_zero, Finset.sum_add_distrib])
      (fun a u v ↦ by
        simp only [map_smul, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_sub,
          Finset.mul_sum, mul_ite, mul_zero, mul_assoc])
      (fun u v v' ↦ by
        simp only [add_sub_add_comm, dotProduct_add, mul_add,
          ite_add_zero, Finset.sum_add_distrib])
      fun a u v ↦ by
        simp only [dotProduct_smul, smul_eq_mul, mul_sub, Finset.mul_sum, mul_ite, mul_zero,
          mul_left_comm])

/-- The value of the standard form. -/
@[simp]
theorem modelBilin_apply (c : ℕ) (B : Fin k → Coord n) (u v : Coord n) :
    modelBilin c B u v = (u - frameProjection B u) ⬝ᵥ v -
      ∑ i : Fin k, if (i : ℕ) < c then (B i ⬝ᵥ u) * (B i ⬝ᵥ v) else 0 :=
  rfl

/-- The standard form is symmetric. -/
theorem modelBilin_comm (c : ℕ) (B : Fin k → Coord n) (u v : Coord n) :
    modelBilin c B u v = modelBilin c B v u := by
  simp only [modelBilin_apply, sub_dotProduct, mul_comm (B _ ⬝ᵥ u)]
  rw [dotProduct_frameProjection, dotProduct_comm u v, dotProduct_comm u]

/-- With all vectors negative it is the form of the framing. -/
theorem modelBilin_eq_framingForm {c : ℕ} (hc : k ≤ c) (B : Fin k → Coord n) :
    modelBilin c B = framingForm B :=
  ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
    simp only [modelBilin_apply, framingForm_apply, dotProduct, framingRows_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ if_pos (i.2.trans_le hc)

variable {P : Type} [TopologicalSpace P] (B : C(P, FramingSpace k (d + 1)))

/-- The vectors of a family of framings move continuously. -/
theorem continuous_framingVector (i : Fin k) : Continuous fun p ↦ (B p).1 i :=
  (continuous_apply i).comp (continuous_subtype_val.comp B.continuous)

/-- The rows of a family of framings. -/
def timedRows : Rows P d :=
  ⟨fun p ↦ timedRow (B p).1, continuous_clm_apply.2 fun u ↦ continuous_pi fun j ↦ by
    simp only [timedRow_apply]
    split_ifs
    · exact (continuous_framingVector B _).dotProduct continuous_const
    · exact continuous_const⟩

/-- The form of a family of framings, the first `c` vectors negative. -/
def modelForm (c : ℕ) : Forms P d :=
  ⟨fun p ↦ modelBilin c (B p).1,
    continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ by
      simp only [modelBilin_apply]
      refine ((continuous_const.sub (continuous_frameProjection
        (continuous_subtype_val.comp B.continuous) (fun p ↦ (B p).2)
          continuous_const)).dotProduct continuous_const).sub
        (continuous_finsetSum _ fun i _ ↦ ?_)
      split_ifs
      · exact ((continuous_framingVector B i).dotProduct continuous_const).mul
          ((continuous_framingVector B i).dotProduct continuous_const)
      · exact continuous_const⟩

/-- The rows at a parameter. -/
@[simp]
theorem timedRows_apply (p : P) : timedRows B p = timedRow (B p).1 := rfl

/-- The form at a parameter. -/
@[simp]
theorem modelForm_apply (c : ℕ) (p : P) : modelForm B c p = modelBilin c (B p).1 := rfl

/-- **The form is nondegenerate where the rows vanish.** -/
theorem modelForm_nondeg {c : ℕ} (hk : k ≤ d + 1) (hc : k = d + 1 → 1 ≤ c) (p : P)
    (u : Coord (d + 1)) (hu : timedRows B p u = 0) (hf : modelForm B c p u u = 0) : u = 0 := by
  have hrow : ∀ i : Fin k, k ≤ d + i → (B p).1 i ⬝ᵥ u = 0 := fun i hi ↦ by
    rw [← timedRow_apply_row (B p).1 u (j := ⟨d + i - k, by omega⟩) (by simp; omega)]
    exact congrFun hu _
  rw [modelForm_apply, modelBilin_apply] at hf
  rcases hk.lt_or_eq with hlt | heq
  · have h0 : ∀ i, (B p).1 i ⬝ᵥ u = 0 := fun i ↦ hrow i (by omega)
    have h0' : frameProjection (B p).1 u = 0 := frameProjection_eq_zero_of_rows (funext h0)
    simpa [h0, h0'] using hf
  · have h0 : ∀ i : Fin k, (i : ℕ) ≠ 0 → (B p).1 i ⬝ᵥ u = 0 := fun i hi ↦ hrow i (by omega)
    let z : Fin k := ⟨0, by omega⟩
    rw [frameProjection_eq_self (B p).2 heq, sub_self, zero_dotProduct, zero_sub, neg_eq_zero,
      Finset.sum_eq_single z (fun i _ hi ↦ by
        simp [h0 i fun h ↦ hi (Fin.ext h)]) (by simp), if_pos (show (z : ℕ) < c from hc heq),
      mul_self_eq_zero] at hf
    have h0' : ∀ i, (B p).1 i ⬝ᵥ u = 0 := fun i ↦ by
      by_cases h : (i : ℕ) = 0
      · rwa [show i = z from Fin.ext h]
      · exact h0 i h
    rw [← frameProjection_eq_self (B p).2 heq u, frameProjection_eq_zero_of_rows (funext h0')]

/-- The standard frame on the points of the members. -/
def standardFrame (d : ℕ) (P : Type) [TopologicalSpace P] :
    C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1)) :=
  ContinuousMap.const _ fun j ↦ Pi.single j 1

/-- The standard frame is independent. -/
theorem linearIndependent_standardFrame (q : Coord (d + 1) × P) :
    LinearIndependent ℝ (standardFrame d P q) :=
  (funext fun j ↦ by simp [standardFrame] :
    ⇑(Pi.basisFun ℝ (Fin (d + 1))) = standardFrame d P q) ▸
      (Pi.basisFun ℝ (Fin (d + 1))).linearIndependent

/-- The labels of a framing: its vectors, then zero. -/
def framingLabel : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1)) :=
  ⟨fun q i ↦ if h : (i : ℕ) < k then (B q.2).1 ⟨i, h⟩ else 0, continuous_pi fun i ↦ by
    by_cases h : (i : ℕ) < k
    · simpa [h, Function.comp_def] using
        (continuous_framingVector B ⟨i, h⟩).comp continuous_snd
    · simpa [h] using continuous_const⟩

end CobordismGeneral.Generation

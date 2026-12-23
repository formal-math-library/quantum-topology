/-
Completing the bases of hyperplanes to positive bases of Euclidean space.
-/
import Canon.Lemmas.Matrix.DetPosBlock
import Canon.Lemmas.Matrix.DetPosMul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Completing bases of hyperplanes

The basis of a hyperplane of `ℝ^(m + 1)` is completed by one of the two unit normal vectors to a
positive basis.

## Main definitions

* `FieldTheoryResults.FramedCurves.columns v`: the matrix with the columns `v`.
* `FieldTheoryResults.FramedCurves.cross V`: the cross product of `m` vectors.
* `FieldTheoryResults.FramedCurves.completion V`: the completed basis, as a matrix.

## Main results

* `FieldTheoryResults.FramedCurves.completion_mem`
* `FieldTheoryResults.FramedCurves.completion_recombine`
* `FieldTheoryResults.FramedCurves.completion_map`
-/

open Set Function Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {m : ℕ}

/-- The matrix with the columns `v`. -/
def columns (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c => v c r

/-- The vectors are independent if and only if the determinant does not vanish. -/
theorem det_columns_ne_zero_iff {v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))} :
    (columns v).det ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).toLinearMap.linearIndependent_iff
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).ker

variable {V W : Fin m → EuclideanSpace ℝ (Fin (m + 1))}

/-- The cross product of `m` vectors of `ℝ^(m + 1)`. -/
def cross (V : Fin m → EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun l => (columns (Fin.cons (EuclideanSpace.single l 1) V)).det

theorem inner_cross (w : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪cross V, w⟫ = (columns (Fin.cons w V)).det := by
  have h : ∀ w, (columns (Fin.cons w V)).det = ∑ i : Fin (m + 1), (-1) ^ (i : ℕ) * w i *
      ((Matrix.of fun r c => V c r).submatrix i.succAbove id).det := fun w => by
    rw [det_succ_column_zero]
    rfl
  rw [PiLp.inner_apply, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [cross, h, PiLp.single_apply]
  simp
  ring

/-- The cross product is orthogonal to the vectors. -/
theorem inner_cross_apply (j : Fin m) : ⟪cross V, V j⟫ = 0 := by
  rw [inner_cross]
  exact det_zero_of_column_eq (Fin.succ_ne_zero j).symm fun r => rfl

theorem cross_ne_zero (hV : LinearIndependent ℝ V) : cross V ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ (range V) := by
    by_contra! h
    have h1 := finrank_span_eq_card hV
    rw [Submodule.eq_top_iff'.2 h, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
    omega
  intro h0
  refine det_columns_ne_zero_iff.2 (linearIndependent_finCons.2 ⟨hV, hw⟩) ?_
  rw [← inner_cross, h0, inner_zero_left]

/-- A vector that is orthogonal to the hyperplane has a component along the cross product. -/
theorem inner_cross_ne_zero (hV : LinearIndependent ℝ V) {u : EuclideanSpace ℝ (Fin (m + 1))}
    (hu : u ≠ 0) (h : ∀ j, ⟪u, V j⟫ = 0) : ⟪cross V, u⟫ ≠ 0 := by
  rw [inner_cross, det_columns_ne_zero_iff]
  refine linearIndependent_finCons.2 ⟨hV, fun hu' => hu ?_⟩
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 (Submodule.span_induction (p := fun x _ => ⟪u, x⟫ = 0) ?_
    (inner_zero_right u) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
    (fun c x _ hx => by rw [real_inner_smul_right, hx, mul_zero]) hu')
  rintro _ ⟨j, rfl⟩
  exact h j

theorem continuous_cross : Continuous (cross (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => Continuous.matrix_det ?_)
  refine continuous_pi fun r => continuous_pi fun c => ?_
  refine Fin.cases continuous_const (fun j => ?_) c
  exact (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous.comp
    (continuous_apply j)

/-- The vectors, completed to a positive basis by a unit normal vector. -/
def completion (V : Fin m → EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  columns (Fin.cons (‖cross V‖⁻¹ • cross V) V)

theorem completion_mem (hV : LinearIndependent ℝ V) : completion V ∈ DetPos (Fin (m + 1)) := by
  have h := norm_pos_iff.2 (cross_ne_zero hV)
  show 0 < (columns _).det
  rw [← inner_cross, real_inner_smul_right, real_inner_self_eq_norm_sq]
  positivity

theorem continuousOn_completion :
    ContinuousOn (completion (m := m)) {V | LinearIndependent ℝ V} := by
  refine continuousOn_pi.2 fun r => continuousOn_pi.2 fun c => ?_
  have hr := (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous
  refine hr.comp_continuousOn (Fin.cases ?_ (fun j => (continuous_apply j).continuousOn) c)
  exact (continuous_cross.norm.continuousOn.inv₀ fun V hV => norm_ne_zero_iff.2
    (cross_ne_zero hV)).smul continuous_cross.continuousOn

/-- The linear combinations of the vectors `W` with the coefficients `K`. -/
def recombine (W : Fin m → EuclideanSpace ℝ (Fin (m + 1))) (K : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i, K i j • W i

variable {K : Matrix (Fin m) (Fin m) ℝ}

theorem columns_cons_recombine (w : EuclideanSpace ℝ (Fin (m + 1))) :
    columns (Fin.cons w (recombine W K)) = columns (Fin.cons w W) * succBlock K := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun j => ?_) c
  · simp [columns]
  · simp [columns, recombine, mul_comm]

theorem cross_recombine : cross (recombine W K) = K.det • cross W := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_cross, columns_cons_recombine, Matrix.det_mul, Matrix.det_succBlock,
    real_inner_smul_left, inner_cross, mul_comm]

theorem completion_recombine (hK : K ∈ DetPos (Fin m)) :
    completion (recombine W K) = completion W * succBlock K := by
  have hK' : 0 < K.det := hK
  rw [completion, completion, ← columns_cons_recombine, cross_recombine, norm_smul, smul_smul,
    mul_inv, Real.norm_of_nonneg hK'.le, mul_right_comm, inv_mul_cancel₀ hK'.ne', one_mul]

theorem linearIndependent_recombine (hW : LinearIndependent ℝ W) (hK : K.det ≠ 0) :
    LinearIndependent ℝ (recombine W K) := by
  have h : (columns (Fin.cons (cross W) (recombine W K))).det ≠ 0 := by
    rw [columns_cons_recombine, Matrix.det_mul, Matrix.det_succBlock, ← inner_cross]
    exact mul_ne_zero (inner_self_ne_zero.2 (cross_ne_zero hW)) hK
  exact (linearIndependent_finCons.1 (det_columns_ne_zero_iff.1 h)).1

theorem inner_recombine {u : EuclideanSpace ℝ (Fin (m + 1))} (h : ∀ j, ⟪u, W j⟫ = 0) (j : Fin m) :
    ⟪u, recombine W K j⟫ = 0 := by
  simp [recombine, inner_sum, real_inner_smul_right, h]

/-- The coefficients of the vectors `V` in the basis `W` of the same hyperplane. -/
def transition (V W : Fin m → EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin m) (Fin m) ℝ :=
  ((completion W)⁻¹ * completion V).submatrix Fin.succ Fin.succ

/-- Two positive bases of one hyperplane differ by a matrix of positive determinant. -/
theorem recombine_transition {u : EuclideanSpace ℝ (Fin (m + 1))} (hW : LinearIndependent ℝ W)
    (hVu : ∀ j, ⟪u, V j⟫ = 0) (hWu : ∀ j, ⟪u, W j⟫ = 0)
    (hV' : 0 < ⟪cross V, u⟫) (hW' : 0 < ⟪cross W, u⟫) :
    transition V W ∈ DetPos (Fin m) ∧ recombine W (transition V W) = V := by
  have hu : u ≠ 0 := fun h => by simp [h] at hV'
  have hspan : Submodule.span ℝ (range W) = (ℝ ∙ u)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hWu j)
    · have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
      rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at h1
      rw [finrank_span_eq_card hW, Fintype.card_fin]
      omega
  have hK : ∀ j, ∃ c : Fin m → ℝ, ∑ i, c i • W i = V j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hspan ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hVu j))
  choose c hc using hK
  let K : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => c j i
  have hKV : recombine W K = V := funext hc
  have hKp : K ∈ DetPos (Fin m) := by
    rw [← hKV, cross_recombine, real_inner_smul_left] at hV'
    exact pos_of_mul_pos_left hV' hW'.le
  have h : transition V W = K := by
    have h1 : IsUnit (completion W).det := (ne_of_gt (completion_mem hW)).isUnit
    rw [transition, ← hKV, completion_recombine hKp, Matrix.nonsing_inv_mul_cancel_left _ _ h1]
    rfl
  rw [h]
  exact ⟨hKp, hKV⟩

theorem recombine_one : recombine W 1 = W := by
  funext j
  simp [recombine, Matrix.one_apply]

theorem transition_self (hW : LinearIndependent ℝ W) : transition W W = 1 := by
  have h : IsUnit (completion W).det := (ne_of_gt (completion_mem hW)).isUnit
  rw [transition, Matrix.nonsing_inv_mul _ h, Matrix.submatrix_one _ (Fin.succ_injective m)]

section Rotation

variable {O : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

theorem columns_map (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) :
    columns (fun j => toEuclideanLin O (v j)) = O * columns v := by
  ext r c
  simp [columns, Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The cross product of rotated or reflected vectors. -/
theorem cross_map (hO : O ∈ orthogonalGroup (Fin (m + 1)) ℝ) :
    cross (fun j => toEuclideanLin O (V j)) = O.det • toEuclideanLin O (cross V) := by
  refine ext_inner_right ℝ fun w => ?_
  have hO' : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).1 hO
  have h1 : toEuclideanLin O (toEuclideanLin Oᵀ w) = w := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hO', toLpLin_one, LinearMap.id_apply]
  have h2 : (Fin.cons w fun j => toEuclideanLin O (V j) : Fin (m + 1) → _) =
      fun j => toEuclideanLin O ((Fin.cons (toEuclideanLin Oᵀ w) V : Fin (m + 1) → _) j) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact h1.symm
    · rfl
  rw [inner_cross, h2, columns_map, det_mul, ← inner_cross, real_inner_smul_left]
  congr 1
  have := LinearMap.adjoint_inner_right (toEuclideanLin O) (cross V) w
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial] at this
  exact this

/-- Rotations and reflections keep lengths. -/
theorem norm_toEuclideanLin (hO : O ∈ orthogonalGroup (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖toEuclideanLin O x‖ = ‖x‖ := by
  have h : ⟪toEuclideanLin O x, toEuclideanLin O x⟫ = ⟪x, x⟫ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, conjTranspose_eq_transpose_of_trivial,
      (mem_orthogonalGroup_iff' _ ℝ).1 hO, toLpLin_one, LinearMap.id_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The completion of a rotated basis is rotated. -/
theorem completion_map (hO : O ∈ specialOrthogonalGroup (Fin (m + 1)) ℝ) :
    completion (fun j => toEuclideanLin O (V j)) = O * completion V := by
  obtain ⟨hO', hd⟩ := mem_specialOrthogonalGroup_iff.1 hO
  rw [completion, completion, ← columns_map, cross_map hO', hd, one_smul, norm_toEuclideanLin hO']
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (map_smul _ _ _).symm
  · rfl

end Rotation

section Continuity

variable {X : Type*} [TopologicalSpace X] {f g : X → Fin m → EuclideanSpace ℝ (Fin (m + 1))}

theorem continuous_recombine (hf : Continuous f) {K : X → Matrix (Fin m) (Fin m) ℝ}
    (hK : Continuous K) : Continuous fun x => recombine (f x) (K x) :=
  continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    (hK.matrix_elem i j).smul ((continuous_apply i).comp hf)

theorem continuous_transition (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x, LinearIndependent ℝ (f x)) (hg' : ∀ x, LinearIndependent ℝ (g x)) :
    Continuous fun x => transition (f x) (g x) := by
  have hg₁ := continuousOn_completion.comp_continuous hg hg'
  have h : Continuous fun x => (completion (g x))⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hg₁.matrix_det.inv₀ fun x => ne_of_gt (completion_mem (hg' x))).smul hg₁.matrix_adjugate
  exact (h.matrix_mul (continuousOn_completion.comp_continuous hf hf')).matrix_submatrix _ _

end Continuity

end FieldTheoryResults.FramedCurves

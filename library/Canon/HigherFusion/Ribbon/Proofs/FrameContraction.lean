import Canon.HigherFusion.Ribbon.Proofs.FramePathPictures
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal

/-!
# Paths of frames that end at rotations contract

A matrix of positive determinant moves, through such matrices, to the Gram–Schmidt
orthonormalisation of its rows, which is a rotation, and a rotation stays in place.  So every
family of paths from the identity to rotations is joined to the constant one by a family of such
paths, chosen by one formula: the path is run up to an intermediate time and then retracted.

## Main definitions

* `HigherFusion.frameRetraction`: the retraction.
* `HigherFusion.FramePath.contract`: the contraction of a family of paths.

## Main results

* `HigherFusion.FramePath.contract_comap`, `HigherFusion.FramePath.contract_one`,
  `HigherFusion.FramePath.contract_zero`
-/

open scoped Matrix
open InnerProductSpace Manifold.ClosedBall Set

noncomputable section

namespace HigherFusion

/-- The rows of a matrix, as a tuple of vectors. -/
def matrixRows (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  fun i => WithLp.toLp 2 (A i)

/-- The rows of a matrix of positive determinant form a positive frame. -/
theorem matrixRows_mem {A : Matrix (Fin 3) (Fin 3) ℝ} :
    matrixRows A ∈ PositiveFrames 3 ↔ 0 < A.det := by
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (matrixRows A) ↔ _
  have h : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (matrixRows A) = Aᵀ := by
    ext i j
    simp [Module.Basis.toMatrix_apply, matrixRows]
  rw [Module.Basis.det_apply, h, Matrix.det_transpose]

/-- The matrix with given rows. -/
def rowsMatrix (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => w i j

/-- The rows and the matrix determine each other. -/
theorem matrixRows_rowsMatrix (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    matrixRows (rowsMatrix w) = w :=
  funext fun _ => rfl

/-- The retraction at a time. -/
def frameRetraction (A : Matrix (Fin 3) (Fin 3) ℝ) (τ : unitInterval) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  rowsMatrix ((1 - (τ : ℝ)) • matrixRows A + (τ : ℝ) • gramSchmidtNormed ℝ (matrixRows A))

/-- The retraction starts at the matrix. -/
theorem frameRetraction_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : frameRetraction A 0 = A := by
  ext i j
  simp [frameRetraction, rowsMatrix, matrixRows]

/-- The retraction keeps the determinant positive. -/
theorem det_frameRetraction_pos {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det)
    (τ : unitInterval) : 0 < (frameRetraction A τ).det := by
  rw [← matrixRows_mem, frameRetraction, matrixRows_rowsMatrix]
  exact PositiveFrames.lineMap_gramSchmidtNormed_mem (matrixRows_mem.2 hA) τ.2.1 τ.2.2

/-- The retraction is continuous on the matrices of positive determinant. -/
theorem continuousOn_frameRetraction :
    ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × unitInterval => frameRetraction p.1 p.2)
      {p | 0 < p.1.det} := by
  have hr : Continuous matrixRows := continuous_pi fun i =>
    (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp' (continuous_apply i)
  have hw : Continuous rowsMatrix := continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp' ((PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ).comp'
      (continuous_apply i))
  have ht : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp' continuous_snd
  have hg : ContinuousOn (fun p : Matrix (Fin 3) (Fin 3) ℝ × unitInterval =>
      gramSchmidtNormed ℝ (matrixRows p.1)) {p | 0 < p.1.det} :=
    continuousOn_pi.2 fun i => (continuousOn_gramSchmidtNormed_linearIndependent i).comp
      (hr.comp' continuous_fst).continuousOn fun p hp =>
        (PositiveFrames.linearIndependent_and_span_eq_top (matrixRows_mem.2 hp)).1
  exact hw.comp_continuousOn (((continuous_const.sub ht).smul
    (hr.comp' continuous_fst)).continuousOn.add (ht.continuousOn.smul hg))

/-- At the end of the retraction the matrix is orthogonal, of determinant one. -/
theorem exists_rotation_frameRetraction_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : 0 < A.det) :
    ∃ g : Matrix.rotationGroup 3, rotationMatrix g = frameRetraction A 1 := by
  set B := frameRetraction A 1
  have ho : B * B.transpose = 1 := by
    have h := gramSchmidtNormed_orthonormal (𝕜 := ℝ)
      (PositiveFrames.linearIndependent_and_span_eq_top (matrixRows_mem.2 hA)).1
    rw [orthonormal_iff_ite] at h
    ext i j
    have := h j i
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simp [B, Matrix.mul_apply, frameRetraction, rowsMatrix, Matrix.one_apply, this, eq_comm]
  have hd : B.det = 1 := by
    have h2 : B.det * B.det = 1 := by
      have := congrArg Matrix.det ho
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith [det_frameRetraction_pos hA 1]
  exact ⟨⟨⟨B, (Matrix.mem_orthogonalGroup_iff _ _).2 ho⟩, hd⟩, rfl⟩

/-- A rotation stays in place. -/
theorem frameRetraction_rotationMatrix (g : Matrix.rotationGroup 3) (τ : unitInterval) :
    frameRetraction (rotationMatrix g) τ = rotationMatrix g := by
  have ho : rotationMatrix g * (rotationMatrix g).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).1 g.1.2
  have hw : Orthonormal ℝ (matrixRows (rotationMatrix g)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have := congrArg (fun M => M j i) ho
    simpa [PiLp.inner_apply, matrixRows, Matrix.mul_apply, Matrix.one_apply, mul_comm,
      eq_comm] using this
  have hg : gramSchmidtNormed ℝ (matrixRows (rotationMatrix g)) = matrixRows (rotationMatrix g) :=
    funext fun i => by
      rw [gramSchmidtNormed_eq_inv_norm_smul, gramSchmidt_of_orthogonal ℝ hw.2, hw.1 i, inv_one,
        one_smul]
  rw [frameRetraction, hg, ← add_smul, sub_add_cancel, one_smul]
  ext i j
  rfl

namespace FramePath

variable {l m : ℕ}

open HigherBord

/-- The time up to which a path is run at a stage. -/
def runTime (u t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one
    (min (2 * (u : ℝ)) 1 * min ((3 - max (2 * (u : ℝ)) 1) * (t : ℝ)) 1)

/-- The time of the retraction at a stage. -/
def retractTime (u t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one ((3 - max (2 * (u : ℝ)) 1) * (t : ℝ) - 1)

/-- The value at a stage and a time. -/
def contractFrame (p : FramePath l) (s : ExtSimplex l) (u t : unitInterval) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  frameRetraction (p.frame (s, runTime u t)) (retractTime u t)

/-- The values are continuous. -/
theorem continuous_contractFrame (p : FramePath l) :
    Continuous fun y : ExtSimplex l × unitInterval × unitInterval =>
      contractFrame p y.1 y.2.1 y.2.2 := by
  have hu : Continuous fun y : ExtSimplex l × unitInterval × unitInterval => (y.2.1 : ℝ) := by
    fun_prop
  have ht : Continuous fun y : ExtSimplex l × unitInterval × unitInterval => (y.2.2 : ℝ) := by
    fun_prop
  have hR : Continuous fun y : ExtSimplex l × unitInterval × unitInterval =>
      runTime y.2.1 y.2.2 := by
    unfold runTime
    exact continuous_projIcc.comp' (by fun_prop)
  have hT : Continuous fun y : ExtSimplex l × unitInterval × unitInterval =>
      retractTime y.2.1 y.2.2 := by
    unfold retractTime
    exact continuous_projIcc.comp' (by fun_prop)
  have hf : Continuous fun y : ExtSimplex l × unitInterval × unitInterval =>
      p.frame (y.1, runTime y.2.1 y.2.2) := p.frame.continuous.comp' (continuous_fst.prodMk hR)
  have hp : Continuous fun y : ExtSimplex l × unitInterval × unitInterval =>
      ((p.frame (y.1, runTime y.2.1 y.2.2), retractTime y.2.1 y.2.2) :
        Matrix (Fin 3) (Fin 3) ℝ × unitInterval) := hf.prodMk hT
  exact ContinuousOn.comp_continuous
    (f := fun y : ExtSimplex l × unitInterval × unitInterval =>
      ((p.frame (y.1, runTime y.2.1 y.2.2), retractTime y.2.1 y.2.2) :
        Matrix (Fin 3) (Fin 3) ℝ × unitInterval))
    continuousOn_frameRetraction hp fun y => p.det_pos _ _

/-- The values, as a continuous map. -/
def contractMap (p : FramePath l) :
    C(ExtSimplex l × unitInterval × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨fun y => contractFrame p y.1 y.2.1 y.2.2, continuous_contractFrame p⟩

/-- The value of the continuous map. -/
theorem contractMap_apply (p : FramePath l) (s : ExtSimplex l) (u t : unitInterval) :
    contractMap p (s, u, t) = contractFrame p s u t :=
  rfl

/-- Every stage starts at the identity. -/
theorem contractFrame_zero_right (p : FramePath l) (s : ExtSimplex l) (u : unitInterval) :
    contractFrame p s u 0 = 1 := by
  have h1 : runTime u 0 = 0 := Subtype.ext (by simp [runTime, projIcc])
  have h2 : retractTime u 0 = 0 := Subtype.ext (by simp [retractTime, projIcc])
  rw [contractFrame, h1, h2, frameRetraction_zero, p.frame_zero]

/-- Every stage ends at a rotation. -/
theorem exists_contractFrame_one (p : FramePath l) (s : ExtSimplex l) (u : unitInterval) :
    ∃ g, rotationMatrix g = contractFrame p s u 1 := by
  rcases le_total (2 * (u : ℝ)) 1 with h | h
  · have : retractTime u 1 = 1 := Subtype.ext (by
      norm_num [retractTime, max_eq_right h, projIcc])
    rw [contractFrame, this]
    exact exists_rotation_frameRetraction_one (p.det_pos _ _)
  · have h1 : runTime u 1 = 1 := Subtype.ext (by
      have hu := u.2.2
      have : (1 : ℝ) ≤ 3 - 2 * (u : ℝ) := by linarith
      simp [runTime, max_eq_left h, min_eq_right h, min_eq_right this, projIcc])
    exact ⟨p.rot s, by rw [contractFrame, h1, p.frame_one, frameRetraction_rotationMatrix]⟩

/-- Stage zero is constant. -/
theorem contractFrame_zero (p : FramePath l) (s : ExtSimplex l) (t : unitInterval) :
    contractFrame p s 0 t = 1 := by
  have h1 : runTime 0 t = 0 := Subtype.ext (by simp [runTime, projIcc])
  rw [contractFrame, h1, p.frame_zero]
  exact frameRetraction_rotationMatrix 1 _

/-- Stage one is the path. -/
theorem contractFrame_one (p : FramePath l) (s : ExtSimplex l) (t : unitInterval) :
    contractFrame p s 1 t = p.frame (s, t) := by
  have h1 : runTime 1 t = t := Subtype.ext (by
    have ht0 := t.2.1
    have ht1 := t.2.2
    norm_num [runTime, projIcc]
    rw [min_eq_left ht1, max_eq_right ht0])
  have h2 : retractTime 1 t = 0 := Subtype.ext (by
    have := t.2.2
    norm_num [retractTime, projIcc]
    linarith)
  rw [contractFrame, h1, h2, frameRetraction_zero]

/-- The stages given by a map on the parameters, as a continuous map. -/
def contractStages (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l))
    (u : C(ExtSimplex m, unitInterval)) :
    C(ExtSimplex m × unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  (contractMap p).comp ((a.comp ContinuousMap.fst).prodMk
    ((u.comp ContinuousMap.fst).prodMk ContinuousMap.snd))

/-- The value of the stages. -/
theorem contractStages_apply (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l))
    (u : C(ExtSimplex m, unitInterval)) (σ : ExtSimplex m) (t : unitInterval) :
    contractStages p a u (σ, t) = contractFrame p (a σ) (u σ) t :=
  rfl

/-- The ends of the stages are rotations. -/
theorem exists_contractStages_one (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l))
    (u : C(ExtSimplex m, unitInterval)) (σ : ExtSimplex m) :
    ∃ g, rotationMatrix g = contractStages p a u (σ, 1) := by
  rw [contractStages_apply]
  exact exists_contractFrame_one p _ _

/-- A continuous family of matrices of rotations is one of rotations. -/
theorem continuous_of_rotationMatrix {X : Type*} [TopologicalSpace X]
    {g : X → Matrix.rotationGroup 3} (h : Continuous fun x => rotationMatrix (g x)) :
    Continuous g :=
  (h.subtype_mk fun x => (g x).1.2).subtype_mk fun x => (g x).2

/-- The family of paths at the stages given by a map on the parameters. -/
def contract (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l))
    (u : C(ExtSimplex m, unitInterval)) : FramePath m where
  rot :=
    { toFun := fun σ => (exists_contractStages_one p a u σ).choose
      continuous_toFun := continuous_of_rotationMatrix
        (((contractStages p a u).continuous.comp' (continuous_id.prodMk continuous_const)).congr
          fun σ => (exists_contractStages_one p a u σ).choose_spec.symm) }
  frame := contractStages p a u
  frame_zero σ := (contractStages_apply p a u σ 0).trans (contractFrame_zero_right p _ _)
  frame_one σ := (exists_contractStages_one p a u σ).choose_spec.symm
  det_pos σ t := by
    rw [contractStages_apply, contractFrame]
    exact det_frameRetraction_pos (p.det_pos _ _) _

/-- Families of paths with the same matrices are equal. -/
theorem ext_of_frame {p q : FramePath l} (h : p.frame = q.frame) : p = q := by
  refine FramePath.ext (ContinuousMap.ext fun s => Subtype.ext (Subtype.ext ?_)) h
  exact (p.frame_one s).symm.trans ((congrArg (fun F => F (s, 1)) h).trans (q.frame_one s))

/-- Pulled back, a contraction is that of the pulled back data. -/
theorem contract_comap {k : ℕ} (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l))
    (u : C(ExtSimplex m, unitInterval)) (f : Fin (k + 1) →o Fin (m + 1)) :
    (p.contract a u).comap f = p.contract (a.comp ⟨_, ExtSimplex.continuous_map f⟩)
      (u.comp ⟨_, ExtSimplex.continuous_map f⟩) :=
  ext_of_frame rfl

/-- At stage one a contraction is the pullback. -/
theorem contract_one (p : FramePath l) (f : Fin (m + 1) →o Fin (l + 1)) :
    p.contract ⟨_, ExtSimplex.continuous_map f⟩ (.const _ 1) = p.comap f :=
  ext_of_frame (ContinuousMap.ext fun y =>
    (contractStages_apply p _ _ y.1 y.2).trans (contractFrame_one p _ _))

/-- At stage zero a contraction is constant. -/
theorem contract_zero (p : FramePath l) (a : C(ExtSimplex m, ExtSimplex l)) :
    p.contract a (.const _ 0) = 1 :=
  ext_of_frame (ContinuousMap.ext fun y =>
    (contractStages_apply p _ _ y.1 y.2).trans (contractFrame_zero p _ _))

end FramePath

end HigherFusion

end

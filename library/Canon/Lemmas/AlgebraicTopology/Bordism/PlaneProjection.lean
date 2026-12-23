import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.AlgebraicTopology.Bordism.HalfGrassmannian

/-!
# Half-dimensional planes as subspaces

A plane of dimension `m` in `ℝ^{2m}` is determined by the matrix of its orthogonal projection.  The
coordinates of `ℝ^{m ⊕ m}` are put in one row so that a new direction of the first summand is the
first of the row and a new direction of the second summand is the last.

## Main definitions

* `HalfGrassmannian.planeHomeomorph`: the planes of dimension `m` in `ℝ^{2m}` are homeomorphic to
  their projections.
-/

open Matrix

noncomputable section

namespace HalfGrassmannian

variable {m : ℕ}

/-- The coordinates of `ℝ^{m ⊕ m}` in one row: those of the first summand backwards, followed by
those of the second. -/
def rowEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m + m) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

/-- The orthogonal projection onto a plane, as a matrix. -/
def projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Matrix ι ι ℝ :=
  toEuclideanLin.symm X.starProjection.toLinearMap

theorem projMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Submodule ℝ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) :
    projMatrix X *ᵥ v.ofLp = (X.starProjection v).ofLp :=
  congrArg WithLp.ofLp (LinearMap.congr_fun
    (toEuclideanLin.apply_symm_apply X.starProjection.toLinearMap) v)

theorem projMatrix_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Submodule ℝ (EuclideanSpace ℝ ι)} {k : ℕ} (hX : Module.finrank ℝ X = k) :
    projMatrix X ∈ grassmannian ι k := by
  have e : toEuclideanLin (projMatrix X) = X.starProjection.toLinearMap :=
    toEuclideanLin.apply_symm_apply _
  refine ⟨?_, ?_, ?_⟩
  · exact (conjTranspose_eq_transpose_of_trivial _).symm.trans
      (isSymmetric_toEuclideanLin_iff.1 (e ▸ X.starProjection_isSymmetric))
  · refine ext_iff_mulVec.2 fun v => ?_
    rw [← mulVec_mulVec]
    refine (congrArg (projMatrix X *ᵥ ·) (projMatrix_mulVec X (WithLp.toLp 2 v))).trans
      ((projMatrix_mulVec X _).trans ?_)
    rw [Submodule.starProjection_eq_self_iff.2 (X.starProjection_apply_mem _)]
    exact (projMatrix_mulVec X (WithLp.toLp 2 v)).symm
  · rw [toEuclideanLin_eq_toLin_orthonormal] at e
    have h : LinearMap.IsProj X X.starProjection.toLinearMap :=
      ⟨X.starProjection_apply_mem, fun x hx => Submodule.starProjection_eq_self_iff.2 hx⟩
    rw [← hX, Int.cast_natCast, ← h.trace, LinearMap.trace_eq_matrix_trace ℝ
      (EuclideanSpace.basisFun ι ℝ).toBasis, ← e, LinearMap.toMatrix_toLin]

theorem exists_projMatrix_eq {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} {k : ℤ}
    (hP : P ∈ grassmannian ι k) : ∃ X : Submodule ℝ (EuclideanSpace ℝ ι), projMatrix X = P := by
  have h : (toEuclideanLin P).IsSymmetricProjection := by
    refine ⟨?_, isSymmetric_toEuclideanLin_iff.2
      ((conjTranspose_eq_transpose_of_trivial _).trans hP.1)⟩
    refine LinearMap.ext fun v => congrArg (WithLp.toLp 2) ?_
    exact (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v.ofLp) hP.2.1)
  obtain ⟨X, _, hX⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection.1 h
  exact ⟨X, toEuclideanLin.symm_apply_eq.2 hX.symm⟩

theorem submatrix_mem {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {P : Matrix κ κ ℝ} {k : ℤ}
    (hP : P ∈ grassmannian κ k) : P.submatrix e e ∈ grassmannian ι k :=
  ⟨(transpose_submatrix _ _ _).trans (congrArg (·.submatrix e e) hP.1),
    (submatrix_mul_equiv _ _ _ _ _).trans (congrArg (·.submatrix e e) hP.2.1),
    (Equiv.sum_comp e fun i => P i i).trans hP.2.2⟩

/-- The orthogonal projection onto a plane of dimension `m` in `ℝ^{2m}`, as a matrix. -/
def ofPlane (X : Grassmannian ℝ (EuclideanSpace ℝ (Fin (m + m))) m) : HalfGrassmannian m :=
  ⟨(projMatrix X.1).submatrix (rowEquiv m) (rowEquiv m),
    submatrix_mem _ (projMatrix_mem (Module.finrank_eq_of_rank_eq X.2))⟩

theorem mem_iff_ofPlane_mulVec (X : Grassmannian ℝ (EuclideanSpace ℝ (Fin (m + m))) m)
    (v : EuclideanSpace ℝ (Fin (m + m))) :
    v ∈ X.1 ↔ (ofPlane X).1 *ᵥ (v ∘ rowEquiv m) = v ∘ rowEquiv m := by
  rw [ofPlane, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    (rowEquiv m).surjective.injective_comp_right.eq_iff, projMatrix_mulVec,
    (WithLp.ofLp_injective 2).eq_iff, Submodule.starProjection_eq_self_iff]

theorem bijective_ofPlane : Function.Bijective (ofPlane (m := m)) := by
  refine ⟨fun X Y h => Subtype.ext (Submodule.ext fun v => ?_), fun P => ?_⟩
  · rw [mem_iff_ofPlane_mulVec, mem_iff_ofPlane_mulVec, h]
  · have hQ := submatrix_mem (rowEquiv m).symm P.2
    obtain ⟨X, hX⟩ := exists_projMatrix_eq hQ
    have h : Module.finrank ℝ X = m := by
      exact_mod_cast (projMatrix_mem rfl).2.2.symm.trans (hX ▸ hQ.2.2)
    refine ⟨⟨X, by rw [← Module.finrank_eq_rank, h]⟩, Subtype.ext ?_⟩
    refine (congrArg (·.submatrix (rowEquiv m) (rowEquiv m)) hX).trans ?_
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

theorem continuous_ofPlane : Continuous (ofPlane (m := m)) := by
  let f : (EuclideanSpace ℝ (Fin (m + m)) →L[ℝ] EuclideanSpace ℝ (Fin (m + m))) →ₗ[ℝ]
      Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
    toEuclideanLin.symm.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  exact ((f.continuous_of_finiteDimensional.comp
    (Grassmannian.continuous_starProjection m)).matrix_submatrix _ _).subtype_mk _

variable (m) in
/-- The planes of dimension `m` in `ℝ^{2m}` are homeomorphic to their projections. -/
def planeHomeomorph :
    Grassmannian ℝ (EuclideanSpace ℝ (Fin (m + m))) m ≃ₜ HalfGrassmannian m :=
  have := Grassmannian.compactSpace_of_finiteDimensional (W := EuclideanSpace ℝ (Fin (m + m))) m
  Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ bijective_ofPlane) continuous_ofPlane

end HalfGrassmannian

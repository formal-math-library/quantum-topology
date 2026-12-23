import Canon.CobordismProgram.Collapse.Proofs.ClassValue
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.ThomZoom.Proofs.ThetaPlanes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turning the coordinate plane onto a plane of the stage

Rotating simultaneously in the planes of an orthonormal family `(eᵢ, fᵢ)` joins the identity
through isometries to a rotation carrying `eᵢ` to `fᵢ`.  Two such rotations, through axes beyond a
given stage, join the identity to an isometry of `ℝ^n` that carries the first `d` axes to a frame
of a plane of that stage.

## Main definitions

* `CobordismProgram.Collapse.turn e f φ`: the rotation by the angle `φ` in the planes `(eᵢ, fᵢ)`.
* `CobordismProgram.Collapse.stageFrame p n`: a frame in the coordinates of `ℝ^n`.

## Main results

* `CobordismProgram.Collapse.norm_turn`, `turn_apply_fst`, `turn_apply_snd`
* `CobordismProgram.Collapse.stageColumns_eq_sum`: the columns of a point are those of its frame.
-/

open Set Bundle CobordismProgram.Submanifolds CobordismProgram.Theta CobordismProgram.MadsenTillmann
open scoped RealInnerProductSpace

noncomputable section

namespace CobordismProgram.Collapse

/-! ### Rotations -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  (e f : ι → E)

/-- The rotation by the angle `φ` in the planes of `eᵢ` and `fᵢ`. -/
def turn (φ : ℝ) : E →L[ℝ] E :=
  1 + ∑ i, ((innerSL ℝ (e i)).smulRight ((Real.cos φ - 1) • e i + Real.sin φ • f i) +
    (innerSL ℝ (f i)).smulRight (-Real.sin φ • e i + (Real.cos φ - 1) • f i))

/-- A rotation of a vector. -/
theorem turn_apply (φ : ℝ) (u : E) : turn e f φ u = u + ∑ i,
    (((Real.cos φ - 1) * ⟪e i, u⟫ - Real.sin φ * ⟪f i, u⟫) • e i +
      (Real.sin φ * ⟪e i, u⟫ + (Real.cos φ - 1) * ⟪f i, u⟫) • f i) := by
  simp only [turn, add_apply, one_apply_eq_self, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by module)

/-- The rotation by the angle zero. -/
theorem turn_zero : turn e f 0 = 1 := by simp [turn]

/-- The rotation depends continuously on the angle. -/
theorem continuous_turn : Continuous (turn e f) := by
  refine continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)
  exact ((ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (e i))).continuous.comp
    (by fun_prop)).add ((ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (f i))).continuous.comp
      (by fun_prop))

variable {e f}

/-- The rotation keeps lengths. -/
theorem norm_turn (h : Orthonormal ℝ (Sum.elim e f)) (φ : ℝ) (u : E) :
    ‖turn e f φ u‖ = ‖u‖ := by
  let a : ι ⊕ ι → ℝ := Sum.elim
    (fun i ↦ (Real.cos φ - 1) * ⟪e i, u⟫ - Real.sin φ * ⟪f i, u⟫)
    (fun i ↦ Real.sin φ * ⟪e i, u⟫ + (Real.cos φ - 1) * ⟪f i, u⟫)
  have hu : turn e f φ u = u + ∑ k, a k • Sum.elim e f k := by
    rw [turn_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hu, norm_add_sq_real, ← real_inner_self_eq_norm_sq (∑ k, _), h.inner_sum, inner_sum,
    Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ ↦ ?_, add_zero]
  simp only [a, Sum.elim_inl, Sum.elim_inr, real_inner_smul_right, conj_trivial,
    real_inner_comm (e i) u, real_inner_comm (f i) u]
  linear_combination (⟪e i, u⟫ ^ 2 + ⟪f i, u⟫ ^ 2) * Real.sin_sq_add_cos_sq φ

/-- The rotation by a right angle carries the first vectors to the second. -/
theorem turn_apply_fst (h : Orthonormal ℝ (Sum.elim e f)) (j : ι) :
    turn e f (Real.pi / 2) (e j) = f j := by
  classical
  have he : ∀ i, ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := fun i ↦
    (orthonormal_iff_ite.1 h (Sum.inl i) (Sum.inl j)).trans (by simp [Sum.inl_injective.eq_iff])
  have hf : ∀ i, ⟪f i, e j⟫ = 0 := fun i ↦
    (orthonormal_iff_ite.1 h (Sum.inr i) (Sum.inl j)).trans (if_neg Sum.inr_ne_inl)
  simp [turn_apply, he, hf, ite_smul, Finset.sum_add_distrib]

/-- The rotation by minus a right angle carries the second vectors to the first. -/
theorem turn_apply_snd (h : Orthonormal ℝ (Sum.elim e f)) (j : ι) :
    turn e f (-(Real.pi / 2)) (f j) = e j := by
  classical
  have he : ∀ i, ⟪e i, f j⟫ = (0 : ℝ) := fun i ↦
    (orthonormal_iff_ite.1 h (Sum.inl i) (Sum.inr j)).trans (if_neg Sum.inl_ne_inr)
  have hf : ∀ i, ⟪f i, f j⟫ = if i = j then (1 : ℝ) else 0 := fun i ↦
    (orthonormal_iff_ite.1 h (Sum.inr i) (Sum.inr j)).trans (by simp [Sum.inr_injective.eq_iff])
  simp [turn_apply, he, hf, ite_smul, Finset.sum_add_distrib]

/-! ### Frames of a stage -/

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  (p : Frames θ) (n : ℕ)

/-- The vectors of a frame in the coordinates of `ℝ^n`. -/
def stageFrame (i : Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ TangentialFibre.vec (p.basis i) (j : ℕ)

variable {p n}

/-- Over `ℝ^n` the coordinates determine the vectors of the frame. -/
theorem finiteCoordinates_stageFrame (hn : p.proj ∈ stage θ n) (i : Fin d) :
    TopCat.finiteCoordinates n (stageFrame p n i) = TangentialFibre.vec (p.basis i) := by
  obtain ⟨u, hu⟩ := hn (TangentialFibre.vec_mem (p.basis i))
  rw [← hu]
  congr 1
  ext j
  simp [stageFrame, ← hu, TopCat.finiteCoordinates_apply]

/-- Over `ℝ^n` the coordinates of a frame are orthonormal. -/
theorem orthonormal_stageFrame (hn : p.proj ∈ stage θ n) : Orthonormal ℝ (stageFrame p n) := by
  classical
  refine orthonormal_iff_ite.2 fun i k ↦ ?_
  rw [← orthonormal_iff_ite.1 p.basis.orthonormal i k]
  show _ = dot (TangentialFibre.vec (p.basis i)) (TangentialFibre.vec (p.basis k))
  rw [← finiteCoordinates_stageFrame hn i, dot_finiteCoordinates, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The columns of a point are combinations of the vectors of a frame of its plane. -/
theorem stageColumns_eq_sum (m : ℕ) :
    stageColumns θ n p.proj m = ∑ i, frameCoord p i m • stageFrame p n i := by
  let w : TangentialFibre θ p.proj :=
    ⟨projColumn (θ p.proj) m, (projColumn_spec _ m).1⟩
  have hw : ∀ i, ⟪p.basis i, w⟫ = frameCoord p i m := fun i ↦ by
    rw [real_inner_comm]
    exact (projColumn_spec _ m).2 _ (TangentialFibre.vec_mem (p.basis i))
  ext j
  have h := congrFun (congrArg (TangentialFibre.coords p.proj) (p.basis.sum_repr' w)) (j : ℕ)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hw] at h
  simp only [stageColumns, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
  exact h.symm

end CobordismProgram.Collapse

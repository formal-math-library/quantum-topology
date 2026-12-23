/-
The mirror image of a point of the line.
-/
import Canon.Lemmas.ComplementaryLemmas.CylinderHeight
import Canon.Lemmas.Bordism.FlatIntervalBordism

/-!
# The mirror image of a point of the line

The origin of the line, with an orientation, and its mirror image, on which time runs to the other
side: the reflection of the line carries one to the other and leads to the opposite structure.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set Bordism FlatFrame
open FlatFrame.Development hiding refl
open scoped ContDiff HnManifold

noncomputable section

namespace ComplementaryLemmas

/-- The data of the bar involution for oriented points of the line. -/
def pointBar : BarData (specialOrthogonalInclusion 1) where
  φ := .refl _
  σ := -1
  σ_eq_diagonal := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = _
    simp
  ρ_φ g := by simp
  φ_φ _ := rfl
  φ_eq_self _ _ := rfl
  k₀ := 1
  ρ_k₀ := map_one _
  k₀_mul_comm g := by simp
  mul_φ_inv_eq_k₀ g _ := mul_inv_cancel g

/-- The derivative of the reversed time of the line. -/
theorem mfderiv_neg_time (z : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun z ↦ -(point (specialOrthogonalInclusion 1)).time z) z =
      -mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (point (specialOrthogonalInclusion 1)).time z :=
  mfderiv_neg

/-- The mirror image of the point of the line: time runs to the other side. -/
def mirrorPoint : HnObject.{0} (specialOrthogonalInclusion 1) :=
  { point (specialOrthogonalInclusion 1) with
    time := fun z ↦ -(point (specialOrthogonalInclusion 1)).time z
    contMDiff_time := (point (specialOrthogonalInclusion 1)).contMDiff_time.neg
    isCompact_time := by
      convert (point (specialOrthogonalInclusion 1)).isCompact_time using 1
      ext z
      simp
    mfderiv_time_ne_zero := fun z hz hz' ↦
      (point (specialOrthogonalInclusion 1)).mfderiv_time_ne_zero z (neg_eq_zero.1 hz)
        (neg_eq_zero.1 ((mfderiv_neg_time z).symm.trans hz'))
    arrow := ⟨fun _ ↦ ArrowsOfTime.standard, IsLocallyConstant.const _⟩ }

/-- The mirror image is at the same place. -/
theorem mirrorPoint_zero : mirrorPoint.time ⁻¹' {0} =
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ) ⁻¹' {0} :=
  Set.ext fun z ↦ neg_eq_zero (a := (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)) z)

/-- In the mirror image the vectors along which the coordinate decreases point forward. -/
theorem mirrorPoint_pointsForward (y : mirrorPoint.time ⁻¹' {0}) (w : EuclideanSpace ℝ (Fin 1)) :
    mirrorPoint.PointsForward y w ↔ w 0 < 0 := by
  have h : (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) mirrorPoint.time y.1 w : ℝ) = -w 0 :=
    (DFunLike.congr_fun (mfderiv_neg_time y.1) w).trans
      (congrArg Neg.neg (mfderiv_proj_apply _ w))
  refine Iff.trans ⟨fun k ↦ k.1 rfl, fun k ↦ iff_of_true rfl k⟩ ?_
  rw [h]
  exact neg_pos

/-- At the right end of the interval the inward vectors point forward in the mirror image. -/
theorem mirrorPoint_pointsForward_right (x : Icc (0 : ℝ) 1)
    (h : intervalMap 1 (-(1 * 1)) x ∈ mirrorPoint.time ⁻¹' {0}) (v : TangentSpace (𝓡∂ 1) x) :
    mirrorPoint.PointsForward ⟨_, h⟩
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap 1 (-(1 * 1))) x v) ↔ 0 < WithLp.ofLp v 0 := by
  have h' : WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap 1 (-(1 * 1))) x v) 0 =
      -WithLp.ofLp v 0 :=
    (mfderiv_proj_apply _ _).symm.trans ((mfderiv_proj_intervalMap 1 _ x v).trans
      ((one_mul _).trans (dval_right one_ne_zero (mirrorPoint_zero ▸ h) v)))
  refine (mirrorPoint_pointsForward ⟨_, h⟩ _).trans ?_
  rw [h']
  exact neg_lt_zero

/-- At the left end of the interval the outward vectors point forward in the mirror image. -/
theorem mirrorPoint_pointsForward_left (x : Icc (0 : ℝ) 1)
    (h : intervalMap 1 (-(1 * 0)) x ∈ mirrorPoint.time ⁻¹' {0}) (v : TangentSpace (𝓡∂ 1) x) :
    mirrorPoint.PointsForward ⟨_, h⟩
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap 1 (-(1 * 0))) x v) ↔ WithLp.ofLp v 0 < 0 := by
  have h' : WithLp.ofLp (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap 1 (-(1 * 0))) x v) 0 =
      WithLp.ofLp v 0 :=
    (mfderiv_proj_apply _ _).symm.trans ((mfderiv_proj_intervalMap 1 _ x v).trans
      ((one_mul _).trans (dval_left one_ne_zero (mirrorPoint_zero ▸ h) v)))
  refine (mirrorPoint_pointsForward ⟨_, h⟩ _).trans ?_
  rw [h']

/-- The derivative of the reflection of the line. -/
theorem mfderiv_neg_id (x : EuclideanSpace ℝ (Fin 1)) (v : TangentSpace (𝓡 1) x) :
    mfderiv (𝓡 1) (𝓡 1) (fun z : EuclideanSpace ℝ (Fin 1) ↦ -z) x v =
      (-(show EuclideanSpace ℝ (Fin 1) from v) : EuclideanSpace ℝ (Fin 1)) := by
  rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
  rfl

/-- The frames of the line are given by their matrices. -/
theorem frameOf_apply (x : (Development.refl 1).Space) (A : Matrix.orthogonalGroup (Fin 1) ℝ)
    (j i : Fin 1) : WithLp.ofLp ((Development.refl 1).frameOf x A j) i =
      (A : Matrix (Fin 1) (Fin 1) ℝ) i j :=
  Eq.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v i) (refl_deriv x _).symm)
    ((congrArg (fun b : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1)
      ((Development.refl 1).toFun x)) ↦ (show EuclideanSpace ℝ (Fin 1) from b j) i)
        ((Development.refl 1).map_frameOf x A)).trans (ofMatrix_apply _ A i j))

end ComplementaryLemmas

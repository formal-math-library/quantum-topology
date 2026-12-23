/-
The interval as a bordism between points of the line.
-/
import Canon.Lemmas.Bordism.FlatDevelopmentMaps
import Canon.Lemmas.Bordism.FlatInterval

/-!
# The origin of the line as an object of the bordism category

For a group over `O(1)` the origin of the line is an object of the bordism category.

This file contains lemmas and auxiliary definitions only.
-/

open Bundle MulOpposite Manifold Set Bordism
open scoped ContDiff HnManifold

noncomputable section

namespace FlatFrame

open Development (refl_deriv)

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)

/-- The origin of the line, with the arrow of time to the positive side. -/
def point : HnObject.{0} ρ where
  germ := (Development.refl 1).hnManifold ρ
  t2Space := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
  nonempty := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 1)))
  time := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
  contMDiff_time := by exact (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contMDiff
  isCompact_time := by
    refine (Set.Subsingleton.finite fun (a : EuclideanSpace ℝ (Fin 1)) ha b hb ↦ ?_).isCompact
    exact PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact ha.trans hb.symm
  mfderiv_time_ne_zero z _ h := by
    have h' : WithLp.ofLp (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
      (mfderiv_proj_apply z _).symm.trans (DFunLike.congr_fun h _)
    simp at h'
  arrow := ⟨fun _ ↦ ArrowsOfTime.standard, IsLocallyConstant.const _⟩

variable {ρ} in
/-- At the left end of the interval the inward vectors point forward. -/
theorem point_pointsForward_left {s : ℝ} (hs : 0 < s) (x : Icc (0 : ℝ) 1)
    (h : intervalMap s (-(s * 0)) x ∈ (point ρ).time ⁻¹' {0}) (v : TangentSpace (𝓡∂ 1) x) :
    (point ρ).PointsForward ⟨_, h⟩
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap s (-(s * 0))) x v) ↔ 0 < WithLp.ofLp v 0 := by
  have h' : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (point ρ).time (intervalMap s (-(s * 0)) x)
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap s (-(s * 0))) x v) = s * WithLp.ofLp v 0 :=
    (mfderiv_proj_intervalMap s _ x v).trans (congrArg (s * ·) (dval_left hs.ne' h v))
  refine Iff.trans ⟨fun k ↦ k.1 rfl, fun k ↦ iff_of_true rfl k⟩ ?_
  rw [h']
  exact mul_pos_iff_of_pos_left hs

variable {ρ} in
/-- At the right end of the interval the outward vectors point forward. -/
theorem point_pointsForward_right {s : ℝ} (hs : 0 < s) (x : Icc (0 : ℝ) 1)
    (h : intervalMap s (-(s * 1)) x ∈ (point ρ).time ⁻¹' {0}) (v : TangentSpace (𝓡∂ 1) x) :
    (point ρ).PointsForward ⟨_, h⟩
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap s (-(s * 1))) x v) ↔ WithLp.ofLp v 0 < 0 := by
  have h' : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (point ρ).time (intervalMap s (-(s * 1)) x)
      (mfderiv (𝓡∂ 1) (𝓡 1) (intervalMap s (-(s * 1))) x v) = s * -WithLp.ofLp v 0 :=
    (mfderiv_proj_intervalMap s _ x v).trans (congrArg (s * ·) (dval_right hs.ne' h v))
  refine Iff.trans ⟨fun k ↦ k.1 rfl, fun k ↦ iff_of_true rfl k⟩ ?_
  rw [h']
  exact (mul_pos_iff_of_pos_left hs).trans neg_pos

omit [ContinuousMul G] in
/-- In an inner product space a vector is orthogonal to zero; here for a tangent space of a manifold
with a structure. -/
theorem inner_eq_zero_of_eq_zero {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1)) H} (Z : HnManifold.{0} I ρ) {y : Z.carrier}
    (v : TangentSpace I y) {w : TangentSpace I y} (h : w = 0) : inner ℝ v w = 0 := by
  rw [h, inner_zero_right]

/-- The interval is the cylinder over the point. -/
theorem isCylinderLift_interval {a : ℝ} (ha : 0 < a) :
    ((interval ha.ne').hnManifold ρ).IsCylinderLift ((Development.refl 1).hnManifold ρ)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun p ↦ ((0 : EuclideanSpace ℝ (Fin 1)), p.2)) where
  contMDiff_time := (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contMDiff
  contMDiff_height := contMDiff_subtypeVal_Icc
  contMDiff_projection := contMDiff_const
  continuous_lift := continuous_const.prodMk continuous_snd
  proj_lift _ := rfl
  lift_smul _ _ := rfl
  exists_frame x e p k h := by
    let A := toMatrix ((interval ha.ne').frameAt ⟨x, e⟩).frame
    let o : (Development.refl 1).Space := (0 : EuclideanSpace ℝ (Fin 1))
    let e' := (Development.refl 1).frameOf o A
    refine ⟨fun j ↦ (Models.Interval.dval x (e j)) • (EuclideanSpace.single 0 1 :
      EuclideanSpace ℝ (Fin 1)), e', fun j ↦ ⟨?_, fun w hw ↦ ?_⟩, ?_, ?_⟩
    · exact (mfderiv_proj_apply _ _).trans (by simp; rfl)
    · exact inner_eq_zero_of_eq_zero ρ ((Development.refl 1).hnManifold ρ) _ (PiLp.ext fun i ↦ by
        rw [Subsingleton.elim i 0]
        exact (mfderiv_proj_apply 0 w).symm.trans hw)
    · refine e'.posDef_toMatrix_of_smul (inv_pos.2 ha) fun j ↦ ?_
      have h₁ : (show EuclideanSpace ℝ (Fin 1) from e' j) = ofMatrix 0 A j :=
        (refl_deriv 0 _).symm.trans (congrArg (fun b : OrthonormalBasis (Fin 1) ℝ
          (TangentSpace (𝓡 1) ((Development.refl 1).toFun o)) ↦
            (show EuclideanSpace ℝ (Fin 1) from b j)) ((Development.refl 1).map_frameOf o A))
      have h₂ : (show EuclideanSpace ℝ (Fin 1) from e' j) =
          (a * Models.Interval.dval x (e j)) • EuclideanSpace.single 0 1 :=
        h₁.trans (Eq.trans ((WithLp.ofLp_injective 2) (funext fun i ↦ ofMatrix_apply 0 A i j))
          (interval_deriv ha.ne' x (e j)))
      refine Eq.trans ?_ (congrArg (a⁻¹ • ·) h₂).symm
      change _ = a⁻¹ • (a * Models.Interval.dval x (e j)) • EuclideanSpace.single 0 1
      rw [smul_smul, inv_mul_cancel_left₀ ha.ne']
    · refine HnManifold.ofFrames_θ_eq_iff.2 ⟨rfl, Eq.trans ?_ (HnManifold.ofFrames_θ_eq_iff.1 h).2⟩
      exact congrArg Prod.snd ((Development.refl 1).frameHomeomorph.apply_symm_apply (o, A))

end FlatFrame

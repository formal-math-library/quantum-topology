/-
The propagator of the closed unit disc.
-/
import Canon.FieldTheory.BVBFV.Models.Disc.Model
import Canon.Lemmas.FieldTheory.BVBFV.Disc.PlaneKernel

/-!
# The kernel of the closed disc

The explicit one-form on pairs of points of the closed unit disc which is the propagator with the
circle in the `A`-representation.

## Main definitions and results

* `BVBFV.ClosedDisc.kernel`: the one-form.
* `BVBFV.ClosedDisc.kernel_eq_zero`: it vanishes when the first point moves on the circle.
* `BVBFV.ClosedDisc.extDeriv_kernel`: its exterior derivative.
-/

open scoped Manifold ContDiff ComplexConjugate Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ClosedDisc

open Manifold

/-- The complex coordinates of a pair of points. -/
def pointPair (x : ClosedBall (1 + 1) × ClosedBall (1 + 1)) : ℂ × ℂ :=
  (point x.1, point x.2)

theorem contMDiff_pointPair : ContMDiff ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) ∞ pointPair :=
  (contMDiff_point.comp contMDiff_fst).prodMk_space (contMDiff_point.comp contMDiff_snd)

/-- The kernel of the disc, a one-form on pairs of points. -/
def kernel (x : ClosedBall (1 + 1) × ClosedBall (1 + 1)) :
    TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair
    (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeKernel q)) x

/-- The differential of the coordinates of a pair. -/
theorem mfderiv_pointPair (x : ClosedBall (1 + 1) × ClosedBall (1 + 1))
    (w : TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x) :
    mfderiv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair x w =
      (mvfderiv (𝓡∂ (1 + 1)) point x.1 w.1, mvfderiv (𝓡∂ (1 + 1)) point x.2 w.2) := by
  have hp : MDifferentiableAt ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair x :=
    (contMDiff_pointPair x).mdifferentiableAt (by simp)
  have hq : ∀ y, MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) point y := fun y =>
    (contMDiff_point y).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x (ContinuousLinearMap.fst ℝ ℂ ℂ).mdifferentiableAt hp
  have h2 := mfderiv_comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).mdifferentiableAt hp
  have h3 := mfderiv_comp x (hq x.1) (mdifferentiableAt_fst (I := 𝓡∂ (1 + 1)) (I' := 𝓡∂ (1 + 1)))
  have h4 := mfderiv_comp x (hq x.2) (mdifferentiableAt_snd (I := 𝓡∂ (1 + 1)) (I' := 𝓡∂ (1 + 1)))
  rw [ContinuousLinearMap.mfderiv_eq] at h1 h2
  rw [mfderiv_fst] at h3
  rw [mfderiv_snd] at h4
  exact Prod.ext (DFunLike.congr_fun (h1.symm.trans h3) w) (DFunLike.congr_fun (h2.symm.trans h4) w)

/-- The kernel evaluates the plane kernel on the differentials of the coordinates. -/
theorem kernel_apply (x : ClosedBall (1 + 1) × ClosedBall (1 + 1))
    (w : Fin 1 → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x) :
    kernel x w = planeKernel (pointPair x)
      (mvfderiv (𝓡∂ (1 + 1)) point x.1 (w 0).1, mvfderiv (𝓡∂ (1 + 1)) point x.2 (w 0).2) := by
  rw [← mfderiv_pointPair]
  rfl

/-- The differential of the complex coordinate. -/
theorem mvfderiv_point (x : ClosedBall (1 + 1)) (v : TangentSpace (𝓡∂ (1 + 1)) x) :
    mvfderiv (𝓡∂ (1 + 1)) point x v =
      toComplex (mvfderiv (𝓡∂ (1 + 1)) (ClosedBall.val (n := 1 + 1)) x v) := by
  have h := mfderiv_comp x toComplex.toContinuousLinearEquiv.toContinuousLinearMap.mdifferentiableAt
    ((ClosedBall.contMDiff_val x).mdifferentiableAt (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at h
  exact DFunLike.congr_fun h v

/-- A point of the circle moves at right angles to its position. -/
theorem re_conj_mul_mvfderiv_point (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (u : TangentSpace (𝓡 1) z) :
    (conj (point (ClosedBall.sphereInclusion 1 z)) *
      mvfderiv (𝓡∂ (1 + 1)) point (ClosedBall.sphereInclusion 1 z)
        (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) z u)).re = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [mvfderiv_point, ClosedBall.mvfderiv_val_mfderiv_sphereInclusion, mul_comm, ← Complex.inner,
    point, toComplex.inner_map_map]
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [ClosedBall.val_sphereInclusion, ← range_mvfderiv_subtypeVal (n := 1) z]
  exact ⟨u, rfl⟩

/-- **The kernel vanishes when the first point moves on the circle.** -/
theorem kernel_eq_zero (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    {y : ClosedBall (1 + 1)} (h : ClosedBall.sphereInclusion 1 z ≠ y)
    (u : Fin 1 → TangentSpace (𝓡 1) z) (w : Fin 1 → TangentSpace (𝓡∂ (1 + 1)) y) :
    kernel (ClosedBall.sphereInclusion 1 z, y) (fun i =>
      (mfderiv (𝓡 1) (𝓡∂ (1 + 1)) (ClosedBall.sphereInclusion 1) z (u i), w i)) = 0 := by
  refine (kernel_apply _ _).trans (planeKernel_eq_zero ?_ (injective_point.ne h)
    (re_conj_mul_mvfderiv_point z (u 0)))
  exact (norm_point _).trans (mem_sphere_zero_iff_norm.1 z.2)

/-- The rotation form `(2 π)⁻¹ Im (conj z dz)` of the plane, linear in the point. -/
def planeTurn : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L
    (ContinuousLinearMap.mul ℝ ℂ) ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem planeTurn_apply (z u : ℂ) : planeTurn z u = (2 * π)⁻¹ * (conj z * u).im :=
  rfl

/-- The rotation form of the disc. -/
def turn (x : ClosedBall (1 + 1)) : TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) point
    (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (0 + planeTurn z)) x

theorem turn_apply (x : ClosedBall (1 + 1)) (w : Fin 1 → TangentSpace (𝓡∂ (1 + 1)) x) :
    turn x w = (2 * π)⁻¹ * (conj (point x) * mvfderiv (𝓡∂ (1 + 1)) point x (w 0)).im :=
  zero_add _

theorem isSmoothForm_planeTurn : IsSmoothForm 𝓘(ℝ, ℂ) (M := ℂ)
    fun z => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (0 + planeTurn z) :=
  (isSmoothForm_self_iff _).2
    (ContinuousAlternatingMap.contDiff_ofSubsingleton_add_apply 0 planeTurn)

theorem isSmoothForm_turn : IsSmoothForm (𝓡∂ (1 + 1)) turn :=
  isSmoothForm_planeTurn.pullback contMDiff_point

/-- The area form of the disc divided by the area. -/
def area : (x : ClosedBall (1 + 1)) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (𝓡∂ (1 + 1)) turn

theorem area_apply (x : ClosedBall (1 + 1)) (w : Fin 2 → TangentSpace (𝓡∂ (1 + 1)) x) :
    area x w = π⁻¹ * (conj (mvfderiv (𝓡∂ (1 + 1)) point x (w 0)) *
      mvfderiv (𝓡∂ (1 + 1)) point x (w 1)).im := by
  have h1 := congrFun (extDeriv_pullback isSmoothForm_planeTurn contMDiff_point) x
  refine (DFunLike.congr_fun h1 w).trans ?_
  rw [pullback_apply, extDeriv_self]
  have h2 : (fun i => mfderiv (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) point x (w i)) =
      ![mvfderiv (𝓡∂ (1 + 1)) point x (w 0), mvfderiv (𝓡∂ (1 + 1)) point x (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  refine (ContinuousAlternatingMap.extDeriv_ofSubsingleton_add_apply 0 planeTurn _ _ _).trans ?_
  rw [planeTurn_apply, planeTurn_apply]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- **The exterior derivative of the kernel** off the diagonal is the opposite of the area form of
the first point. -/
theorem extDeriv_kernel {x : ClosedBall (1 + 1) × ClosedBall (1 + 1)} (h : x.1 ≠ x.2)
    (w : Fin 2 → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) x) :
    extDeriv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) kernel x w = -area x.1 fun i => (w i).1 := by
  have hg : gap (pointPair x) ≠ 0 :=
    gap_ne_zero (norm_point_le _) (norm_point_le _) (injective_point.ne h)
  have h1 : DifferentiableWithinAt ℝ (formInChartB 𝓘(ℝ, ℂ × ℂ) (pointPair x) fun q =>
      ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeKernel q))
      (Set.range 𝓘(ℝ, ℂ × ℂ)) (extChartAt 𝓘(ℝ, ℂ × ℂ) (pointPair x) (pointPair x)) := by
    refine (congrArg (fun F => DifferentiableWithinAt ℝ F (Set.range 𝓘(ℝ, ℂ × ℂ))
      (extChartAt 𝓘(ℝ, ℂ × ℂ) (pointPair x) (pointPair x)))
      (formInChart_modelSpace 𝓘(ℝ, ℂ × ℂ) (pointPair x) fun q =>
        ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (planeKernel q))).mpr ?_
    refine DifferentiableAt.differentiableWithinAt (x := pointPair x) ?_
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).contDiff.contDiffAt.comp _
      (contDiffAt_planeKernel hg)).differentiableAt (by simp)
  have h2 := extDeriv_pullback_apply (I := (𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) (x := x)
    (Filter.Eventually.of_forall fun y => contMDiff_pointPair y) h1
  refine (DFunLike.congr_fun h2 w).trans ?_
  rw [pullback_apply, extDeriv_self]
  have h3 : (fun i => mfderiv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair x (w i)) =
      ![mfderiv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair x (w 0),
        mfderiv ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℂ × ℂ) pointPair x (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h3, mfderiv_pointPair, mfderiv_pointPair]
  exact (extDeriv_planeKernel (norm_point_le _) (norm_point_le _) (injective_point.ne h) _ _).trans
    (congrArg Neg.neg (area_apply x.1 fun i => (w i).1).symm)

end BVBFV.ClosedDisc

/-
The standard structure on the solid tube and the maps of the cylinders over its axis.
-/
import Canon.Lemmas.EmbeddedContact.PolarPoint
import Canon.Lemmas.Manifold3.SaddleTube
import Canon.Manifold3.ReebOrbit
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cylinders over the axis of the solid tube

For the form `dz + (x dy - y dx) / 2` on the solid tube the standard structure lifts
multiplication by `i` on the plane to the contact planes.  For a natural number `k` the map
`w ↦ (k log ‖w‖ / 2π, k arg w / 2π)` of the twice punctured sphere to the line times the axis is
holomorphic; it is the cylinder over the axis, covered `k` times.

## Main definitions

* `EmbeddedContact.StandardTube.structureMap`: the standard structure.
* `EmbeddedContact.StandardTube.cylinderMap k`: the cylinder covered `k` times.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace EmbeddedContact.StandardTube

open RadialForm (Space3)

/-- The standard structure on the tube. -/
def structureMap (q : SolidTube) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  show Space3 →L[ℝ] Space3 from structureUpstairs !₂[q.1.1, q.1.2, 0]

/-- The coordinates of the image of a vector under the standard structure. -/
theorem structureUpstairs_apply (p v : Space3) :
    structureUpstairs p v = !₂[-(v 1), v 0, -(p 1 * v 1 + p 0 * v 0) / 2] := by
  ext i
  fin_cases i <;> simp [structureUpstairs, basisVec]
  ring

/-- The standard structure on a vector of the model space. -/
theorem structureMap_apply (q : SolidTube) (v : Space3) :
    (structureMap q v : Space3) = !₂[-(v 1), v 0, -(q.1.2 * v 1 + q.1.1 * v 0) / 2] :=
  (structureUpstairs_apply _ v).trans (by simp)

/-- The standard structure is smooth in the charts. -/
theorem contDiffOn_structureMap (x₀ : SolidTube) :
    ContDiffOn ℝ ∞
      (fun z : Space3 =>
        let x := (extChartAt (𝓡 3) x₀).symm z
        (tangentCoordChange (𝓡 3) x x₀ x).comp
          ((show Space3 →L[ℝ] Space3 from structureMap x).comp
            (tangentCoordChange (𝓡 3) x₀ x x)))
      (extChartAt (𝓡 3) x₀).target := by
  have h1 : ContDiff ℝ ∞ fun p : Space3 => -(p 1 / 2) :=
    (((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).div_const 2).neg
  have h0 : ContDiff ℝ ∞ fun p : Space3 => -(p 0 / 2) :=
    (((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).div_const 2).neg
  have hsm : ContDiff ℝ ∞ structureUpstairs :=
    (contDiff_const (c := _)).add
      ((h1.smul (contDiff_const (c := _))).add (h0.smul (contDiff_const (c := _))))
  refine hsm.contDiffOn.congr fun z hz => ?_
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have h2 : ∀ w : SolidTube, w = SolidTube.proj z → w ∈ (extChartAt (𝓡 3) x₀).source →
      (tangentCoordChange (𝓡 3) w x₀ w).comp
        ((show Space3 →L[ℝ] Space3 from structureMap w).comp
          (tangentCoordChange (𝓡 3) x₀ w w)) = structureUpstairs z := by
    rintro w rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    exact ContinuousLinearMap.ext fun v =>
      (structureMap_apply (SolidTube.proj z) v).trans (structureUpstairs_apply z v).symm
  exact h2 _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The standard structure kills the Reeb vector. -/
theorem structureMap_eq_zero (q : SolidTube) (v : Space3)
    (hv : IsReebVector (SaddleTube.saddleForm 0) q v) : (structureMap q v : Space3) = 0 := by
  have h0 : ∀ w : Space3, v 0 * w 1 - v 1 * w 0 = 0 := fun w => by
    have h := (SaddleTube.extDeriv_saddleForm 0 q v w).symm.trans (hv.2 w)
    simpa using h
  have h1 : v 0 = 0 := by simpa [basisVec] using h0 (basisVec 1)
  have h2 : v 1 = 0 := by simpa [basisVec] using h0 (basisVec 0)
  exact (structureMap_apply q v).trans
    (show (!₂[-(v 1), v 0, -(q.1.2 * v 1 + q.1.1 * v 0) / 2] : Space3) = 0 by
      ext i; fin_cases i <;> simp [h1, h2])

/-- The standard structure has values in the contact planes. -/
theorem saddleForm_structureMap (q : SolidTube) (v : Space3) :
    SaddleTube.saddleForm 0 q (fun _ => structureMap q v) = 0 := by
  refine (SaddleTube.saddleForm_apply 0 q _).trans ?_
  have e := fun i => congrArg (fun u : Space3 => u i) (structureMap_apply q v)
  simp only at e
  erw [e 0, e 1, e 2]
  simp
  ring

/-- The standard structure squares to minus one on the contact planes. -/
theorem structureMap_structureMap (q : SolidTube) (v : Space3)
    (hv : SaddleTube.saddleForm 0 q (fun _ => v) = 0) :
    (structureMap q (structureMap q v) : Space3) = -v := by
  have h := (SaddleTube.saddleForm_apply 0 q v).symm.trans hv
  simp at h
  have key : ∀ u : Space3, (structureMap q v : Space3) = u →
      (!₂[-(u 1), u 0, -(q.1.2 * u 1 + q.1.1 * u 0) / 2] : Space3) = -v := by
    intro u hu
    obtain rfl := hu.symm.trans (structureMap_apply q v)
    ext i
    fin_cases i <;> simp
    linarith
  exact (structureMap_apply q _).trans (key _ rfl)

/-- The standard structure is positive on the contact planes. -/
theorem extDeriv_structureMap_pos (q : SolidTube) (v : Space3)
    (hv : SaddleTube.saddleForm 0 q (fun _ => v) = 0) (hne : v ≠ 0) :
    0 < Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) q ![v, structureMap q v] := by
  refine lt_of_lt_of_eq ?_ (SaddleTube.extDeriv_saddleForm 0 q v _).symm
  have e := fun i => congrArg (fun u : Space3 => u i) (structureMap_apply q v)
  simp only at e
  erw [e 0, e 1, e 2]
  simp
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h2 := (SaddleTube.saddleForm_apply 0 q v).symm.trans hv
  simp [h0, h1] at h2
  refine hne ?_
  show v = 0
  ext i
  fin_cases i <;> simp_all

/-- The map of the cylinder over the axis covered `k` times; its values at `0` and infinity play
no part. -/
def cylinderMap (k : ℕ) : OnePoint ℂ → ℝ × SolidTube
  | none => (0, SaddleTube.axis 0)
  | some w => (k / (2 * Real.pi) * Real.log ‖w‖, SaddleTube.axis (k / (2 * Real.pi) * w.arg))

/-- A branch of the cylinder near `w₀`, upstairs. -/
def branch (k : ℕ) (w₀ w : ℂ) : ℝ × Space3 :=
  (k / (2 * Real.pi) * (Real.log ‖w₀‖ + (Complex.log (w / w₀)).re),
    (k / (2 * Real.pi) * (w₀.arg + (Complex.log (w / w₀)).im)) • basisVec 2)

/-- A point of the cylinder is the image of the branch. -/
theorem map_coe_eq (k : ℕ) {w₀ w : ℂ} (h₀ : w₀ ≠ 0) (h : w ≠ 0) :
    cylinderMap k (w : OnePoint ℂ) =
      ((branch k w₀ w).1, SolidTube.proj (branch k w₀ w).2) := by
  refine Prod.ext ?_ ?_
  · show k / (2 * Real.pi) * Real.log ‖w‖ = _
    simp only [branch, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.2 h) (norm_ne_zero_iff.2 h₀)]
    ring
  · have e : (((w / w₀).arg + w₀.arg : ℝ) : Real.Angle) = (w.arg : Real.Angle) := by
      rw [Real.Angle.coe_add, ← Complex.arg_mul_coe_angle (div_ne_zero h h₀) h₀,
        div_mul_cancel₀ w h₀]
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 e
    show SaddleTube.axis (k / (2 * Real.pi) * w.arg) = _
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [SaddleTube.axis, SolidTube.proj, branch, basisVec]
    · simp [SaddleTube.axis, SolidTube.proj, branch, basisVec]
    · show ((k / (2 * Real.pi) * w.arg : ℝ) : UnitAddCircle) = ((branch k w₀ w).2 2 : UnitAddCircle)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      refine ⟨-(k * n), ?_⟩
      simp [branch, basisVec, Complex.log_im]
      field_simp
      linear_combination (k : ℝ) * hn

/-- The differential of the height of the branch. -/
def heightLinear (k : ℕ) (w₀ : ℂ) : ℂ →L[ℝ] ℝ :=
  (k / (2 * Real.pi) : ℝ) • Complex.reCLM.comp ((w₀⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)

/-- The differential of the angle of the branch, as a vertical vector. -/
def projLinear (k : ℕ) (w₀ : ℂ) : ℂ →L[ℝ] Space3 :=
  ((k / (2 * Real.pi) : ℝ) •
    Complex.imCLM.comp ((w₀⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ)).smulRight (basisVec 2)

/-- The value of the differential of the height. -/
theorem heightLinear_apply (k : ℕ) (w₀ h : ℂ) :
    heightLinear k w₀ h = k / (2 * Real.pi) * (h / w₀).re := by
  simp [heightLinear, div_eq_mul_inv, mul_comm]

/-- The value of the differential of the angle. -/
theorem projLinear_apply (k : ℕ) (w₀ h : ℂ) :
    projLinear k w₀ h = (k / (2 * Real.pi) * (h / w₀).im) • basisVec 2 := by
  simp [projLinear, div_eq_mul_inv, mul_comm]

/-- The logarithm of the quotient by `w₀` is differentiable at `w₀`. -/
theorem hasFDerivAt_log_div {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasFDerivAt (fun w => Complex.log (w / w₀))
      ((w₀⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) w₀ := by
  have h : HasDerivAt (fun w => Complex.log (w / w₀)) w₀⁻¹ w₀ := by
    have := (((hasDerivAt_id w₀).div_const w₀).clog (by simp [h₀, Complex.one_mem_slitPlane]))
    simpa [h₀] using this
  refine (h.hasFDerivAt.congr_fderiv ?_).restrictScalars ℝ
  exact ContinuousLinearMap.ext_ring (by simp)

/-- The derivative of the height along the branch. -/
theorem hasFDerivAt_branch_fst (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasFDerivAt (fun w => (branch k w₀ w).1) (heightLinear k w₀) w₀ :=
  ((Complex.reCLM.hasFDerivAt.comp w₀ (hasFDerivAt_log_div h₀)).const_add _).const_mul _

/-- The derivative of the point along the branch. -/
theorem hasFDerivAt_branch_snd (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasFDerivAt (fun w => (branch k w₀ w).2) (projLinear k w₀) w₀ :=
  (((Complex.imCLM.hasFDerivAt.comp w₀ (hasFDerivAt_log_div h₀)).const_add _).const_mul _).smul_const
    _

/-- The branch is smooth near `w₀`. -/
theorem contDiffAt_branch (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) : ContDiffAt ℝ ∞ (branch k w₀) w₀ := by
  have hl : ContDiffAt ℝ ∞ (fun w => Complex.log (w / w₀)) w₀ :=
    ((Complex.contDiffAt_log (by simp [h₀, Complex.one_mem_slitPlane])).comp w₀
      (contDiffAt_id.div_const w₀)).restrict_scalars ℝ
  exact (contDiffAt_const.mul (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp w₀ hl))).prodMk
    ((contDiffAt_const.mul (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w₀ hl))).smul
      contDiffAt_const)

/-- Near a point other than `0` the cylinder in the coordinate `z` is the projected branch. -/
theorem eventually_map_coe (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    Filter.Eventually (fun w : ℂ =>
      cylinderMap k (w : OnePoint ℂ) = ((branch k w₀ w).1, SolidTube.proj (branch k w₀ w).2))
      (𝓝 w₀) :=
  Filter.mem_of_superset (isOpen_ne.mem_nhds h₀) fun _ h => map_coe_eq k h₀ h

attribute [local instance] sphereChartedSpace

/-- The height of the cylinder has the differential of the branch. -/
theorem hasMFDerivAt_cylinderMap_fst (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => (cylinderMap k x).1) (w₀ : OnePoint ℂ)
      (heightLinear k w₀) :=
  hasMFDerivAt_of_coe
    ((hasFDerivAt_branch_fst k h₀).hasMFDerivAt.congr_of_eventuallyEq
      ((eventually_map_coe k h₀).mono fun _ h => congrArg Prod.fst h))

/-- The point of the cylinder has the differential of the branch. -/
theorem hasMFDerivAt_cylinderMap_snd (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun x => (cylinderMap k x).2) (w₀ : OnePoint ℂ)
      (projLinear k w₀) := by
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (branch k w₀ w₀).2).hasMFDerivAt
  rw [SolidTube.mfderiv_proj] at hp
  exact hasMFDerivAt_of_coe
    ((hp.comp (f := fun w => (branch k w₀ w).2) w₀
      (hasFDerivAt_branch_snd k h₀).hasMFDerivAt).congr_of_eventuallyEq
      ((eventually_map_coe k h₀).mono fun _ h => (congrArg Prod.snd h).trans rfl))

/-- The cylinder is smooth at every point other than the punctures. -/
theorem contMDiffAt_cylinderMap (k : ℕ) {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderMap k) (w₀ : OnePoint ℂ) := by
  refine contMDiffAt_of_coe ?_
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w => (branch k w₀ w).1) w₀ :=
    (contDiffAt_branch k h₀).fst.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun w => SolidTube.proj (branch k w₀ w).2) w₀ :=
    (SolidTube.contMDiff_proj ∞ _).comp w₀ (contDiffAt_branch k h₀).snd.contMDiffAt
  exact (h1.prodMk h2).congr_of_eventuallyEq (eventually_map_coe k h₀)

/-- The differentials of the cylinder satisfy the first holomorphic equation. -/
theorem heightLinear_mul_I (k : ℕ) (w₀ h : ℂ) :
    heightLinear k w₀ (Complex.I * h) =
      -SaddleTube.saddleForm 0 (cylinderMap k (w₀ : OnePoint ℂ)).2
        (fun _ => projLinear k w₀ h) := by
  rw [SaddleTube.saddleForm_apply]
  simp [heightLinear_apply, projLinear_apply, mul_div_assoc, cylinderMap,
    SaddleTube.axis, basisVec]

/-- The differentials of the cylinder satisfy the second holomorphic equation. -/
theorem extDeriv_projLinear_mul_I (k : ℕ) (w₀ h : ℂ) (w : Space3) :
    Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (cylinderMap k (w₀ : OnePoint ℂ)).2
      ![projLinear k w₀ (Complex.I * h) -
        (show Space3 from structureMap (cylinderMap k (w₀ : OnePoint ℂ)).2 (projLinear k w₀ h)), w] = 0 := by
  refine (SaddleTube.extDeriv_saddleForm 0 _ _ w).trans ?_
  have e : (structureMap (cylinderMap k (w₀ : OnePoint ℂ)).2 (projLinear k w₀ h) : Space3) = 0 :=
    (structureMap_apply _ _).trans
      (show (!₂[-(projLinear k w₀ h 1), projLinear k w₀ h 0, _] : Space3) = 0 by
        ext i
        fin_cases i <;> simp [projLinear_apply, cylinderMap, SaddleTube.axis, basisVec])
  erw [e, sub_zero]
  simp [projLinear_apply, basisVec]

/-- A polar point of positive radius is not zero. -/
theorem polar_ne_zero {r t : ℝ} (hr : 0 < r) : polar r t ≠ 0 := by
  simp [polar, hr.ne']

/-- The cylinder at a polar point. -/
theorem map_polar (k : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    cylinderMap k (polar r t : OnePoint ℂ) =
      (k / (2 * Real.pi) * Real.log r, SaddleTube.axis (k * t)) := by
  refine (show cylinderMap k (polar r t : OnePoint ℂ) = (k / (2 * Real.pi) * Real.log ‖polar r t‖,
    SaddleTube.axis (k / (2 * Real.pi) * (polar r t).arg)) from rfl).trans ?_
  rw [norm_polar hr]
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (show ((polar r t).arg : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle) by
      rw [polar, Complex.arg_real_mul _ hr, Complex.arg_exp]
      simp)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show ((k / (2 * Real.pi) * (polar r t).arg : ℝ) : UnitAddCircle) = ((k * t : ℝ) : UnitAddCircle)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨k * n, ?_⟩
  simp
  field_simp
  linear_combination (-(k : ℝ)) * hn

/-- The height over small circles round a puncture tends to infinity. -/
theorem tendsto_height {k : ℕ} (hk : 0 < k) :
    Tendsto (fun q : ℝ × ℝ => -(k / (2 * Real.pi) * Real.log q.1))
      (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop :=
  tendsto_neg_atBot_atTop.comp
    ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by positivity)).comp tendsto_fst)

/-- The form on the tube has the axis as an orbit of period one. -/
theorem isReebOrbit_axis : IsReebOrbit (SaddleTube.saddleForm 0) SaddleTube.axis 1 := by
  refine ⟨one_pos, ?_, SaddleTube.axis_periodic, SaddleTube.axis_injOn⟩
  have key : ∀ q : SolidTube, IsReebTrajectory (SaddleTube.saddleForm 0)
      fun t => SaddleTube.flow 0 t q := fun q =>
    ⟨fun t => (SaddleTube.hasMFDerivAt_flow 0 q t).mdifferentiableAt, fun t => by
      rw [(SaddleTube.hasMFDerivAt_flow 0 q t).mfderiv]
      have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (SaddleTube.reebVector 0 (SaddleTube.flow 0 t q)))
          (1 : ℝ) = SaddleTube.reebVector 0 (SaddleTube.flow 0 t q) := one_smul ℝ _
      exact e.symm ▸ SaddleTube.reebVector_spec 0 (SaddleTube.flow 0 t q)⟩
  exact SaddleTube.axis_eq_flow 0 ▸ key _

end EmbeddedContact.StandardTube

end

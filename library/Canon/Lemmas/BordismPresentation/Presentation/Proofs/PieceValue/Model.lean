/-
The quadratic model of the trace of a surgery.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The model of a trace

On `ℝ × ℝ²` the function `σ x² + ‖y‖²` has the origin as its only critical point.  For `σ = -1`
the two halves `0 < ± x` are carried by `(x, y) ↦ (‖y‖² - x², |x| y)`, along the lines orthogonal
to the levels, onto the space cut along the half line of nonnegative heights over the origin.  By
this map the trace of a surgery on two points of a surface is glued from a cylinder and the model.

## Main definitions

* `BordismPresentation.Trace.modelQuad σ`: the function.
* `BordismPresentation.Trace.branch`, `BordismPresentation.Trace.branchInv`: the map and its
  inverse on a half.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric

noncomputable section

namespace BordismPresentation.Trace

/-- The space of the model, a height axis and a plane. -/
abbrev Model : Type := ℝ × EuclideanSpace ℝ (Fin 2)

/-- The function `σ x² + ‖y‖²`. -/
def modelQuad (σ : ℝ) (z : Model) : ℝ := σ * z.1 ^ 2 + ‖z.2‖ ^ 2

/-- The height and the point of the plane in which a point off the middle plane is glued. -/
def branch (z : Model) : Model := (modelQuad (-1) z, |z.1| • z.2)

/-- The half line of nonnegative heights over the origin of the plane. -/
def slit : Set Model := {w | w.2 = 0 ∧ 0 ≤ w.1}

/-- The distance from the middle plane of the points glued at a given point. -/
def radius (w : Model) : ℝ := √((√(w.1 ^ 2 + 4 * ‖w.2‖ ^ 2) - w.1) / 2)

/-- The point of the half of sign `s` glued at a given point. -/
def branchInv (s : ℝ) (w : Model) : Model := (s * radius w, (radius w)⁻¹ • w.2)

/-- A local diffeomorphism out of the model read as a product is one out of the normed space. -/
theorem isLocalDiffeomorphAt_model {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {φ : Model → Y} {z : Model}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) J ∞ φ z) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Model) J ∞ φ z := by
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- The function is smooth. -/
theorem contDiff_modelQuad (σ : ℝ) : ContDiff ℝ ∞ (modelQuad σ) :=
  (contDiff_const.mul (contDiff_fst.pow 2)).add (contDiff_snd.norm_sq ℝ)

/-- The function vanishes at the origin. -/
theorem modelQuad_zero (σ : ℝ) : modelQuad σ 0 = 0 := by simp [modelQuad]

/-- The derivative of the function, as a linear map. -/
def modelDeriv (σ : ℝ) : Model →L[ℝ] Model →L[ℝ] ℝ :=
  (2 * σ) • ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) +
    (2 : ℝ) • (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ _)
      (ContinuousLinearMap.snd ℝ ℝ _)

/-- The value of the derivative on a vector. -/
theorem modelDeriv_apply (σ : ℝ) (z v : Model) :
    modelDeriv σ z v = 2 * σ * (z.1 * v.1) + 2 * ⟪z.2, v.2⟫ := by
  simp [modelDeriv]

/-- The function has this derivative. -/
theorem hasFDerivAt_modelQuad (σ : ℝ) (z : Model) :
    HasFDerivAt (modelQuad σ) (modelDeriv σ z) z := by
  refine ((((hasFDerivAt_fst (p := z)).pow 2).const_mul σ).add
    (hasFDerivAt_snd (p := z)).norm_sq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [modelDeriv_apply]
  simp
  ring

/-- The derivative of the function is the linear map. -/
theorem fderiv_modelQuad (σ : ℝ) : fderiv ℝ (modelQuad σ) = modelDeriv σ :=
  funext fun z => (hasFDerivAt_modelQuad σ z).fderiv

/-- The linear map is injective. -/
theorem exists_modelDeriv_ne_zero {σ : ℝ} (hσ : σ ≠ 0) {z : Model} (hz : z ≠ 0) :
    ∃ v, modelDeriv σ z v ≠ 0 := by
  by_cases h1 : z.1 = 0
  · have h2 : z.2 ≠ 0 := fun h => hz (Prod.ext h1 h)
    exact ⟨(0, z.2), by simp [modelDeriv_apply, h2]⟩
  · exact ⟨(1, 0), by simp [modelDeriv_apply, hσ, h1]⟩

/-- The origin is the only critical point. -/
theorem fderiv_modelQuad_eq_zero_iff {σ : ℝ} (hσ : σ ≠ 0) {z : Model} :
    fderiv ℝ (modelQuad σ) z = 0 ↔ z = 0 := by
  rw [fderiv_modelQuad]
  refine ⟨fun h => by_contra fun hz => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨v, hv⟩ := exists_modelDeriv_ne_zero hσ hz
  exact hv (DFunLike.congr_fun h v)

/-- The second derivative is non-degenerate. -/
theorem exists_fderiv_fderiv_modelQuad_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (z : Model) {u : Model}
    (hu : u ≠ 0) : ∃ v, fderiv ℝ (fderiv ℝ (modelQuad σ)) z u v ≠ 0 := by
  rw [fderiv_modelQuad, (modelDeriv σ).fderiv]
  exact exists_modelDeriv_ne_zero hσ hu

/-- Off the half line the radicand of the inner root is positive. -/
theorem inner_sq_add_pos {w : Model} (hw : w ∉ slit) : 0 < w.1 ^ 2 + 4 * ‖w.2‖ ^ 2 := by
  by_cases h2 : w.2 = 0
  · have : w.1 < 0 := not_le.1 fun h => hw ⟨h2, h⟩
    nlinarith [norm_nonneg w.2]
  · nlinarith [norm_pos_iff.2 h2, sq_nonneg w.1]

/-- Off the half line the radicand of the distance is positive. -/
theorem sub_pos_of_notMem_slit {w : Model} (hw : w ∉ slit) :
    0 < (√(w.1 ^ 2 + 4 * ‖w.2‖ ^ 2) - w.1) / 2 := by
  refine div_pos (sub_pos.2 ?_) two_pos
  rcases lt_or_ge w.1 0 with h | h
  · exact h.trans_le (Real.sqrt_nonneg _)
  · refine Real.lt_sqrt h |>.2 ?_
    have : w.2 ≠ 0 := fun h2 => hw ⟨h2, h⟩
    nlinarith [norm_pos_iff.2 this]

/-- Off the half line the distance is positive. -/
theorem radius_pos {w : Model} (hw : w ∉ slit) : 0 < radius w :=
  Real.sqrt_pos.2 (sub_pos_of_notMem_slit hw)

/-- The equation of the distance. -/
theorem radius_sq {w : Model} (hw : w ∉ slit) :
    radius w ^ 2 * (radius w ^ 2 + w.1) = ‖w.2‖ ^ 2 := by
  rw [radius, Real.sq_sqrt (sub_pos_of_notMem_slit hw).le]
  nlinarith [Real.sq_sqrt (inner_sq_add_pos hw).le]

/-- The distance is smooth off the half line. -/
theorem contDiffOn_radius : ContDiffOn ℝ ∞ radius slitᶜ := by
  refine ContDiffOn.sqrt
    ((ContDiffOn.sub (ContDiffOn.sqrt ?_ fun w hw => ?_) contDiffOn_fst).div_const 2)
    fun w hw => (sub_pos_of_notMem_slit hw).ne'
  · exact ((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))).contDiffOn
  · exact (inner_sq_add_pos hw).ne'

/-- The inverse is smooth off the half line. -/
theorem contDiffOn_branchInv (s : ℝ) : ContDiffOn ℝ ∞ (branchInv s) slitᶜ :=
  (contDiffOn_const.mul contDiffOn_radius).prodMk
    ((contDiffOn_radius.inv fun _ hw => (radius_pos hw).ne').smul contDiffOn_snd)

/-- The inverse has the given distance from the middle plane. -/
theorem abs_branchInv_fst {s : ℝ} (hs : s ^ 2 = 1) {w : Model} (hw : w ∉ slit) :
    |(branchInv s w).1| = radius w := by
  have h : |s| = 1 := by
    nlinarith [sq_abs s, abs_nonneg s]
  rw [branchInv, abs_mul, h, one_mul, abs_of_pos (radius_pos hw)]

/-- The inverse is a right inverse. -/
theorem branch_branchInv {s : ℝ} (hs : s ^ 2 = 1) {w : Model} (hw : w ∉ slit) :
    branch (branchInv s w) = w := by
  have hr := radius_pos hw
  refine Prod.ext ?_ ?_
  · show (-1) * (s * radius w) ^ 2 + ‖(radius w)⁻¹ • w.2‖ ^ 2 = w.1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_pow, mul_pow, hs, inv_pow,
      ← radius_sq hw]
    field_simp
    ring
  · show |(branchInv s w).1| • (radius w)⁻¹ • w.2 = w.2
    rw [abs_branchInv_fst hs hw, smul_inv_smul₀ hr.ne']

/-- No point off the middle plane is glued on the half line. -/
theorem branch_notMem_slit {z : Model} (hz : z.1 ≠ 0) : branch z ∉ slit := by
  rintro ⟨h2, h1⟩
  have hy : z.2 = 0 := (smul_eq_zero.1 h2).resolve_left (abs_ne_zero.2 hz)
  simp [branch, modelQuad, hy] at h1
  exact absurd h1 hz

/-- The distance is recovered from the image. -/
theorem radius_branch {z : Model} (hz : z.1 ≠ 0) : radius (branch z) = |z.1| := by
  have h : (modelQuad (-1) z) ^ 2 + 4 * ‖|z.1| • z.2‖ ^ 2 = (z.1 ^ 2 + ‖z.2‖ ^ 2) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_abs, mul_pow, sq_abs, modelQuad]
    ring
  rw [radius, ← Real.sqrt_sq_eq_abs]
  congr 1
  show (√((modelQuad (-1) z) ^ 2 + 4 * ‖|z.1| • z.2‖ ^ 2) - modelQuad (-1) z) / 2 = _
  rw [h, Real.sqrt_sq (by positivity), modelQuad]
  ring

/-- The inverse is a left inverse on its half. -/
theorem branchInv_branch {s : ℝ} (hs : s ^ 2 = 1) {z : Model} (hz : 0 < s * z.1) :
    branchInv s (branch z) = z := by
  have h0 : z.1 ≠ 0 := fun h => by simp [h] at hz
  refine Prod.ext ?_ ?_
  · show s * radius (branch z) = z.1
    have habs : |z.1| = s * z.1 := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl
      · rw [one_mul] at hz ⊢
        exact abs_of_pos hz
      · rw [neg_one_mul] at hz ⊢
        exact abs_of_neg (neg_pos.1 hz)
    rw [radius_branch h0, habs, ← mul_assoc, ← sq, hs, one_mul]
  · show (radius (branch z))⁻¹ • |z.1| • z.2 = z.2
    rw [radius_branch h0, inv_smul_smul₀ (abs_ne_zero.2 h0)]

/-- The inverse has values in its half. -/
theorem mul_branchInv_fst_pos {s : ℝ} (hs : s ^ 2 = 1) {w : Model} (hw : w ∉ slit) :
    0 < s * (branchInv s w).1 := by
  show 0 < s * (s * radius w)
  rw [← mul_assoc, ← sq, hs, one_mul]
  exact radius_pos hw

/-- The half line is closed. -/
theorem isClosed_slit : IsClosed slit :=
  (isClosed_eq continuous_snd continuous_const).inter (isClosed_le continuous_const continuous_fst)

/-- The map of a half is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_branch {z : Model} (hz : z.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ branch z := by
  obtain ⟨s, hs, hsz⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 < s * z.1 := by
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, one_pow 2, by linarith⟩
  have hsrc : ∀ y : Model, 0 < s * y.1 → y.1 ≠ 0 := fun y hy h => by simp [h] at hy
  have h1 : ContDiffOn ℝ ∞ branch {y : Model | 0 < s * y.1} := by
    have h : ContDiffOn ℝ ∞ (fun y : Model => |y.1|) {y : Model | 0 < s * y.1} := fun y hy =>
      ((contDiffAt_norm ℝ (hsrc y hy)).comp y contDiffAt_fst).contDiffWithinAt
    exact (contDiff_modelQuad _).contDiffOn.prodMk (h.smul contDiffOn_snd)
  refine ⟨{ toFun := branch
            invFun := branchInv s
            source := {y | 0 < s * y.1}
            target := slitᶜ
            map_source' := fun y hy => branch_notMem_slit (hsrc y hy)
            map_target' := fun w hw => mul_branchInv_fst_pos hs hw
            left_inv' := fun y hy => branchInv_branch hs hy
            right_inv' := fun w hw => branch_branchInv hs hw
            open_source := isOpen_lt continuous_const (continuous_const.mul continuous_fst)
            open_target := isClosed_slit.isOpen_compl
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hsz, fun y _ => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1.contMDiffOn
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiffOn_branchInv s).contMDiffOn

/-- A half of the model within the tube is connected. -/
theorem isPreconnected_half {s : ℝ} (hs : s ^ 2 = 1) :
    IsPreconnected {z : Model | 0 < s * z.1 ∧ |z.1| * ‖z.2‖ < 1} := by
  have habs : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hrange : {z : Model | 0 < s * z.1 ∧ |z.1| * ‖z.2‖ < 1} =
      (fun a : Model => (s * Real.exp a.1, Real.exp (-a.1) • a.2)) ''
        (univ ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(Real.log (s * z.1), (s * z.1) • z.2), ⟨mem_univ _, ?_⟩, Prod.ext ?_ ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_mul, habs, one_mul]
        exact h2
      · show s * Real.exp (Real.log (s * z.1)) = z.1
        rw [Real.exp_log h1, ← mul_assoc, ← sq, hs, one_mul]
      · show Real.exp (-Real.log (s * z.1)) • (s * z.1) • z.2 = z.2
        rw [Real.exp_neg, Real.exp_log h1, inv_smul_smul₀ h1.ne']
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · show 0 < s * (s * Real.exp a.1)
        rw [← mul_assoc, ← sq, hs, one_mul]
        exact Real.exp_pos _
      · show |s * Real.exp a.1| * ‖Real.exp (-a.1) • a.2‖ < 1
        rw [abs_mul, habs, one_mul, norm_smul, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp,
          ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        exact mem_ball_zero_iff.1 ha
  rw [hrange]
  exact (isPreconnected_univ.prod (convex_ball _ _).isPreconnected).image _
    (Continuous.continuousOn (by fun_prop))

/-- The part of the model near the middle levels and inside half the tube is compact. -/
theorem isCompact_core (c : ℝ) :
    IsCompact {z : Model | |modelQuad (-1) z| ≤ c ∧ |z.1| * ‖z.2‖ ≤ 1 / 2} := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le
    (contDiff_modelQuad _).continuous.abs continuous_const).inter
      (isClosed_le (continuous_fst.abs.mul continuous_snd.norm) continuous_const)) ?_
  refine isBounded_closedBall.subset
    (fun z hz => ?_ : _ ⊆ closedBall (0 : Model) (c + 2))
  obtain ⟨h1, h2⟩ := hz
  rw [modelQuad] at h1
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hx := sq_abs z.1
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ?_ ?_ <;>
    nlinarith [norm_nonneg z.2, abs_nonneg z.1, sq_nonneg (|z.1| - ‖z.2‖), sq_nonneg (|z.1| - 1),
      sq_nonneg (‖z.2‖ - 1), mul_nonneg (abs_nonneg z.1) (norm_nonneg z.2)]

end BordismPresentation.Trace

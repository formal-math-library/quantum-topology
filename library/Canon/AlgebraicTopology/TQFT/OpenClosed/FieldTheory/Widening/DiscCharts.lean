/-
An orientation-preserving polar chart of the closed unit disc at its boundary circle.
-/
import Canon.Lemmas.Skein.AnnulusBoundaryCharts
import Canon.Lemmas.Skein.HalfPlaneMoebius
import Canon.Manifold.Models.ClosedBallOrientation
import Canon.Skein.Stated

/-!
# Polar charts of the closed disc at its boundary

The map `(x₀, x₁) ↦ (cos (b - a x₁), sin (b - a x₁)) / (1 + x₀)` carries the closed half-plane
into the closed unit disc, the boundary line to the boundary circle, and, for `a > 0`, preserves
the standard orientations.  For `0 < a ≤ 1` it is an orientation-preserving chart of the disc at
its boundary (`Skein.IsOrientedHalfDisc`).

## Main definitions and statements

* `OpenClosedHalfStrip.polarPlane`: the map, in the coordinates of the plane.
* `OpenClosedHalfStrip.polarChart`: the map, from the half-plane to the disc.
* `OpenClosedHalfStrip.isOrientedHalfDisc_polarChart`: it is an orientation-preserving chart of
  the disc at its boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace OpenClosedHalfStrip

open Skein Skein.HalfPlaneBand Skein.HalfPlaneMoebius Skein.HalfPlaneBoundary Manifold

/-- The map `(x₀, x₁) ↦ (cos (b - a x₁), sin (b - a x₁)) / (1 + x₀)` of the plane. -/
def polarPlane (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (b - a * z 1) / (1 + z 0), Real.sin (b - a * z 1) / (1 + z 0)]

theorem polarPlane_apply_zero (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarPlane a b z 0 = Real.cos (b - a * z 1) / (1 + z 0) := rfl

theorem polarPlane_apply_one (a b : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarPlane a b z 1 = Real.sin (b - a * z 1) / (1 + z 0) := rfl

/-- The norm of the image of a point of the closed half-plane. -/
theorem norm_polarPlane (a b : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖polarPlane a b z‖ = (1 + z 0)⁻¹ := by
  have hpos : 0 < 1 + z 0 := by linarith
  have h : ‖polarPlane a b z‖ ^ 2 = ((1 + z 0)⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, polarPlane_apply_zero, polarPlane_apply_one, div_pow, div_pow, ← add_div,
      Real.cos_sq_add_sin_sq, inv_pow, one_div]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_pos.2 hpos).le).1 h

/-- The closed half-plane goes into the closed unit disc. -/
theorem norm_polarPlane_le (a b : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖polarPlane a b z‖ ≤ 1 := by
  rw [norm_polarPlane a b hz]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Exactly the boundary line of the half-plane goes to the unit circle. -/
theorem norm_polarPlane_eq_one_iff (a b : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖polarPlane a b z‖ = 1 ↔ z 0 = 0 := by
  rw [norm_polarPlane a b hz, inv_eq_one]
  constructor <;> intro h <;> linarith

/-- The map is smooth at every point of the closed half-plane. -/
theorem contDiffAt_polarPlane (a b : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ContDiffAt ℝ ∞ (polarPlane a b) z := by
  have hd : 1 + z 0 ≠ 0 := by linarith
  have hW : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => 1 + q 0) z := by fun_prop
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      Real.cos (b - a * q 1) / (1 + q 0)) z
    refine ContDiffAt.div ?_ hW hd
    fun_prop
  · change ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      Real.sin (b - a * q 1) / (1 + q 0)) z
    refine ContDiffAt.div ?_ hW hd
    fun_prop

/-- For `a > 0` the map is differentiable at every point of the closed half-plane, and its
derivative has positive determinant. -/
theorem exists_hasFDerivAt_polarPlane {a : ℝ} (ha : 0 < a) (b : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (polarPlane a b) D z ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hpos : 0 < 1 + z 0 := by linarith
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord z 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord z 1
  have hθ : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => b - a * q 1)
      (-(a • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) z :=
    (h1.const_mul a).const_sub b
  have hW : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => 1 + q 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    h0.const_add 1
  have hC := (Real.hasDerivAt_cos (b - a * z 1)).comp_hasFDerivAt z hθ
  have hS := (Real.hasDerivAt_sin (b - a * z 1)).comp_hasFDerivAt z hθ
  obtain ⟨X', hX, hX0, hX1⟩ : ∃ X' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => Real.cos (b - a * q 1) / (1 + q 0)) X' z ∧
      X' (EuclideanSpace.single 0 1) = -(Real.cos (b - a * z 1) / (1 + z 0) ^ 2) ∧
      X' (EuclideanSpace.single 1 1) = a * Real.sin (b - a * z 1) / (1 + z 0) := by
    refine ⟨_, hasFDerivAt_div hC hW hpos.ne', ?_, ?_⟩
    · simp
    · simp
      ring
  obtain ⟨Y', hY, hY0, hY1⟩ : ∃ Y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => Real.sin (b - a * q 1) / (1 + q 0)) Y' z ∧
      Y' (EuclideanSpace.single 0 1) = -(Real.sin (b - a * z 1) / (1 + z 0) ^ 2) ∧
      Y' (EuclideanSpace.single 1 1) = -(a * Real.cos (b - a * z 1) / (1 + z 0)) := by
    refine ⟨_, hasFDerivAt_div hS hW hpos.ne', ?_, ?_⟩
    · simp
    · simp
      ring
  refine ⟨planeMap X' Y', ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hX.hasFDerivWithinAt
    · exact hY.hasFDerivWithinAt
  · rw [det_planeMap, hX0, hX1, hY0, hY1]
    have hcs := Real.cos_sq_add_sin_sq (b - a * z 1)
    have e : -(Real.cos (b - a * z 1) / (1 + z 0) ^ 2) *
          -(a * Real.cos (b - a * z 1) / (1 + z 0)) -
        a * Real.sin (b - a * z 1) / (1 + z 0) * -(Real.sin (b - a * z 1) / (1 + z 0) ^ 2) =
        a / (1 + z 0) ^ 3 := by
      field_simp
      linear_combination hcs
    rw [e]
    positivity

/-- Two points of the closed half-plane with the same image whose second coordinates differ by
at most `6` are equal, for `0 < a ≤ 1`: the angles `b - a x₁` then differ by less than `2 π`. -/
theorem eq_of_polarPlane_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ)
    {z z' : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) (hz' : 0 ≤ z' 0) (h1 : |z 1 - z' 1| ≤ 6)
    (h : polarPlane a b z = polarPlane a b z') : z = z' := by
  have hpos : 0 < 1 + z 0 := by linarith
  have hpos' : 0 < 1 + z' 0 := by linarith
  have hn : (1 + z 0)⁻¹ = (1 + z' 0)⁻¹ := by
    rw [← norm_polarPlane a b hz, ← norm_polarPlane a b hz', h]
  have e0 : z 0 = z' 0 := by
    have := inv_injective hn
    linarith
  have hc : Real.cos (b - a * z 1) = Real.cos (b - a * z' 1) := by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp only [polarPlane_apply_zero] at h0
    rw [e0] at h0
    exact (div_left_inj' hpos'.ne').1 h0
  have hs : Real.sin (b - a * z 1) = Real.sin (b - a * z' 1) := by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
    simp only [polarPlane_apply_one] at h0
    rw [e0] at h0
    exact (div_left_inj' hpos'.ne').1 h0
  have he : Circle.exp (b - a * z 1) = Circle.exp (b - a * z' 1) := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
  have hθ : b - a * z 1 = b - a * z' 1 := by
    refine Surface.CutExamples.eq_of_circleExp_eq he ?_
    have e : b - a * z 1 - (b - a * z' 1) = -(a * (z 1 - z' 1)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_pos ha]
    calc a * |z 1 - z' 1| ≤ 1 * 6 := mul_le_mul ha1 h1 (abs_nonneg _) zero_le_one
      _ = 6 := one_mul 6
  have e1 : z 1 = z' 1 := by
    have : a * z 1 = a * z' 1 := by linarith
    exact mul_left_cancel₀ ha.ne' this
  ext i
  fin_cases i
  · exact e0
  · exact e1

/-- The map, from the closed half-plane to the plane, is smooth. -/
theorem contMDiff_polarPlane_val (a b : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun x : EuclideanHalfSpace 2 => polarPlane a b x.val := by
  intro x
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (polarPlane a b) (Surface.HalfPlanes.incl 2 x) :=
    (contDiffAt_polarPlane a b x.2).contMDiffAt
  exact h1.comp x (Surface.HalfPlanes.contMDiff_incl 2 x)

/-- For `a > 0` the map, from the closed half-plane to the plane, preserves the standard
orientations. -/
theorem preserves_polarPlane_val {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Skein.halfPlaneOrientation.Preserves (Manifold.Orientation.euclidean 2)
      fun x : EuclideanHalfSpace 2 => polarPlane a b x.val := by
  intro x
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_polarPlane ha b x.2
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (polarPlane a b ∘ Surface.HalfPlanes.incl 2) x
      (D.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    HasMFDerivAt.comp x hD.hasMFDerivAt (Surface.HalfPlanes.hasMFDerivAt_incl 2 x)
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (h1.mfderiv.trans (ContinuousLinearMap.comp_id D)) hdet

/-! ### The chart -/

/-- The polar chart `(x₀, x₁) ↦ (cos (b - a x₁), sin (b - a x₁)) / (1 + x₀)` from the closed
half-plane into the closed disc. -/
def polarChart (a b : ℝ) (x : EuclideanHalfSpace 2) : ClosedBall 2 :=
  ClosedBall.mk (polarPlane a b x.val) (norm_polarPlane_le a b x.2)

/-- The point of the plane under the image of a point of the half-plane. -/
theorem polarChart_val (a b : ℝ) (x : EuclideanHalfSpace 2) :
    (polarChart a b x).val = polarPlane a b x.val := rfl

/-- The polar chart is smooth. -/
theorem contMDiff_polarChart (a b : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (polarChart a b) :=
  ClosedBall.contMDiff_mk (contMDiff_polarPlane_val a b) fun x => norm_polarPlane_le a b x.2

/-- For `a > 0` the polar chart preserves the orientations of the half-plane and of the disc. -/
theorem preserves_polarChart {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Skein.halfPlaneOrientation.Preserves (ClosedBall.orientation 2) (polarChart a b) := fun x =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := ClosedBall.val)
    (ClosedBall.preserves_val (polarChart a b x)) (preserves_polarPlane_val ha b x)
    ((ClosedBall.contMDiff_val (polarChart a b x)).mdifferentiableAt (by simp))
    ((contMDiff_polarChart a b x).mdifferentiableAt (by simp))

/-- The polar chart sends exactly the boundary line of the half-plane to the boundary circle. -/
theorem polarChart_mem_boundary_iff (a b : ℝ) (x : EuclideanHalfSpace 2) :
    polarChart a b x ∈ (𝓡∂ 2).boundary (ClosedBall 2) ↔ x.1 0 = 0 := by
  rw [ClosedBall.boundary_eq]
  exact norm_polarPlane_eq_one_iff a b x.2

/-- For `0 < a ≤ 1` the polar chart is an orientation-preserving chart of the disc at its
boundary. -/
theorem isOrientedHalfDisc_polarChart {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (b : ℝ) :
    IsOrientedHalfDisc (ClosedBall.orientation 2) (polarChart a b) := by
  refine ⟨contMDiff_polarChart a b, preserves_polarChart ha b, fun x hx y hy h => ?_,
    polarChart_mem_boundary_iff a b⟩
  have h1 : |x.1 1 - y.1 1| ≤ 6 := by
    have hx1 : |x.1 1| ≤ 3 := hx 1
    have hy1 : |y.1 1| ≤ 3 := hy 1
    rw [abs_le] at hx1 hy1 ⊢
    constructor <;> linarith
  exact Subtype.ext (eq_of_polarPlane_eq ha ha1 b x.2 y.2 h1 (congrArg ClosedBall.val h))

/-! ### Points of the boundary circle -/

/-- The point at the angle `t` of the boundary circle of the closed disc. -/
def discPt (t : ℝ) : ClosedBall 2 :=
  polarChart 1 0 (bpt (-t))

/-- The first coordinate of the point at the angle `t`. -/
theorem discPt_val_zero (t : ℝ) : (discPt t).val 0 = Real.cos t := by
  rw [discPt, polarChart_val, polarPlane_apply_zero, bpt_val_zero, bpt_val_one]
  simp

/-- The second coordinate of the point at the angle `t`. -/
theorem discPt_val_one (t : ℝ) : (discPt t).val 1 = Real.sin t := by
  rw [discPt, polarChart_val, polarPlane_apply_one, bpt_val_zero, bpt_val_one]
  simp

/-- The image of a boundary point of the half-plane under a polar chart. -/
theorem polarChart_bpt (a b u : ℝ) : polarChart a b (bpt u) = discPt (b - a * u) := by
  apply ClosedBall.ext
  ext i
  fin_cases i
  · change (polarChart a b (bpt u)).val 0 = (discPt (b - a * u)).val 0
    rw [discPt_val_zero, polarChart_val, polarPlane_apply_zero, bpt_val_zero, bpt_val_one]
    simp
  · change (polarChart a b (bpt u)).val 1 = (discPt (b - a * u)).val 1
    rw [discPt_val_one, polarChart_val, polarPlane_apply_one, bpt_val_zero, bpt_val_one]
    simp

/-- The points `discPt t` are boundary points of the disc. -/
theorem discPt_mem_boundary (t : ℝ) : discPt t ∈ (𝓡∂ 2).boundary (ClosedBall 2) :=
  (polarChart_mem_boundary_iff 1 0 _).2 (bpt_val_zero _)

/-- The parametrisation of the boundary circle by the angle is continuous. -/
theorem continuous_discPt : Continuous discPt :=
  (contMDiff_polarChart 1 0).continuous.comp (continuous_bpt.comp continuous_neg)

/-- The parametrisation of the boundary circle by the angle has the period `2 π`. -/
theorem discPt_add_int_mul (t : ℝ) (m : ℤ) : discPt (t + m * (2 * Real.pi)) = discPt t := by
  apply ClosedBall.ext
  ext i
  fin_cases i
  · change (discPt (t + m * (2 * Real.pi))).val 0 = (discPt t).val 0
    rw [discPt_val_zero, discPt_val_zero, Real.cos_add_int_mul_two_pi]
  · change (discPt (t + m * (2 * Real.pi))).val 1 = (discPt t).val 1
    rw [discPt_val_one, discPt_val_one, Real.sin_add_int_mul_two_pi]

/-- Two angles with the same point of the boundary circle differ by a multiple of `2 π`. -/
theorem discPt_eq {s t : ℝ} (h : discPt s = discPt t) : ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
  have hc : Real.cos s = Real.cos t := by
    rw [← discPt_val_zero, ← discPt_val_zero, h]
  have hs : Real.sin s = Real.sin t := by
    rw [← discPt_val_one, ← discPt_val_one, h]
  refine Circle.exp_eq_exp.1 (Circle.ext ?_)
  rw [Circle.coe_exp, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]

/-- Every point of the boundary circle of the disc has an angle. -/
theorem range_discPt : range discPt = (𝓡∂ 2).boundary (ClosedBall 2) := by
  refine Subset.antisymm (range_subset_iff.2 discPt_mem_boundary) fun p hp => ?_
  rw [ClosedBall.boundary_eq] at hp
  have hn : ‖p.val‖ = 1 := hp
  set w : ℂ := ⟨p.val 0, p.val 1⟩ with hw
  have hw1 : ‖w‖ = 1 := by
    have h2 : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]
      have h3 : ‖p.val‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at h3
      exact h3
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h2, one_pow])
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
  refine ⟨Complex.arg w, ClosedBall.ext ?_⟩
  ext i
  fin_cases i
  · change (discPt (Complex.arg w)).val 0 = p.val 0
    rw [discPt_val_zero, Complex.cos_arg hw0, hw1, div_one]
  · change (discPt (Complex.arg w)).val 1 = p.val 1
    rw [discPt_val_one, Complex.sin_arg, hw1, div_one]

/-! ### Arcs of the boundary circle -/

/-- The arc of the boundary circle of the disc with the angles between `t₀` and `t₁`. -/
def discEdge (t₀ t₁ : ℝ) : Set (ClosedBall 2) :=
  discPt '' Icc t₀ t₁

/-- The arcs of the boundary circle lie in the boundary of the disc. -/
theorem discEdge_subset_boundary (t₀ t₁ : ℝ) :
    discEdge t₀ t₁ ⊆ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rintro _ ⟨t, -, rfl⟩
  exact discPt_mem_boundary t

/-- The parametrisation of the arc `discEdge t₀ t₁` by the closed unit interval, affine in the
angle: it runs from `discPt t₀` to `discPt t₁`. -/
def discEdgeParam (t₀ t₁ : ℝ) (t : unitInterval) : ClosedBall 2 :=
  discPt (t₀ + t * (t₁ - t₀))

/-- The parametrisation `discEdgeParam t₀ t₁` is onto the arc `discEdge t₀ t₁`. -/
theorem range_discEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁) :
    range (discEdgeParam t₀ t₁) = discEdge t₀ t₁ := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 h.ne'
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    have h0 := t.2.1
    have h1 := t.2.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨(u - t₀) / (t₁ - t₀), div_nonneg (by linarith [hu.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hu.2])⟩, ?_⟩
    change discPt (t₀ + (u - t₀) / (t₁ - t₀) * (t₁ - t₀)) = discPt u
    rw [div_mul_cancel₀ _ hne, add_sub_cancel]

/-- For `t₀ < t₁ ≤ t₀ + 1` the parametrisation `discEdgeParam t₀ t₁`, by increasing angle, is the
restriction `t ↦ ψ (0, -t)` of an orientation-preserving chart `ψ` of the disc at its
boundary: the counterclockwise direction is that of the boundary of the disc. -/
theorem exists_isOrientedHalfDisc_discEdgeParam {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : t₁ ≤ t₀ + 1) :
    ∃ ψ : EuclideanHalfSpace 2 → ClosedBall 2, IsOrientedHalfDisc (ClosedBall.orientation 2) ψ ∧
      ∀ t : unitInterval, discEdgeParam t₀ t₁ t = ψ ⟨!₂[0, -(t : ℝ)], by simp⟩ := by
  refine ⟨polarChart (t₁ - t₀) t₀,
    isOrientedHalfDisc_polarChart (sub_pos.2 h) (by linarith) t₀, fun t => ?_⟩
  change discPt (t₀ + t * (t₁ - t₀)) = polarChart (t₁ - t₀) t₀ (bpt (-(t : ℝ)))
  rw [polarChart_bpt]
  congr 1
  ring

end OpenClosedHalfStrip

end

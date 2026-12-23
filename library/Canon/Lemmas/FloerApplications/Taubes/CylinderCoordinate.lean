/-
Functions on a cylinder as functions on the punctured plane.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The exponential coordinate of a cylinder

With `w = exp (2π (S + i t))` the functions of `(S, t)` that are periodic in `t` are the functions
of a nonzero number `w`.

## Main results

* `FarFloer.Taubes.TwistCylinder.expPoint`, `toCoordinate`: the two directions.
* `FarFloer.Taubes.TwistCylinder.toCoordinate_expPoint`: they are inverse to each other.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open Canon.Models.RiemannSphereOnePoint (chartZero chartZero_coe)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The point `exp (2π (S + i t))`. -/
def expPoint (S t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi : ℝ) * ((S : ℂ) + (t : ℂ) * Complex.I))

/-- A function of `(S, t)` in the coordinate `w`; zero at zero. -/
def toCoordinate (u : CylinderField) (w : ℂ) : ℂ :=
  if w = 0 then 0 else u (Real.log ‖w‖ / (2 * Real.pi)) (w.arg / (2 * Real.pi))

theorem expPoint_ne_zero (S t : ℝ) : expPoint S t ≠ 0 := Complex.exp_ne_zero _

theorem norm_expPoint (S t : ℝ) : ‖expPoint S t‖ = Real.exp (2 * Real.pi * S) := by
  rw [expPoint, Complex.norm_exp]
  simp

/-- The coordinates of a non-zero number. -/
theorem expPoint_log {w : ℂ} (hw : w ≠ 0) :
    expPoint (Real.log ‖w‖ / (2 * Real.pi)) (w.arg / (2 * Real.pi)) = w := by
  rw [expPoint]
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_log hw)
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, -Complex.ofReal_div] <;> field_simp

theorem expPoint_add_one (S t : ℝ) : expPoint S (t + 1) = expPoint S t := by
  rw [expPoint, expPoint, show ((2 * Real.pi : ℝ) : ℂ) * ((S : ℂ) + ((t + 1 : ℝ) : ℂ) * Complex.I) =
    ((2 * Real.pi : ℝ) : ℂ) * ((S : ℂ) + (t : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A periodic function is read back at the point of its coordinates. -/
theorem toCoordinate_expPoint {u : CylinderField} (hu : ∀ s, Function.Periodic (u s) 1) (S t : ℝ) :
    toCoordinate u (expPoint S t) = u S t := by
  set w := expPoint S t with hwd
  have hw : w ≠ 0 := expPoint_ne_zero S t
  rw [toCoordinate, if_neg hw, hwd, norm_expPoint, Real.log_exp, ← hwd]
  have e : Complex.exp ((w.arg : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hwd, norm_expPoint] at h1
    rw [← hwd] at h1
    have h2 : w = (Real.exp (2 * Real.pi * S) : ℂ) *
        Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      rw [hwd, expPoint, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    conv_rhs at h1 => rw [h2]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hn' : w.arg = 2 * Real.pi * t + n * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  rw [show 2 * Real.pi * S / (2 * Real.pi) = S by field_simp,
    show w.arg / (2 * Real.pi) = t + n * 1 by rw [hn']; field_simp]
  exact (hu S).int_mul n t

/-- Functions in the coordinates of an end are periodic. -/
theorem periodic_comp_expPoint (f : ℂ → ℂ) (s : ℝ) :
    Function.Periodic ((fun S t => f (expPoint S t)) s) 1 := fun t => by
  simp only [expPoint_add_one]

/-- A smooth function of `w` is smooth in the coordinates. -/
theorem contDiff_comp_expPoint {f : ℂ → ℂ} (hf : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℝ ∞ f w) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => f (expPoint q.1 q.2) := by
  refine contDiff_iff_contDiffAt.2 fun q => (hf _ (expPoint_ne_zero _ _)).comp q ?_
  refine ((Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))).contDiffAt

/-- A smooth periodic function is smooth in the coordinate `w`. -/
theorem contDiffAt_toCoordinate {u : CylinderField} (hu : IsPeriodicField u) {w₀ : ℂ}
    (h₀ : w₀ ≠ 0) : ContDiffAt ℝ ∞ (toCoordinate u) w₀ := by
  let B : ℂ → ℝ × ℝ := fun w => ((Real.log ‖w₀‖ + (Complex.log (w / w₀)).re) / (2 * Real.pi),
    (w₀.arg + (Complex.log (w / w₀)).im) / (2 * Real.pi))
  have hl : ContDiffAt ℝ ∞ (fun w => Complex.log (w / w₀)) w₀ :=
    ((Complex.contDiffAt_log (by simp [h₀, Complex.one_mem_slitPlane])).comp w₀
      (contDiffAt_id.div_const w₀)).restrict_scalars ℝ
  have hB : ContDiffAt ℝ ∞ B w₀ :=
    ((contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp w₀ hl)).div_const _).prodMk
      ((contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp w₀ hl)).div_const _)
  refine ((hu.smooth.contDiffAt).comp w₀ hB).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h₀] with w hw
  have e : expPoint (B w).1 (B w).2 = w := by
    rw [expPoint]
    refine Eq.trans (congrArg Complex.exp (a₂ := Complex.log w₀ + Complex.log (w / w₀)) ?_) ?_
    · apply Complex.ext <;> simp [B, Complex.log_re, Complex.log_im, -Complex.ofReal_div] <;>
        field_simp
    · rw [Complex.exp_add, Complex.exp_log h₀, Complex.exp_log (div_ne_zero hw h₀),
        mul_div_cancel₀ w h₀]
  show toCoordinate u w = u (B w).1 (B w).2
  conv_lhs => rw [← e]
  exact toCoordinate_expPoint hu.periodic _ _

theorem toCoordinate_zero (u : CylinderField) : toCoordinate u 0 = 0 := if_pos rfl

/-- The bounds of a function in the coordinates are those of the admitted functions. -/
theorem norm_toCoordinate_le {u : CylinderField} {C a : ℝ} {P : ℝ → Prop}
    (h : ∀ S, P S → ∀ t, ‖u S t‖ ≤ C * Real.exp (a * S)) {w : ℂ} (hw : w ≠ 0)
    (hP : P (Real.log ‖w‖ / (2 * Real.pi))) :
    ‖toCoordinate u w‖ ≤ C * Real.exp (a * (Real.log ‖w‖ / (2 * Real.pi))) := by
  rw [toCoordinate, if_neg hw]
  exact h _ hP _

theorem mfderiv_chartZero_symm (w : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartZero.symm : ℂ → OnePoint ℂ) w) =
      ContinuousLinearMap.id ℝ ℂ := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartZero.symm : ℂ → OnePoint ℂ) w
      (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
    simp [writtenInExtChartAt, extChartAt, Function.comp_def, chartAt_self_eq]
    exact (hasFDerivAt_id w).hasFDerivWithinAt.congr (fun v _ => chartZero_coe v) (chartZero_coe w)
  exact h.mfderiv

/-- Smoothness on the sphere is smoothness in the coordinate `z`. -/
theorem contMDiffAt_coe_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {g : OnePoint ℂ → N} {w₀ : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g (w₀ : OnePoint ℂ)) :
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (fun w : ℂ => g w) w₀ := by
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨OnePoint.isOpenEmbedding_coe.continuousAt_iff.2 h.1, ?_⟩
  have e : chartAt ℂ (w₀ : OnePoint ℂ) = chartZero := rfl
  simpa [extChartAt, e, Function.comp_def, chartAt_self_eq] using h.2

end FarFloer.Taubes.TwistCylinder

end

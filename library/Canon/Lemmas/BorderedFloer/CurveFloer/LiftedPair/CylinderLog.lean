/-
The punctured complex plane as the cylinder covered by the plane.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The cylinder

The map `z ↦ exp (2π i z)` covers the punctured complex plane by the plane, with deck translation
`1`.  Continuous maps of the plane to the punctured plane lift through it, and the lifts of smooth
maps are smooth.

## Main definitions

* `BorderedFloer.CurveFloer.Cylinder.cyl`: the covering map.
* `BorderedFloer.CurveFloer.Cylinder.cylLog`: its local inverse near a given point.

## Main results

* `BorderedFloer.CurveFloer.Cylinder.exists_lift`: lifts exist.
* `BorderedFloer.CurveFloer.Cylinder.exists_eq_add_int`: two lifts differ by an integer.
-/

open Complex Filter Topology Set
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer.Cylinder

/-- The covering of the punctured plane by the plane. -/
def cyl (z : ℂ) : ℂ :=
  exp (2 * (Real.pi : ℂ) * I * z)

/-- The local inverse of `cyl` near the point `z₀` of the plane. -/
def cylLog (z₀ w : ℂ) : ℂ :=
  z₀ + log (w / cyl z₀) / (2 * (Real.pi : ℂ) * I)

/-- The factor in the exponent is not zero. -/
theorem two_pi_I_ne : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]

/-- The covering avoids the origin. -/
theorem cyl_ne_zero (z : ℂ) : cyl z ≠ 0 :=
  exp_ne_zero _

/-- Two points have the same image exactly when they differ by an integer. -/
theorem cyl_eq_iff {z w : ℂ} : cyl z = cyl w ↔ ∃ n : ℤ, z = w + n := by
  rw [cyl, cyl, exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => mul_left_cancel₀ two_pi_I_ne ?_, fun h => ?_⟩
  · linear_combination h
  · rw [h]
    ring

/-- The covering is invariant under integer translations. -/
theorem cyl_add_int (z : ℂ) (n : ℤ) : cyl (z + n) = cyl z :=
  cyl_eq_iff.2 ⟨n, rfl⟩

/-- The covering is invariant under translation by one. -/
theorem cyl_add_one (z : ℂ) : cyl (z + 1) = cyl z := by
  simpa using cyl_add_int z 1

/-- The derivative of the covering. -/
theorem hasDerivAt_cyl (z : ℂ) : HasDerivAt cyl (2 * (Real.pi : ℂ) * I * cyl z) z := by
  unfold cyl
  simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * I)).cexp

/-- The covering is smooth. -/
theorem contDiff_cyl : ContDiff ℝ ∞ cyl :=
  Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- The covering is continuous. -/
theorem continuous_cyl : Continuous cyl :=
  contDiff_cyl.continuous

/-- The image of a point lies on the unit circle exactly when the point is real. -/
theorem norm_cyl_eq_one_iff {z : ℂ} : ‖cyl z‖ = 1 ↔ z.im = 0 := by
  simp [cyl, norm_exp, Real.pi_ne_zero]

/-- `cylLog z₀` is a section of the covering off the origin. -/
theorem cyl_cylLog (z₀ : ℂ) {w : ℂ} (hw : w ≠ 0) : cyl (cylLog z₀ w) = w := by
  rw [cylLog, cyl, mul_add, exp_add, mul_div_cancel₀ _ two_pi_I_ne,
    exp_log (div_ne_zero hw (cyl_ne_zero _))]
  exact mul_div_cancel₀ w (cyl_ne_zero z₀)

/-- `cylLog z₀` sends the image of `z₀` to `z₀`. -/
theorem cylLog_cyl (z₀ : ℂ) : cylLog z₀ (cyl z₀) = z₀ := by
  simp [cylLog, div_self (cyl_ne_zero z₀)]

/-- `cylLog z₀` is smooth near the image of `z₀`. -/
theorem contDiffAt_cylLog (z₀ : ℂ) : ContDiffAt ℝ ∞ (cylLog z₀) (cyl z₀) := by
  have h : ContDiffAt ℂ ∞ (fun w => log (w / cyl z₀)) (cyl z₀) :=
    (Complex.contDiffAt_log (by simp [div_self (cyl_ne_zero z₀)])).comp (cyl z₀)
      (contDiffAt_id.div_const _)
  exact contDiffAt_const.add ((h.restrict_scalars ℝ).div_const _)

/-- The derivative of `cylLog z₀` at the image of `z₀`. -/
theorem hasDerivAt_cylLog (z₀ : ℂ) :
    HasDerivAt (cylLog z₀) (2 * (Real.pi : ℂ) * I * cyl z₀)⁻¹ (cyl z₀) := by
  have h1 : (cyl z₀) / cyl z₀ ∈ slitPlane := by simp [div_self (cyl_ne_zero z₀)]
  have hd : HasDerivAt (fun w : ℂ => w / cyl z₀) (1 / cyl z₀) (cyl z₀) :=
    (hasDerivAt_id' (cyl z₀)).div_const _
  have h := (((hasStrictDerivAt_log h1).hasDerivAt.comp_of_eq (cyl z₀) hd rfl).div_const
    (2 * (Real.pi : ℂ) * I)).const_add z₀
  refine h.congr_deriv ?_
  rw [div_self (cyl_ne_zero z₀), inv_one, one_mul, one_div, mul_inv, div_eq_mul_inv, mul_comm]

/-- A continuous lift is, near each point, the composite with `cylLog`. -/
theorem eventuallyEq_cylLog {A : Type*} [TopologicalSpace A] {f g : A → ℂ} {a : A}
    (hf : ContinuousAt f a) (h : ∀ b, cyl (f b) = g b) :
    f =ᶠ[𝓝 a] fun b => cylLog (f a) (g b) := by
  have h0 : Tendsto (fun b => (2 * (Real.pi : ℂ) * I * (f b - f a)).im) (𝓝 a) (𝓝 0) := by
    have : ContinuousAt (fun b => (2 * (Real.pi : ℂ) * I * (f b - f a)).im) a := by fun_prop
    simpa using this.tendsto
  filter_upwards [h0.eventually (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)] with b hb
  have e : cyl (f b) / cyl (f a) = exp (2 * (Real.pi : ℂ) * I * (f b - f a)) := by
    rw [mul_sub, exp_sub]
    rfl
  rw [cylLog, ← h b, e, log_exp hb.1 hb.2.le, mul_div_cancel_left₀ _ two_pi_I_ne,
    add_sub_cancel]

/-- A continuous lift of a smooth map is smooth. -/
theorem contDiffAt_of_cyl_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    {a : E} (hf : ContinuousAt f a) (h : ∀ b, cyl (f b) = g b) (hg : ContDiffAt ℝ ∞ g a) :
    ContDiffAt ℝ ∞ f a := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_cylLog hf h)
  have e : cyl (f a) = g a := h a
  exact (e ▸ contDiffAt_cylLog (f a) : ContDiffAt ℝ ∞ (cylLog (f a)) (g a)).comp a hg

/-- Two lifts on a connected space differ by an integer. -/
theorem exists_eq_add_int {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ b, cyl (f b) = cyl (g b)) :
    ∃ n : ℤ, ∀ b, f b = g b + n := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact ⟨0, fun b => (hA.false b).elim⟩
  obtain ⟨n, hn⟩ := cyl_eq_iff.1 (h a₀)
  refine ⟨n, fun b => ?_⟩
  have hloc : IsLocallyConstant fun b => f b - g b :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
      filter_upwards [eventuallyEq_cylLog hf.continuousAt h,
        eventuallyEq_cylLog (g := fun b => cyl (g b)) (hg.continuousAt (x := a)) fun _ => rfl]
        with b h1 h2
      simp only [cylLog, h a] at h1 h2
      linear_combination h1 - h2
  have := hloc.apply_eq_of_preconnectedSpace b a₀
  linear_combination this + hn

/-- Maps of the plane to the punctured plane lift to the plane. -/
theorem exists_lift {g : ℂ → ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) :
    ∃ f : ℂ → ℂ, Continuous f ∧ ∀ z, cyl (f z) = g z := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z => (⟨g z, h0 z⟩ : {z : ℂ // z ≠ 0}), hg.subtype_mk _⟩ 0 (log (g 0))
    (Subtype.ext (exp_log (h0 0)))
  refine ⟨fun z => F z / (2 * (Real.pi : ℂ) * I), F.continuous.div_const _, fun z => ?_⟩
  rw [cyl, mul_div_cancel₀ _ two_pi_I_ne]
  exact congrArg Subtype.val (congrFun hF z)

end BorderedFloer.CurveFloer.Cylinder

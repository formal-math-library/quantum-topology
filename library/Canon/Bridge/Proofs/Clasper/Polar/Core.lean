/-
The standard core of a graph clasper in polar coordinates about its constituent.
-/
import Canon.Lemmas.Clasper.ClaspSupport
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The standard core as a polar graph

The core of the standard solid torus is a circle of radius `2` about `1`, with heights.  Seen from
the origin it is the polar graph of `Clasper.Polar.coreRadius`, and its real annulus is the graph
of `Clasper.Polar.coreSurface` over the plane.

## Main definitions and results

* `Clasper.Polar.polarPoint`, `Clasper.Polar.coreRadius`, `Clasper.Polar.coreSurface`,
  `Clasper.Polar.coreHeight`: the polar coordinates and the core in them.
* `Clasper.Polar.stdTube_real`: the real annulus is on the graph of the surface.
* `Clasper.Polar.polarPoint_arg`, `Clasper.Polar.exists_stdTube_eq`: the core and the polar graph
  have the same points.
* `Clasper.Polar.exists_argBranch`: smooth branches of the argument.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Clasper.Polar

/-- The point of height `h` over the point with the polar coordinates `ρ`, `φ`. -/
def polarPoint (φ ρ h : ℝ) : ℝ × ℂ := (h, (ρ : ℂ) * Complex.exp (φ * Complex.I))

/-- The distance from the origin of the point of the standard core in the direction `φ`. -/
def coreRadius (φ : ℝ) : ℝ := cos φ + √(cos φ ^ 2 + 3)

/-- The height, extended along the rays from `1`, of the standard core. -/
def coreSurface (ζ : ℂ) : ℝ := -((((ζ - 1) / (‖ζ - 1‖ : ℂ)) ^ 3).im) / 4

/-- The height of the standard core in the direction `φ`. -/
def coreHeight (φ : ℝ) : ℝ := coreSurface (coreRadius φ * Complex.exp (φ * Complex.I))

/-! ### The radius -/

theorem contDiff_coreRadius : ContDiff ℝ ∞ coreRadius :=
  contDiff_cos.add (((contDiff_cos.pow 2).add contDiff_const).sqrt fun φ => by positivity)

theorem periodic_coreRadius : Periodic coreRadius (2 * π) := fun φ => by
  simp [coreRadius, cos_add_two_pi]

theorem sqrt_sq_eq (φ : ℝ) : √(cos φ ^ 2 + 3) ^ 2 = cos φ ^ 2 + 3 :=
  Real.sq_sqrt (by positivity)

theorem one_le_coreRadius (φ : ℝ) : 1 ≤ coreRadius φ := by
  have h := sqrt_sq_eq φ
  have h0 := Real.sqrt_nonneg (cos φ ^ 2 + 3)
  have h1 := neg_one_le_cos φ
  rw [coreRadius]
  nlinarith

theorem coreRadius_pos (φ : ℝ) : 0 < coreRadius φ := one_pos.trans_le (one_le_coreRadius φ)

/-- The radius solves the equation of the circle. -/
theorem coreRadius_sq (φ : ℝ) : coreRadius φ ^ 2 = 2 * cos φ * coreRadius φ + 3 := by
  rw [coreRadius]
  linear_combination sqrt_sq_eq φ

/-- The polar graph of the radius is the circle of radius `2` about `1`. -/
theorem norm_coreRadius_sub_one (φ : ℝ) :
    ‖(coreRadius φ : ℂ) * Complex.exp (φ * Complex.I) - 1‖ = 2 := by
  rw [← pow_left_inj₀ (norm_nonneg _) two_pos.le two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination coreRadius_sq φ + coreRadius φ ^ 2 * Real.sin_sq_add_cos_sq φ

/-- The circle of radius `2` about `1` is the polar graph of the radius. -/
theorem norm_eq_coreRadius_arg {ζ : ℂ} (h : ‖ζ - 1‖ = 2) : ‖ζ‖ = coreRadius ζ.arg := by
  have hq : ‖ζ - 1‖ ^ 2 = 4 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at hq
  simp at hq
  have hn : ‖ζ‖ ^ 2 = ζ.re * ζ.re + ζ.im * ζ.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ζ.re = ‖ζ‖ * cos ζ.arg := by rw [Complex.norm_mul_cos_arg]
  have hR := coreRadius_sq ζ.arg
  have hR0 := coreRadius_pos ζ.arg
  have h0 := norm_nonneg ζ
  have hs : ‖ζ‖ ^ 2 = 2 * cos ζ.arg * ‖ζ‖ + 3 := by nlinarith
  have h1 : (‖ζ‖ - coreRadius ζ.arg) * (‖ζ‖ + coreRadius ζ.arg - 2 * cos ζ.arg) = 0 := by
    linear_combination hs - hR
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · nlinarith

/-! ### The surface -/

theorem contDiffAt_coreSurface {ζ : ℂ} (h : ζ ≠ 1) : ContDiffAt ℝ ∞ coreSurface ζ := by
  have h1 : ContDiffAt ℝ ∞ (fun ζ : ℂ => ζ - 1) ζ := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun ζ : ℂ => ((‖ζ - 1‖ : ℝ) : ℂ)) ζ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (h1.norm ℝ (sub_ne_zero.2 h))
  have h3 := (h1.mul (h2.inv (by simpa using sub_ne_zero.2 h))).pow 3
  exact ((Complex.imCLM.contDiff.contDiffAt.comp ζ h3).neg).div_const 4

theorem abs_coreSurface_le (ζ : ℂ) : |coreSurface ζ| ≤ 1 / 4 := by
  have h : |(((ζ - 1) / (‖ζ - 1‖ : ℂ)) ^ 3).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_pow, norm_div, Complex.norm_real, norm_norm]
    exact pow_le_one₀ (by positivity) (div_self_le_one _)
  rw [coreSurface, abs_div, abs_neg]
  norm_num
  linarith

/-- The real annulus of the standard solid torus is on the graph of the surface. -/
theorem stdTube_real (t : ℝ) {a : ℝ} (ha : -40 < a) :
    stdTube (t, (a : ℂ)) = (coreSurface (stdTube (t, (a : ℂ))).2, (stdTube (t, (a : ℂ))).2) := by
  refine Prod.ext ?_ rfl
  have hr : (0 : ℝ) < 2 + a / 20 := by linarith
  simp only [stdTube, coreSurface, add_sub_cancel_left, Complex.ofReal_re, Complex.ofReal_im]
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg hr.le, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne'),
    ← Complex.exp_nat_mul, ← mul_assoc,
    show ((3 : ℕ) : ℂ) * (t : ℂ) = ((3 * t : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- A point of the standard core is the point of the polar graph in its direction. -/
theorem polarPoint_arg (t : ℝ) :
    polarPoint (stdTube (t, 0)).2.arg (coreRadius (stdTube (t, 0)).2.arg)
      (coreHeight (stdTube (t, 0)).2.arg) = stdTube (t, 0) := by
  have h0 := stdTube_real t (a := 0) (by norm_num)
  rw [Complex.ofReal_zero] at h0
  set ζ := (stdTube (t, 0)).2 with hζ
  have h : ‖ζ - 1‖ = 2 := by
    simp [hζ, stdTube, Complex.norm_exp_ofReal_mul_I]
  have hp : (coreRadius ζ.arg : ℂ) * Complex.exp (ζ.arg * Complex.I) = ζ := by
    rw [← norm_eq_coreRadius_arg h, Complex.norm_mul_exp_arg_mul_I]
  rw [polarPoint, coreHeight, hp]
  exact h0.symm

/-- Every point of the polar graph is a point of the standard core. -/
theorem exists_stdTube_eq (φ : ℝ) :
    ∃ t, stdTube (t, 0) = polarPoint φ (coreRadius φ) (coreHeight φ) := by
  set ζ := (coreRadius φ : ℂ) * Complex.exp (φ * Complex.I) with hζ
  refine ⟨(ζ - 1).arg, ?_⟩
  have h : (stdTube ((ζ - 1).arg, 0)).2 = ζ := by
    have := Complex.norm_mul_exp_arg_mul_I (ζ - 1)
    rw [norm_coreRadius_sub_one] at this
    simp only [stdTube, Complex.zero_re, zero_div, add_zero]
    rw [this]
    ring
  have h0 := stdTube_real (ζ - 1).arg (a := 0) (by norm_num)
  rw [Complex.ofReal_zero, h] at h0
  exact h0

theorem periodic_coreHeight : Periodic coreHeight (2 * π) := fun φ => by
  simp only [coreHeight, periodic_coreRadius φ]
  congr 2
  push_cast
  rw [add_mul, Complex.exp_periodic]

theorem abs_coreHeight_le (φ : ℝ) : |coreHeight φ| ≤ 1 / 4 := abs_coreSurface_le _

theorem contDiff_coreHeight : ContDiff ℝ ∞ coreHeight := by
  refine contDiff_iff_contDiffAt.2 fun φ => ?_
  have h : ContDiff ℝ ∞ fun φ : ℝ => (coreRadius φ : ℂ) * Complex.exp (φ * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_coreRadius).mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  refine (contDiffAt_coreSurface fun e => ?_).comp φ h.contDiffAt
  have := norm_coreRadius_sub_one φ
  rw [e] at this
  norm_num at this

/-! ### The argument -/

/-- A periodic function takes equal values at equal angles. -/
theorem periodic_eq {α : Type*} {f : ℝ → α} (hf : Periodic f (2 * π)) {s t : ℝ}
    (h : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I)) : f s = f t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  rw [h1]
  exact hf.int_mul n t

/-- Near every point other than the origin there is a smooth branch of the argument. -/
theorem exists_argBranch {ζ : ℂ} (h : ζ ≠ 0) :
    ∃ θ : ℂ → ℝ, ContDiffAt ℝ ∞ θ ζ ∧ ∀ᶠ η in 𝓝 ζ,
      Complex.exp (θ η * Complex.I) = Complex.exp (η.arg * Complex.I) := by
  have key : ∀ z ∈ Complex.slitPlane, ContDiffAt ℝ ∞ Complex.arg z := fun z hz => by
    have h1 := Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz (n := ∞)).restrict_scalars ℝ)
    exact h1.congr_of_eventuallyEq (.of_forall fun w => (Complex.log_im w).symm)
  by_cases hs : ζ ∈ Complex.slitPlane
  · exact ⟨Complex.arg, key ζ hs, .of_forall fun _ => rfl⟩
  have hn : -ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hs ⊢
    simp only [not_or, not_lt, not_not] at hs
    simp only [Complex.neg_re, Complex.neg_im, neg_ne_zero]
    refine Or.inl (neg_pos.2 (lt_of_le_of_ne hs.1 fun e => h (Complex.ext ?_ hs.2)))
    simpa using e
  refine ⟨fun η => (-η).arg + π, ((key _ hn).comp ζ contDiffAt_id.neg).add contDiffAt_const, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds h] with η hη
  have hne : ((‖η‖ : ℝ) : ℂ) ≠ 0 := by simpa using hη
  refine mul_left_cancel₀ hne ?_
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.norm_mul_exp_arg_mul_I, ← mul_assoc,
    ← norm_neg η, Complex.norm_mul_exp_arg_mul_I]
  ring

/-- A periodic function of the argument is smooth off the origin. -/
theorem contDiffAt_comp_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2 * π)) {ζ : ℂ} (h : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun η => f η.arg) ζ := by
  obtain ⟨θ, hθ, he⟩ := exists_argBranch h
  exact (hf.contDiffAt.comp ζ hθ).congr_of_eventuallyEq
    (he.mono fun η hη => periodic_eq hp hη.symm)

end Clasper.Polar

/-
The cores of bands as simple closed curves.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Other.Proofs.Skein.Curves

/-!
# The cores of bands as simple closed curves

* `WaldhausenSphere.Band.circleCurve`: the core, run through with period one.
* `WaldhausenSphere.Band.range_circleCurve`, `WaldhausenSphere.Band.velocity_circleCurve`.
-/

open Set Metric Function
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere.Band

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

private theorem norm_turn (t : ℝ) : ‖Complex.exp (2 * π * Complex.I * t)‖ = 1 := by
  rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem hasDerivAt_turn (t : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (2 * π * Complex.I
    * u))
    ((2 * π) • (Complex.I * Complex.exp (2 * π * Complex.I * t))) t := by
  have h1 := ((hasDerivAt_id' t).ofReal_comp).const_mul (2 * π * Complex.I : ℂ)
  convert h1.cexp using 1
  rw [Complex.real_smul]
  push_cast
  ring

private theorem mfderiv_turn (a : Band h) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => a.toFun (Complex.exp (2 * π * Complex.I * u))) t (1 : ℝ) =
      (2 * π) • a.velocity (Complex.exp (2 * π * Complex.I * t)) := by
  have ha := ((a.contMDiffAt (norm_mem (norm_turn t))).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 := ha.comp t (hasDerivAt_turn t).hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun h3.mfderiv (1 : ℝ)).trans ?_
  set w : ℂ := Complex.I * Complex.exp (2 * π * Complex.I * t)
  show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun (Complex.exp (2 * π * Complex.I * t))
    (ContinuousLinearMap.toSpanSingleton ℝ ((2 * π) • w) 1) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact map_smul _ (2 * π : ℝ) w

/-- The velocity of a band along its core does not vanish. -/
theorem velocity_ne_zero (a : Band h) {z : ℂ} (hz : ‖z‖ = 1) : a.velocity z ≠ 0 := by
  intro h0
  obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z (norm_mem hz)
  have ha := (a.contMDiffAt (norm_mem hz)).mdifferentiableAt (n := (∞ : WithTop ℕ∞)) (by simp)
  have hc := mfderiv_comp z (hP.mdifferentiableAt (by simp)) ha
  rw [(show P ∘ a.toFun =ᶠ[nhds z] id from hPa).mfderiv_eq, mfderiv_id] at hc
  have h1 := DFunLike.congr_fun hc (Complex.I * z)
  have h2 : (Complex.I * z : ℂ) = 0 := h1.trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P (a.toFun z)) h0).trans (map_zero _))
  rw [mul_eq_zero, or_iff_right Complex.I_ne_zero] at h2
  simp [h2] at hz

/-- The core of a band as a simple closed curve of period one. -/
def circleCurve (a : Band h) : Canon.SimpleClosedCurve (𝓡 3) N where
  toFun t := a.toFun (Complex.exp (2 * π * Complex.I * t))
  contMDiff_toFun t := by
    refine (a.contMDiffAt (norm_mem (norm_turn t))).comp t ?_
    exact (ContDiff.contMDiff ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp :
      ContDiff ℝ ∞ fun u : ℝ => Complex.exp (2 * π * Complex.I * u))) t
  periodic t := by
    show a.toFun _ = a.toFun _
    congr 1
    rw [show (2 * π * Complex.I * ((t + 1 : ℝ) : ℂ)) = 2 * π * Complex.I * t + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  injective_mod s t e := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (a.injOn (norm_mem (norm_turn s)) (norm_mem (norm_turn t)) e)
    refine ⟨-n, ?_⟩
    have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have h1 : ((s : ℂ)) = ((t : ℂ)) + n := mul_left_cancel₀ hπ (by rw [hn]; ring)
    have h2 : s = t + n := by exact_mod_cast h1
    rw [h2]; push_cast; ring
  immersion t h0 := by
    rw [mfderiv_turn] at h0
    exact a.velocity_ne_zero (norm_turn t)
      ((smul_eq_zero.1 h0).resolve_left (by positivity))

theorem circleCurve_apply (a : Band h) (t : ℝ) :
    a.circleCurve t = a.toFun (Complex.exp (2 * π * Complex.I * t)) := rfl

/-- Every point of the unit circle is a turn. -/
theorem exists_turn_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, Complex.exp (2 * π * Complex.I * t) = z := by
  refine ⟨z.arg / (2 * π), ?_⟩
  have hz' := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at hz'
  refine Eq.trans (congrArg Complex.exp ?_) hz'
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The curve runs through the core. -/
theorem range_circleCurve (a : Band h) : a.circleCurve.range = a.core := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_turn t))
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, rfl⟩ := exists_turn_eq (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨t, rfl⟩

/-- The velocity of the curve is that of the band, stretched by a turn. -/
theorem velocity_circleCurve (a : Band h) (t : ℝ) :
    a.circleCurve.velocity t = (2 * π) • a.velocity (Complex.exp (2 * π * Complex.I * t)) :=
  mfderiv_turn a t

end WaldhausenSphere.Band

end

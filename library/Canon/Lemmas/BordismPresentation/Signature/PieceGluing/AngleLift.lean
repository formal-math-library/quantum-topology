/-
Maps of the plane which preserve the distance to the origin and move the angle.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Angle maps of the plane

A map `m` of the line with `m (θ + 2π) = m θ + 2π` moves the angle of the points of the plane:
the point `r e^{iθ}` goes to `r e^{i m θ}`.

## Main definitions

* `BordismPresentation.Signature.IsAngleLift m`: `m (θ + 2π) = m θ + 2π`.
* `BordismPresentation.Signature.angleMap m`: the map `r e^{iθ} ↦ r e^{i m θ}`.

## Main results

* `angleMap_exp`, `angleMap_angleMap`: the value at `r e^{iθ}`, and composites.
* `contDiffAt_angleMap`: a smooth family of angle maps is jointly smooth off the origin.
* `contDiffAt_of_left_inverse`: the inverses of a smooth family of maps of the line with
  nowhere vanishing derivative are jointly smooth.
-/

open Set Function Filter Topology Complex Real
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-- The map `m` of the line is a lift of a map of angles: `m (θ + 2π) = m θ + 2π`. -/
def IsAngleLift (m : ℝ → ℝ) : Prop := ∀ θ, m (θ + 2 * π) = m θ + 2 * π

/-- A lift of a map of angles commutes with the translations by the multiples of `2π`. -/
theorem IsAngleLift.add_int_mul {m : ℝ → ℝ} (hm : IsAngleLift m) (θ : ℝ) (k : ℤ) :
    m (θ + k * (2 * π)) = m θ + k * (2 * π) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h := hm (θ + (n : ℤ) * (2 * π))
    rw [ih] at h
    push_cast at h ⊢
    rw [show θ + ((n : ℝ) + 1) * (2 * π) = θ + (n : ℝ) * (2 * π) + 2 * π by ring, h]
    ring
  | pred n ih =>
    have h := hm (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * π))
    push_cast at h ih ⊢
    rw [show θ + (-(n : ℝ) - 1) * (2 * π) + 2 * π = θ + -(n : ℝ) * (2 * π) by ring, ih] at h
    linarith

/-- A convex combination of lifts of maps of angles is a lift of a map of angles. -/
theorem IsAngleLift.blend {m n : ℝ → ℝ} (hm : IsAngleLift m) (hn : IsAngleLift n) (a : ℝ) :
    IsAngleLift fun θ => (1 - a) * m θ + a * n θ := fun θ => by
  change (1 - a) * m (θ + 2 * π) + a * n (θ + 2 * π) = (1 - a) * m θ + a * n θ + 2 * π
  rw [hm θ, hn θ]
  ring

/-- A left inverse of a surjective lift of a map of angles is a lift of a map of angles. -/
theorem IsAngleLift.of_leftInverse {m n : ℝ → ℝ} (hm : IsAngleLift m) (hn : LeftInverse n m)
    (hs : Surjective m) : IsAngleLift n := fun z => by
  obtain ⟨θ, rfl⟩ := hs z
  rw [← hm θ, hn, hn]

/-- The map of the plane which sends `r e^{iθ}` to `r e^{i m θ}`. -/
def angleMap (m : ℝ → ℝ) (z : ℂ) : ℂ := ‖z‖ * exp (m (arg z) * I)

/-- An angle map preserves the distance to the origin. -/
theorem norm_angleMap (m : ℝ → ℝ) (z : ℂ) : ‖angleMap m z‖ = ‖z‖ := by
  rw [angleMap, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]

/-- An angle map fixes the origin. -/
@[simp] theorem angleMap_zero (m : ℝ → ℝ) : angleMap m 0 = 0 := by simp [angleMap]

/-- An angle map sends `r e^{iθ}` to `r e^{i m θ}`, for any angle `θ`. -/
theorem angleMap_exp {m : ℝ → ℝ} (hm : IsAngleLift m) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    angleMap m (r * exp (θ * I)) = r * exp (m θ * I) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have harg : (arg ((r : ℂ) * exp (θ * I)) : Real.Angle) = θ := by
    rw [arg_mul_coe_angle (by exact_mod_cast hr.ne') (exp_ne_zero _),
      arg_ofReal_of_nonneg hr.le, Real.Angle.coe_zero, zero_add,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← one_mul ((Real.cos θ : ℂ) + _)]
    exact_mod_cast arg_mul_cos_add_sin_mul_I_coe_angle one_pos θ
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg
  have hk' : arg ((r : ℂ) * exp (θ * I)) = θ + k * (2 * π) := by linarith
  rw [angleMap, hk', hm.add_int_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- An angle map which fixes the angle of a point fixes the point. -/
theorem angleMap_eq_self {m : ℝ → ℝ} {z : ℂ} (h : m (arg z) = arg z) : angleMap m z = z := by
  rw [angleMap, h, norm_mul_exp_arg_mul_I]

/-- The composite of two angle maps is the angle map of the composite. -/
theorem angleMap_angleMap {m n : ℝ → ℝ} (hn : IsAngleLift n) (z : ℂ) :
    angleMap n (angleMap m z) = angleMap (n ∘ m) z :=
  angleMap_exp hn (norm_nonneg z) _

/-- An angle map with a left inverse lift is injective. -/
theorem leftInverse_angleMap {m n : ℝ → ℝ} (hn : IsAngleLift n) (h : LeftInverse n m) :
    LeftInverse (angleMap n) (angleMap m) := fun z => by
  rw [angleMap_angleMap hn, h.comp_eq_id]
  exact angleMap_eq_self rfl

/-- An angle map is continuous at the origin, uniformly in the map. -/
theorem tendsto_angleMap_zero {X : Type*} {l : Filter X} {m : X → ℝ → ℝ} {f : X → ℂ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x => angleMap (m x) (f x)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  simpa only [norm_angleMap] using hf

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth family of angle maps, evaluated at a smoothly varying point other than the origin,
is smooth. -/
theorem contDiffAt_angleMap {m : X → ℝ → ℝ} {f : X → ℂ} {x₀ : X}
    (hl : ∀ x, IsAngleLift (m x)) (hm : ∀ θ, ContDiffAt ℝ ∞ (uncurry m) (x₀, θ))
    (hf : ContDiffAt ℝ ∞ f x₀) (h0 : f x₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => angleMap (m x) (f x)) x₀ := by
  set θf : X → ℝ := fun x => arg (f x₀) + (Complex.log (f x / f x₀)).im with hθf
  have hdiv : ContDiffAt ℝ ∞ (fun x => f x / f x₀) x₀ := by
    simp only [div_eq_mul_inv]
    exact hf.mul contDiffAt_const
  have hlog : ContDiffAt ℝ ∞ (fun x => Complex.log (f x / f x₀)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ Complex.log (f x₀ / f x₀) := by
      rw [div_self h0]
      exact (Complex.contDiffAt_log (x := 1) (n := ∞) (by simp)).restrict_scalars ℝ
    exact h1.comp x₀ hdiv
  have hθ : ContDiffAt ℝ ∞ θf x₀ :=
    contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp x₀ hlog)
  have hval : ∀ x, f x = ‖f x‖ * exp (θf x * I) := fun x => by
    have e1 := norm_mul_exp_arg_mul_I (f x / f x₀)
    have e2 := norm_mul_exp_arg_mul_I (f x₀)
    have e3 : f x = f x / f x₀ * f x₀ := by field_simp
    have e4 : ‖f x‖ = ‖f x / f x₀‖ * ‖f x₀‖ := by rw [← norm_mul, ← e3]
    have e5 : exp ((θf x : ℂ) * I) =
        exp ((arg (f x₀) : ℂ) * I) * exp ((arg (f x / f x₀) : ℂ) * I) := by
      simp only [hθf, log_im, ofReal_add, add_mul, Complex.exp_add]
    rw [e4, e5, ofReal_mul]
    calc f x = f x / f x₀ * f x₀ := e3
      _ = (‖f x / f x₀‖ * exp ((arg (f x / f x₀) : ℂ) * I)) *
          (‖f x₀‖ * exp ((arg (f x₀) : ℂ) * I)) := by rw [e1, e2]
      _ = _ := mul_mul_mul_comm _ _ _ _ |>.trans (by rw [mul_comm (Complex.exp _) (Complex.exp _)])
  have hmθ : ContDiffAt ℝ ∞ (fun x => m x (θf x)) x₀ :=
    ContDiffAt.comp x₀ (g := uncurry m) (f := fun x => (x, θf x)) (hm (θf x₀))
      (contDiffAt_id.prodMk hθ)
  have hev : (fun x => angleMap (m x) (f x)) =
      fun x => (‖f x‖ : ℂ) * exp ((m x (θf x) : ℂ) * I) := funext fun x => by
    conv_lhs => rw [hval x]
    exact angleMap_exp (hl x) (norm_nonneg _) _
  rw [hev]
  exact (ofRealCLM.contDiff.contDiffAt.comp x₀ (ContDiffAt.norm ℝ hf h0)).mul
    (((ofRealCLM.contDiff.contDiffAt.comp x₀ hmθ).mul contDiffAt_const).cexp)

variable [CompleteSpace X]

/-- The inverses of a smooth family of maps of the line are jointly smooth at a point where the
derivative along the line does not vanish. -/
theorem contDiffAt_of_left_inverse {g n : X → ℝ → ℝ} {x₀ : X} {θ₀ : ℝ}
    (hg : ContDiffAt ℝ ∞ (uncurry g) (x₀, θ₀)) (hd : deriv (g x₀) θ₀ ≠ 0)
    (hn : ∀ x θ, n x (g x θ) = θ) :
    ContDiffAt ℝ ∞ (uncurry n) (x₀, g x₀ θ₀) := by
  set F : X × ℝ → X × ℝ := fun p => (p.1, uncurry g p) with hF
  have hFc : ContDiffAt ℝ ∞ F (x₀, θ₀) := contDiffAt_fst.prodMk hg
  have hgd : DifferentiableAt ℝ (uncurry g) (x₀, θ₀) := hg.differentiableAt (by simp)
  set G := fderiv ℝ (uncurry g) (x₀, θ₀) with hG
  have hd' : G (0, 1) ≠ 0 := by
    have hline : HasDerivAt (fun θ : ℝ => ((x₀, θ) : X × ℝ)) (0, 1) θ₀ :=
      (hasDerivAt_const θ₀ x₀).prodMk (hasDerivAt_id θ₀)
    have h2 : HasDerivAt (fun θ : ℝ => g x₀ θ) (G (0, 1)) θ₀ :=
      hgd.hasFDerivAt.comp_hasDerivAt θ₀ hline
    rw [← h2.deriv]
    exact hd
  set L : X × ℝ →L[ℝ] X × ℝ := (ContinuousLinearMap.fst ℝ X ℝ).prod G with hL
  set c : ℝ := (G (0, 1))⁻¹ with hc
  set L' : X × ℝ →L[ℝ] X × ℝ := (ContinuousLinearMap.fst ℝ X ℝ).prod
    (c • (ContinuousLinearMap.snd ℝ X ℝ -
      G.comp ((ContinuousLinearMap.fst ℝ X ℝ).prod 0))) with hL'
  have hsplit : ∀ (v : X) (s : ℝ), G (v, s) = G (v, 0) + s * G (0, 1) := fun v s => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    simp
  have hLL : LeftInverse L' L := fun ⟨v, s⟩ => by
    simp only [hL, hL', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, sub_apply,
      ContinuousLinearMap.coe_comp, comp_apply, zero_apply, hsplit v s,
      hc, smul_eq_mul, Prod.mk.injEq, true_and]
    field_simp
    ring
  have hLR : RightInverse L' L := fun ⟨v, s⟩ => by
    simp only [hL, hL', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, sub_apply,
      ContinuousLinearMap.coe_comp, comp_apply, zero_apply,
      smul_eq_mul, Prod.mk.injEq, true_and]
    rw [hsplit v (c * (s - G (v, 0))), hc]
    field_simp
    ring
  set Le : (X × ℝ) ≃L[ℝ] X × ℝ := ContinuousLinearEquiv.equivOfInverse L L' hLL hLR
  have hFd : HasFDerivAt F (Le : X × ℝ →L[ℝ] X × ℝ) (x₀, θ₀) :=
    hasFDerivAt_fst.prodMk hgd.hasFDerivAt
  set ι := hFc.localInverse hFd (by simp)
  have hι : ContDiffAt ℝ ∞ ι (F (x₀, θ₀)) := hFc.to_localInverse hFd (by simp)
  have hr : ∀ᶠ w in 𝓝 (F (x₀, θ₀)), F (ι w) = w :=
    (hFc.hasStrictFDerivAt' hFd (by simp)).eventually_right_inverse
  refine (contDiffAt_snd.comp _ hι).congr_of_eventuallyEq ?_
  filter_upwards [hr] with w hw
  have h1 : (F (ι w)).1 = w.1 := by rw [hw]
  have h2 : (F (ι w)).2 = w.2 := by rw [hw]
  simp only [hF, uncurry] at h1 h2
  change n w.1 w.2 = (ι w).2
  rw [← h2, h1, hn]

end BordismPresentation.Signature

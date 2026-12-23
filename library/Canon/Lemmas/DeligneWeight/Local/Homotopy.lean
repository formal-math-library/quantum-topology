/-
The radial homotopy for forms with logarithmic poles.
-/
import Canon.Lemmas.DeligneWeight.Local.CircleKernel
import Canon.Lemmas.DeligneWeight.Local.Dilation
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter

/-!
# The radial homotopy

Let `T` be a set of coordinates of `ℂ^d` that vanish at `x`, and let `f` be a holomorphic family
of alternating maps on a ball with centre `x`: the values of a form with logarithmic poles on the
vector fields `z_i ∂/∂z_i` for `i ∈ T` and `∂/∂z_i` for the other `i`.  Its pull-backs along the
dilations `z ↦ x + t (z - x)` are holomorphic in the complex factor `t`, also at `t = 0`, where only
the constant terms in the directions of `T` remain.  The contractions of these pull-backs with the
Euler field are integrated over a circle against the kernel `-log (1 - 1 / t) / t`.  This gives a
homotopy between `f` and its constant terms, and it keeps the number of poles.

## Main definitions

* `FurtherNotions.DeligneWeight.radialHomotopy T x f`

## Main results

* `FurtherNotions.DeligneWeight.frameDeriv_radialHomotopy_add`: the homotopy formula.
* `FurtherNotions.DeligneWeight.radialHomotopy_frameDeriv_zero`: the same in degree zero.
* `FurtherNotions.DeligneWeight.radialHomotopy_apply_eq_zero`: the homotopy keeps the number of poles.
-/

open ContinuousAlternatingMap Metric Set Complex

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d n : ℕ} (T : Finset (Fin d)) (x : Fin d → ℂ)

/-- The integrand of the radial homotopy. -/
def radialIntegrand (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ)
    (p : (Fin d → ℂ) × ℂ) : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  (-log (1 - p.2⁻¹) * p.2⁻¹) • contractEuler T x (dilate T x p.2 f) p.1

/-- The **radial homotopy**: the integral of the contractions, with the Euler field, of the
pull-backs of `f` along the dilations with centre `x`. -/
def radialHomotopy (f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ :=
  (2 * Real.pi * I)⁻¹ • ∮ t in C(0, 3 / 2), radialIntegrand T x f (z, t)

variable {T x} {r : ℝ} {z : Fin d → ℂ}

/-- The points and factors where the integrand is considered. -/
def dilationDomain (x : Fin d → ℂ) (r : ℝ) : Set ((Fin d → ℂ) × ℂ) :=
  {p | 1 < ‖p.2‖ ∧ x + p.2 • (p.1 - x) ∈ ball x r}

theorem isOpen_dilationDomain : IsOpen (dilationDomain x r) :=
  (isOpen_lt (f := fun _ => (1 : ℝ)) (g := fun p : (Fin d → ℂ) × ℂ => ‖p.2‖) continuous_const
    (by fun_prop)).inter (isOpen_ball.preimage
      (f := fun p : (Fin d → ℂ) × ℂ => x + p.2 • (p.1 - x)) (by fun_prop))

theorem add_smul_sub_mem_ball {t : ℂ} (hz : z ∈ ball x (r / 2)) (ht : ‖t‖ ≤ 3 / 2) :
    x + t • (z - x) ∈ ball x r := by
  rw [mem_ball_iff_norm] at hz ⊢
  rw [add_sub_cancel_left, norm_smul]
  have h := norm_nonneg (z - x)
  nlinarith

theorem mem_dilationDomain {t : ℂ} (hz : z ∈ ball x (r / 2)) (ht : t ∈ sphere (0 : ℂ) (3 / 2)) :
    (z, t) ∈ dilationDomain x r := by
  have h := mem_sphere_zero_iff_norm.1 ht
  exact ⟨by rw [h]; norm_num, add_smul_sub_mem_ball hz h.le⟩

/-- The integrand is holomorphic in the point and the factor. -/
theorem differentiableOn_radialIntegrand
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ} (hf : DifferentiableOn ℂ f (ball x r)) :
    DifferentiableOn ℂ (radialIntegrand T x f) (dilationDomain x r) := by
  rintro ⟨z, t⟩ ⟨ht, hz⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  have h0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 : DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ => -log (1 - p.2⁻¹) * p.2⁻¹) (z, t) :=
    DifferentiableAt.comp (g := fun t : ℂ => -log (1 - t⁻¹) * t⁻¹) (z, t)
      ((hasDerivAt_neg_log_one_sub_inv ht).differentiableAt.mul (differentiableAt_inv h0))
      differentiableAt_snd
  have h2 : DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ => f (x + p.2 • (p.1 - x))) (z, t) :=
    DifferentiableAt.comp (g := f) (f := fun p : (Fin d → ℂ) × ℂ => x + p.2 • (p.1 - x)) (z, t)
      (hf.differentiableAt (isOpen_ball.mem_nhds hz)) (by fun_prop)
  have h3 : DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ => dilationFrame T p.2) (z, t) :=
    DifferentiableAt.comp (g := dilationFrame T) (z, t)
      (hasDerivAt_dilationFrame T t).differentiableAt differentiableAt_snd
  have h4 := h2.continuousAlternatingMapCompContinuousLinearMap h3
  have h5 : DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ => (dilate T x p.2 f p.1).curryLeft)
      (z, t) :=
    (curryLeftLI (𝕜 := ℂ) (E := Fin d → ℂ) (F := ℂ)
      (n := n)).toContinuousLinearMap.differentiableAt.comp (z, t) h4
  have h6 : DifferentiableAt ℂ (fun p : (Fin d → ℂ) × ℂ => euler T x p.1) (z, t) :=
    DifferentiableAt.comp (g := euler T x) (z, t) (hasFDerivAt_euler T x z).differentiableAt
      differentiableAt_fst
  exact h1.smul (h5.clm_apply h6)

/-- The derivative of the integrand in the point. -/
theorem fderiv_radialIntegrand_comp_inl {t : ℂ}
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (h : (z, t) ∈ dilationDomain x r) :
    (fderiv ℂ (radialIntegrand T x f) (z, t)).comp (ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ) =
      (-log (1 - t⁻¹) * t⁻¹) • fderiv ℂ (contractEuler T x (dilate T x t f)) z := by
  have h1 : HasFDerivAt (fun z => radialIntegrand T x f (z, t))
      ((fderiv ℂ (radialIntegrand T x f) (z, t)).comp
        (ContinuousLinearMap.inl ℂ (Fin d → ℂ) ℂ)) z :=
    HasFDerivAt.comp (g := radialIntegrand T x f) z ((differentiableOn_radialIntegrand
      hf).differentiableAt (isOpen_dilationDomain.mem_nhds h)).hasFDerivAt
        (hasFDerivAt_prodMk_left z t)
  have h2 : DifferentiableAt ℂ (contractEuler T x (dilate T x t f)) z :=
    (hasFDerivAt_contractEuler (hasFDerivAt_dilate (hf.differentiableAt
      (isOpen_ball.mem_nhds h.2))).differentiableAt).differentiableAt
  exact h1.unique (h2.hasFDerivAt.const_smul (-log (1 - t⁻¹) * t⁻¹))

/-- The derivative of the integrand is continuous on the circle. -/
theorem continuousOn_fderiv {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hz : z ∈ ball x (r / 2)) :
    ContinuousOn (fun t => (-log (1 - t⁻¹) * t⁻¹) •
      fderiv ℂ (contractEuler T x (dilate T x t f)) z) (sphere 0 (3 / 2)) := by
  have h : ContinuousOn (fun t => fderiv ℂ (radialIntegrand T x f) (z, t))
      (sphere (0 : ℂ) (3 / 2)) :=
    ContinuousOn.comp (g := fderiv ℂ (radialIntegrand T x f)) (f := fun t : ℂ => (z, t))
      (StableMappingClass.Moduli.differentiableOn_fderiv isOpen_dilationDomain
        (differentiableOn_radialIntegrand hf)).continuousOn (by fun_prop)
          fun t ht => mem_dilationDomain hz ht
  exact (h.clm_comp continuousOn_const).congr fun t ht =>
    (fderiv_radialIntegrand_comp_inl hf (mem_dilationDomain hz ht)).symm

/-- The derivative of the radial homotopy. -/
theorem hasFDerivAt_radialHomotopy {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hz : z ∈ ball x (r / 2)) :
    HasFDerivAt (radialHomotopy T x f) ((2 * Real.pi * I)⁻¹ • ∮ t in C(0, 3 / 2),
      (-log (1 - t⁻¹) * t⁻¹) • fderiv ℂ (contractEuler T x (dilate T x t f)) z) z := by
  obtain ⟨L, hL, hv⟩ := StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param
    isOpen_dilationDomain (differentiableOn_radialIntegrand (T := T) hf) (by norm_num)
      fun t ht => mem_dilationDomain hz ht
  have h : L = ∮ t in C(0, 3 / 2), (-log (1 - t⁻¹) * t⁻¹) •
      fderiv ℂ (contractEuler T x (dilate T x t f)) z := by
    ext1 v
    rw [hv]
    refine Eq.trans ?_ (map_circleIntegral (ContinuousLinearMap.apply ℂ _ v)
      ((continuousOn_fderiv hf hz).circleIntegrable (by norm_num))).symm
    refine circleIntegral.integral_congr (by norm_num) fun t ht => ?_
    exact congrArg (fun A => A v) (fderiv_radialIntegrand_comp_inl hf (mem_dilationDomain hz ht))
  rw [← h]
  exact hL.const_smul (2 * Real.pi * I)⁻¹

/-- The integral of the derivative of the pull-backs along the dilations. -/
theorem circleIntegral_deriv_dilate {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hz : z ∈ ball x (r / 2)) :
    (2 * Real.pi * I)⁻¹ • (∮ t in C(0, 3 / 2),
      (-log (1 - t⁻¹)) • deriv (fun t => dilate T x t f z) t) =
        f z - (f x).compContinuousLinearMap (dilationFrame T 0) := by
  have : CompleteSpace ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) := FiniteDimensional.complete ℂ _
  have hW : IsOpen ((fun t : ℂ => x + t • (z - x)) ⁻¹' ball x r) :=
    isOpen_ball.preimage (by fun_prop)
  have h1 : dilationFrame T 1 = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
    ext v i
    simp [dilationFrame_apply]
  rw [circleIntegral_log_smul_deriv (by norm_num) hW
    (fun t ht => add_smul_sub_mem_ball hz (mem_closedBall_zero_iff.1 ht)) fun t ht =>
      (hasDerivAt_dilate (hf.differentiableAt
        (isOpen_ball.mem_nhds ht))).differentiableAt.differentiableWithinAt, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul, dilate, dilate, h1]
  simp
  rfl

theorem differentiableOn_frameDeriv {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (frameDeriv T f) U := fun _ hz =>
  (eventually_differentiableAt_frameDeriv T ((hU.eventually_mem hz).mono fun _ hw =>
    hf.differentiableAt (hU.mem_nhds hw))).self_of_nhds.differentiableWithinAt

theorem circleIntegrable_radialIntegrand
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ} (hf : DifferentiableOn ℂ f (ball x r))
    (hz : z ∈ ball x (r / 2)) :
    CircleIntegrable (fun t => radialIntegrand T x f (z, t)) 0 (3 / 2) :=
  ContinuousOn.circleIntegrable (by norm_num) <| ContinuousOn.comp (g := radialIntegrand T x f)
    (f := fun t : ℂ => (z, t)) (differentiableOn_radialIntegrand hf).continuousOn (by fun_prop)
      fun _ ht => mem_dilationDomain hz ht

/-- The exterior derivative of the radial homotopy, under the integral sign. -/
theorem frameDeriv_radialHomotopy {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) (hz : z ∈ ball x (r / 2)) :
    CircleIntegrable (fun t => (-log (1 - t⁻¹) * t⁻¹) •
      frameDeriv T (contractEuler T x (dilate T x t f)) z) 0 (3 / 2) ∧
    frameDeriv T (radialHomotopy T x f) z = (2 * Real.pi * I)⁻¹ • ∮ t in C(0, 3 / 2),
      (-log (1 - t⁻¹) * t⁻¹) • frameDeriv T (contractEuler T x (dilate T x t f)) z := by
  have : CompleteSpace ((Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ) := FiniteDimensional.complete ℂ _
  have : CompleteSpace ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) := FiniteDimensional.complete ℂ _
  set Ψ : ((Fin d → ℂ) →L[ℂ] (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) →L[ℂ]
      (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ := alternatizeUncurryFinCLM ℂ (Fin d → ℂ) ℂ ∘L
    (ContinuousLinearMap.compL ℂ (Fin d → ℂ) (Fin d → ℂ)
      ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ)).flip (anchor T z)
  have hΨ : ∀ t : ℂ, Ψ ((-log (1 - t⁻¹) * t⁻¹) • fderiv ℂ (contractEuler T x (dilate T x t f)) z) =
      (-log (1 - t⁻¹) * t⁻¹) • frameDeriv T (contractEuler T x (dilate T x t f)) z := fun t => by
    rw [map_smul]
    rfl
  have h := continuousOn_fderiv (T := T) hf hz
  refine ⟨((Ψ.continuous.comp_continuousOn h).congr fun t _ =>
    (hΨ t).symm).circleIntegrable (by norm_num), ?_⟩
  simp only [← hΨ]
  rw [← map_circleIntegral Ψ (h.circleIntegrable (by norm_num)), ← map_smul, frameDeriv,
    (hasFDerivAt_radialHomotopy hf hz).fderiv]
  rfl

/-- **The homotopy formula** in positive degree. -/
theorem frameDeriv_radialHomotopy_add (hx : ∀ i ∈ T, x i = 0)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ} (hf : DifferentiableOn ℂ f (ball x r))
    (hz : z ∈ ball x (r / 2)) :
    frameDeriv T (radialHomotopy T x f) z + radialHomotopy T x (frameDeriv T f) z =
      f z - (f x).compContinuousLinearMap (dilationFrame T 0) := by
  obtain ⟨h1, h2⟩ := frameDeriv_radialHomotopy (T := T) hf hz
  rw [h2, radialHomotopy, ← smul_add, ← circleIntegral.integral_add h1
    (circleIntegrable_radialIntegrand (differentiableOn_frameDeriv isOpen_ball hf) hz),
    ← circleIntegral_deriv_dilate hf hz]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun t ht => ?_
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by linarith [(mem_dilationDomain hz ht).1])
  simp only [radialIntegrand]
  rw [← smul_add, frameDeriv_contractEuler_dilate_add hx
    (hf.differentiableAt (isOpen_ball.mem_nhds (mem_dilationDomain hz ht).2)), smul_smul,
    mul_assoc, inv_mul_cancel₀ ht0, mul_one]

/-- **The homotopy formula** in degree zero. -/
theorem radialHomotopy_frameDeriv_zero (hx : ∀ i ∈ T, x i = 0)
    {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin 0]→L[ℂ] ℂ} (hf : DifferentiableOn ℂ f (ball x r))
    (hz : z ∈ ball x (r / 2)) : radialHomotopy T x (frameDeriv T f) z = f z - f x := by
  have h0 : (f x).compContinuousLinearMap (dilationFrame T 0) = f x := by
    ext v
    exact congrArg (f x) (Subsingleton.elim _ _)
  rw [← h0, ← circleIntegral_deriv_dilate hf hz, radialHomotopy]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun t ht => ?_
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by linarith [(mem_dilationDomain hz ht).1])
  simp only [radialIntegrand]
  rw [contractEuler_dilate_frameDeriv hx
    (hf.differentiableAt (isOpen_ball.mem_nhds (mem_dilationDomain hz ht).2)), smul_smul,
    mul_assoc, inv_mul_cancel₀ ht0, mul_one]

/-- The radial homotopy depends on the values on the ball alone. -/
theorem radialHomotopy_congr {f f' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (h : EqOn f f' (ball x r)) (hz : z ∈ ball x (r / 2)) :
    radialHomotopy T x f z = radialHomotopy T x f' z := by
  rw [radialHomotopy, radialHomotopy]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun t ht => ?_
  simp only [radialIntegrand, contractEuler, dilate, h (mem_dilationDomain hz ht).2]

/-- The radial homotopy keeps the bound on the number of poles. -/
theorem radialHomotopy_apply_eq_zero {f : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : DifferentiableOn ℂ f (ball x r)) {m : ℤ} (hx : ∀ i ∈ T, x i = 0)
    (hm : ∀ z ∈ ball x r, ∀ (v : Fin (n + 1) → Fin d → ℂ) (S : Finset (Fin (n + 1))), m < S.card →
      (∀ j ∈ S, anchor T z (v j) = 0) → f z v = 0)
    (hz : z ∈ ball x (r / 2)) (v : Fin n → Fin d → ℂ) (S : Finset (Fin n)) (hS : m < S.card)
    (hv : ∀ j ∈ S, anchor T z (v j) = 0) : radialHomotopy T x f z v = 0 := by
  have : CompleteSpace ((Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) := FiniteDimensional.complete ℂ _
  have h := map_circleIntegral (ContinuousAlternatingMap.apply ℂ (Fin d → ℂ) ℂ v)
    (circleIntegrable_radialIntegrand (T := T) hf hz)
  rw [radialHomotopy, ContinuousAlternatingMap.smul_apply]
  refine (congrArg _ (h.trans (circleIntegral.integral_congr (g := fun _ => 0) (by norm_num)
    fun t ht => ?_))).trans (by simp [circleIntegral])
  refine (congrArg ((-log (1 - t⁻¹) * t⁻¹) • ·) (hm _ (mem_dilationDomain hz ht).2
    (dilationFrame T t ∘ Matrix.vecCons (euler T x z) v) (S.map (Fin.succEmb n))
      (by rwa [Finset.card_map]) fun j hj => ?_)).trans (smul_zero _)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
  simpa [anchor_dilationFrame hx] using Or.inr (hv k hk)

end FurtherNotions.DeligneWeight

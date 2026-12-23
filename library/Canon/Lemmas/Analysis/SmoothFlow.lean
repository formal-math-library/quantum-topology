/-
Smooth dependence of the flow of a compactly supported vector field on time and initial point.
-/
import Canon.Lemmas.Analysis.LipschitzFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smoothness of the flow of a compactly supported smooth vector field

A compactly supported smooth vector field `v` on a finite-dimensional real normed space `E` is
bounded and Lipschitz, so it has a flow `Θ : ℝ → E → E` defined for all times
(`Canon.Lemmas.Analysis.LipschitzFlow`).  This file shows that `(t, x) ↦ Θ t x` is smooth.

## Method

Throughout, a flow of `v` is any `Θ` with `Θ 0 x = x` whose curves `t ↦ Θ t x` solve `γ' = v γ`;
it is unique, but no particular construction is used.

* *First derivative* (`SmoothFlow.hasFDerivAt_flow_one`).  On pairs `(x, B)` of a point and an
  endomorphism of `E` consider the prolonged field `(x, B) ↦ χ B • (v x, Dv(x) ∘ B)`
  (`SmoothFlow.prolongation`), where `χ` is a cut-off function equal to `1` on a ball that the
  solutions starting at `(x, id)` do not leave before time one.  Grönwall's inequality, applied to
  `Θ t (x + h) - Θ t x - B t h`, shows that the time-one map `Θ 1` is differentiable at `x` with
  derivative the endomorphism `B 1` of the solution `(Θ t x, B t)` through `(x, id)`.
* *Higher derivatives* (`SmoothFlow.contDiff_flow_one`).  The prolonged field is again smooth
  with compact support, on the finite-dimensional space `E × (E →L[ℝ] E)`.  Hence, by induction
  on `k` for all spaces and fields at once, time-one maps are of class `C^k`.
* *Time* (`SmoothFlow.contDiff_flow`).  The field `(x, τ) ↦ (φ τ • v x, 0)` on `E × ℝ`, with `φ`
  compactly supported and `φ τ = τ` on a given interval, has the time-one map
  `(x, τ) ↦ (Θ (φ τ) x, τ)`.

## Main result

* `SmoothFlow.exists_contDiff_flow`: a compactly supported smooth vector field on a
  finite-dimensional space has a global flow that is smooth in time and initial point, is a
  one-parameter group and fixes the zeros of the field.
-/

open Set Metric Filter Topology LipschitzFlow
open scoped NNReal ContDiff

namespace SmoothFlow

universe u

section Basic

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {K : ℝ≥0}

/-- Two solutions of an autonomous Lipschitz equation separate at most exponentially. -/
theorem dist_le_of_isSol (hK : LipschitzWith K v) {f g : ℝ → E} (hf : IsSol (fun _ => v) f)
    (hg : IsSol (fun _ => v) g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp K := by
  have h := dist_le (v := fun _ => v) (fun _ => hK) hf hg 0 t
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
  rw [sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right K.coe_nonneg ht.2

/-- A solution of an autonomous equation, shifted in time, is a solution. -/
theorem isSol_comp_add {f : ℝ → E} (hf : IsSol (fun _ => v) f) (s : ℝ) :
    IsSol (fun _ => v) fun t => f (t + s) := fun t => (hf (t + s)).comp_add_const t s

/-- A solution of an autonomous equation, run at the constant speed `c`, is a solution of the
equation of the field multiplied by `c`. -/
theorem isSol_comp_mul {f : ℝ → E} (hf : IsSol (fun _ => v) f) (c : ℝ) :
    IsSol (fun _ => fun x => c • v x) fun t => f (t * c) := fun t => by
  have h := (hf (t * c)).scomp t ((hasDerivAt_id t).mul_const c)
  simpa [Function.comp_def] using h

/-- The flow of an autonomous Lipschitz field is a one-parameter group. -/
theorem flow_add (hK : LipschitzWith K v) {Θ : ℝ → E → E} (h0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) (s t : ℝ) (x : E) :
    Θ (s + t) x = Θ s (Θ t x) := by
  have h := (isSol_comp_add (hΘ x) t).eq_of_eq (fun _ => hK) (hΘ (Θ t x)) (s := 0)
    (by simp [h0])
  exact congrFun h s

/-- The flow of an autonomous Lipschitz field fixes the zeros of the field. -/
theorem flow_eq_self_of_eq_zero (hK : LipschitzWith K v) {Θ : ℝ → E → E} (h0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) (t : ℝ) {x : E} (hx : v x = 0) :
    Θ t x = x := by
  have hc : IsSol (fun _ => v) fun _ : ℝ => x := fun t => by
    simpa [hx] using hasDerivAt_const t x
  exact congrFun ((hΘ x).eq_of_eq (fun _ => hK) hc (s := 0) (h0 x)) t

/-- A bounded Lipschitz field on a Banach space has a flow. -/
theorem exists_flow [CompleteSpace E] (hK : LipschitzWith K v) {C : ℝ≥0}
    (hC : ∀ x, ‖v x‖ ≤ C) :
    ∃ Θ : ℝ → E → E, (∀ x, Θ 0 x = x) ∧ ∀ x, IsSol (fun _ => v) fun t => Θ t x :=
  ⟨fun t x => flow (v := fun _ => v) (fun _ => hK) (fun _ => continuous_const) (fun _ => hC) 0 t x,
    fun x => flow_self _ _ _ 0 x, fun x => isSol_flow _ _ _ 0 x⟩

end Basic

section Prolongation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The prolongation of a vector field `v` on `E`, cut off by a function `χ` of endomorphisms:
the field on pairs `(x, B)` of a point and an endomorphism of `E` with value
`χ B • (v x, Dv(x) ∘ B)`.  Where `χ = 1` its solutions are the solutions `x` of `v` together with
the solutions `B` of the linearised equation `B' = Dv(x) ∘ B` along them. -/
noncomputable def prolongation (v : E → E) (χ : (E →L[ℝ] E) → ℝ) (p : E × (E →L[ℝ] E)) :
    E × (E →L[ℝ] E) :=
  χ p.2 • (v p.1, (fderiv ℝ v p.1).comp p.2)

variable {v : E → E} {χ : (E →L[ℝ] E) → ℝ}

/-- The prolongation of a smooth field by a smooth cut-off function is smooth. -/
theorem contDiff_prolongation (hv : ContDiff ℝ ∞ v) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (prolongation v χ) :=
  (hχ.comp contDiff_snd).smul ((hv.comp contDiff_fst).prodMk
    (((hv.fderiv_right (by simp)).comp contDiff_fst).clm_comp contDiff_snd))

/-- The prolongation of a compactly supported field by a compactly supported cut-off function
has compact support. -/
theorem hasCompactSupport_prolongation (hv : HasCompactSupport v) (hχ : HasCompactSupport χ) :
    HasCompactSupport (prolongation v χ) := by
  refine HasCompactSupport.of_support_subset_isCompact (IsCompact.prod hv hχ) fun p hp => ?_
  by_contra hmem
  apply hp
  rw [mem_prod, not_and_or] at hmem
  rcases hmem with h | h
  · simp [prolongation, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  · simp [prolongation, image_eq_zero_of_notMem_tsupport h]

variable {K : ℝ≥0} {γ : ℝ → E × (E →L[ℝ] E)}

/-- The equation of the point of a solution of the prolongation. -/
theorem hasDerivAt_fst_of_isSol (hγ : IsSol (fun _ => prolongation v χ) γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s).1) (χ (γ t).2 • v (γ t).1) t :=
  (ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- The equation of the endomorphism of a solution of the prolongation. -/
theorem hasDerivAt_snd_of_isSol (hγ : IsSol (fun _ => prolongation v χ) γ) (t : ℝ) :
    HasDerivAt (fun s => (γ s).2) (χ (γ t).2 • (fderiv ℝ v (γ t).1).comp (γ t).2) t :=
  (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t (hγ t)

/-- Along a solution of the prolongation of a Lipschitz field the endomorphism grows at most
exponentially. -/
theorem norm_snd_le (hK : LipschitzWith K v) (hχ : ∀ B, |χ B| ≤ 1)
    (hγ : IsSol (fun _ => prolongation v χ) γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(γ t).2‖ ≤ ‖(γ 0).2‖ * Real.exp K := by
  have hder := hasDerivAt_snd_of_isSol hγ
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖χ (γ s).2 • (fderiv ℝ v (γ s).1).comp (γ s).2‖ ≤ K * ‖(γ s).2‖ + 0 := by
    intro s _
    rw [add_zero, norm_smul, Real.norm_eq_abs]
    calc |χ (γ s).2| * ‖(fderiv ℝ v (γ s).1).comp (γ s).2‖
        ≤ 1 * (‖fderiv ℝ v (γ s).1‖ * ‖(γ s).2‖) :=
          mul_le_mul (hχ _) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ K * ‖(γ s).2‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)
  have hcont : Continuous fun s => (γ s).2 :=
    continuous_iff_continuousAt.2 fun s => (hder s).continuousAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont.continuousOn
    (fun s _ => (hder s).hasDerivWithinAt) le_rfl hbound t ht
  rw [gronwallBound_ε0, sub_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  exact mul_le_of_le_one_right K.coe_nonneg ht.2

/-- Where the cut-off function is `1`, the first component of a solution of the prolongation is
a solution of the field. -/
theorem fst_eq_of_isSol (hK : LipschitzWith K v) (hχ : ∀ B, |χ B| ≤ 1)
    (hχ1 : ∀ B, ‖B‖ ≤ Real.exp K → χ B = 1) (hγ : IsSol (fun _ => prolongation v χ) γ)
    (hγ0 : ‖(γ 0).2‖ ≤ 1) {a : ℝ → E} (ha : IsSol (fun _ => v) a) (h0 : a 0 = (γ 0).1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).1 = a t := by
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, χ (γ s).2 = 1 := fun s hs =>
    hχ1 _ ((norm_snd_le hK hχ hγ hs).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le hγ0))
  have hder := hasDerivAt_fst_of_isSol hγ
  have hcont : Continuous fun s => (γ s).1 :=
    continuous_iff_continuousAt.2 fun s => (hder s).continuousAt
  refine ODE_solution_unique (v := fun _ => v) (fun _ => hK) hcont.continuousOn (fun s hs => ?_)
    ha.continuous.continuousOn (fun s _ => (ha s).hasDerivWithinAt) h0.symm ht
  have h := (hder s).hasDerivWithinAt (s := Ici s)
  rwa [hone s (Ico_subset_Icc_self hs), one_smul] at h

end Prolongation

section Derivative

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compactly supported field of class `C^1` is Lipschitz and bounded. -/
theorem exists_lipschitzWith_bound {v : E → E} (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport v) : ∃ K C : ℝ≥0, LipschitzWith K v ∧ ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hv.continuous
  exact ⟨K, ⟨max C 0, le_max_right _ _⟩, hK, fun x => (hC x).trans (le_max_left _ _)⟩

/-- The Grönwall bound without initial error, after time one. -/
theorem gronwallBound_zero_one_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε 1 ≤ ε * Real.exp K := by
  rcases eq_or_lt_of_le hK with rfl | hK'
  · simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK'.ne']
    have h1 : Real.exp K - 1 ≤ K * Real.exp K := by
      have h := Real.add_one_le_exp (-K)
      have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos K).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      nlinarith
    simp only [zero_mul, zero_add, mul_one]
    calc ε / K * (Real.exp K - 1) ≤ ε / K * (K * Real.exp K) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK)
      _ = ε * Real.exp K := by field_simp

/-- **Differentiability of the flow in the initial point.**  The time-one map of the flow `Θ` of
a compactly supported field `v` of class `C^1` is differentiable at `x`, and its derivative is
the endomorphism reached at time one by the solution of the prolongation of `v` that starts at
`(x, id)`, when the cut-off function is `1` on a large enough ball. -/
theorem hasFDerivAt_flow_one {v : E → E} {K : ℝ≥0} (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport v) (hK : LipschitzWith K v) {Θ : ℝ → E → E}
    (h0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x)
    {χ : (E →L[ℝ] E) → ℝ} (hχ : ∀ B, |χ B| ≤ 1) (hχ1 : ∀ B, ‖B‖ ≤ Real.exp K → χ B = 1)
    {γ : ℝ → E × (E →L[ℝ] E)} (hγ : IsSol (fun _ => prolongation v χ) γ) {x : E}
    (hγ0 : γ 0 = (x, ContinuousLinearMap.id ℝ E)) :
    HasFDerivAt (Θ 1) (γ 1).2 x := by
  have hγ0' : ‖(γ 0).2‖ ≤ 1 := by rw [hγ0]; exact ContinuousLinearMap.norm_id_le
  have hfst : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = Θ t x := fun t ht =>
    fst_eq_of_isSol hK hχ hχ1 hγ hγ0' (hΘ x) (by rw [h0, hγ0]) ht
  have hone : ∀ s ∈ Icc (0 : ℝ) 1, χ (γ s).2 = 1 := fun s hs =>
    hχ1 _ ((norm_snd_le hK hχ hγ hs).trans (mul_le_of_le_one_left (Real.exp_pos _).le hγ0'))
  have huc : UniformContinuous (fderiv ℝ v) :=
    (hsupp.fderiv ℝ).uniformContinuous_of_continuous (hv.continuous_fderiv one_ne_zero)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / (Real.exp K * Real.exp K) with hε
  have hεpos : 0 < ε := div_pos hc (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 huc ε hεpos
  have hev : ∀ᶠ h : E in 𝓝 0, ‖h‖ * Real.exp K < δ := by
    have hcont : Continuous fun h : E => ‖h‖ * Real.exp K := by fun_prop
    have h := hcont.tendsto 0
    simp only [norm_zero, zero_mul] at h
    exact h.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with h hh
  -- the remainder
  set r : ℝ → E := fun t => Θ t (x + h) - Θ t x - (γ t).2 h with hr
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, dist (Θ t (x + h)) (Θ t x) ≤ ‖h‖ * Real.exp K := by
    intro t ht
    have h1 := dist_le_of_isSol hK (hΘ (x + h)) (hΘ x) ht
    simpa [h0] using h1
  have hrder : ∀ t, HasDerivAt r (v (Θ t (x + h)) - v (Θ t x) -
      (χ (γ t).2 • (fderiv ℝ v (γ t).1).comp (γ t).2) h) t := by
    intro t
    have h3 := (ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_snd_of_isSol hγ t)
    exact ((hΘ (x + h) t).sub (hΘ x t)).sub h3
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖v (Θ t (x + h)) - v (Θ t x) -
      (χ (γ t).2 • (fderiv ℝ v (γ t).1).comp (γ t).2) h‖ ≤
        K * ‖r t‖ + ε * (‖h‖ * Real.exp K) := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    rw [hone t ht', one_smul, hfst t ht']
    have hmv : ‖v (Θ t (x + h)) - v (Θ t x) - fderiv ℝ v (Θ t x) (Θ t (x + h) - Θ t x)‖ ≤
        ε * ‖Θ t (x + h) - Θ t x‖ := by
      refine (convex_ball (Θ t x) δ).norm_image_sub_le_of_norm_fderiv_le'
        (fun y _ => hv.differentiable one_ne_zero y) (fun y hy => ?_) (mem_ball_self hδ) ?_
      · rw [← dist_eq_norm]
        exact (hδ' hy).le
      · exact (hdist t ht').trans_lt hh
    have hsplit : v (Θ t (x + h)) - v (Θ t x) - ((fderiv ℝ v (Θ t x)).comp (γ t).2) h =
        (v (Θ t (x + h)) - v (Θ t x) - fderiv ℝ v (Θ t x) (Θ t (x + h) - Θ t x)) +
          fderiv ℝ v (Θ t x) (r t) := by
      simp only [hr, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [hsplit]
    calc _ ≤ ‖v (Θ t (x + h)) - v (Θ t x) - fderiv ℝ v (Θ t x) (Θ t (x + h) - Θ t x)‖ +
          ‖fderiv ℝ v (Θ t x) (r t)‖ := norm_add_le _ _
      _ ≤ ε * (‖h‖ * Real.exp K) + K * ‖r t‖ := by
          refine add_le_add (hmv.trans (mul_le_mul_of_nonneg_left ?_ hεpos.le)) ?_
          · rw [← dist_eq_norm]
            exact hdist t ht'
          · exact ((fderiv ℝ v (Θ t x)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
      _ = _ := add_comm _ _
  have hr0 : ‖r 0‖ ≤ 0 := by simp [hr, h0, hγ0]
  have hcont : Continuous r := continuous_iff_continuousAt.2 fun t => (hrder t).continuousAt
  have hfin := norm_le_gronwallBound_of_norm_deriv_right_le hcont.continuousOn
    (fun t _ => (hrder t).hasDerivWithinAt) hr0 hbound 1 (right_mem_Icc.2 zero_le_one)
  rw [sub_zero] at hfin
  calc ‖Θ 1 (x + h) - Θ 1 x - (γ 1).2 h‖ = ‖r 1‖ := rfl
    _ ≤ gronwallBound 0 K (ε * (‖h‖ * Real.exp K)) 1 := hfin
    _ ≤ ε * (‖h‖ * Real.exp K) * Real.exp K :=
        gronwallBound_zero_one_le K.coe_nonneg (by positivity)
    _ = c * ‖h‖ := by
        rw [hε]
        field_simp

end Derivative

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The time-one map of the flow of a compactly supported smooth field is of class `C^k`, for
all fields on all finite-dimensional spaces at once: the derivative of the time-one map is read
off the time-one map of the prolongation. -/
theorem contDiff_flow_one_nat (k : ℕ) : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E → E), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∀ Θ : ℝ → E → E, (∀ x, Θ 0 x = x) → (∀ x, IsSol (fun _ => v) fun t => Θ t x) →
      ContDiff ℝ k (Θ 1) := by
  induction k with
  | zero =>
    intro E _ _ _ v hv hsupp Θ h0 hΘ
    obtain ⟨K, C, hK, -⟩ := exists_lipschitzWith_bound (hv.of_le (by simp)) hsupp
    rw [Nat.cast_zero, contDiff_zero]
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp K)) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    have h := dist_le_of_isSol hK (hΘ x) (hΘ y) (right_mem_Icc.2 zero_le_one)
    simpa [h0] using h
  | succ k ih =>
    intro E _ _ _ v hv hsupp Θ h0 hΘ
    have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
    obtain ⟨K, C, hK, -⟩ := exists_lipschitzWith_bound hv1 hsupp
    -- the cut-off function
    let χ : ContDiffBump (0 : E →L[ℝ] E) :=
      ⟨Real.exp K, Real.exp K + 1, Real.exp_pos _, lt_add_one _⟩
    have hχ : ∀ B, |χ B| ≤ 1 := fun B => by
      rw [abs_of_nonneg χ.nonneg]
      exact χ.le_one
    have hχ1 : ∀ B : E →L[ℝ] E, ‖B‖ ≤ Real.exp K → χ B = 1 := fun B hB =>
      χ.one_of_mem_closedBall (by simpa using hB)
    -- the flow of the prolongation
    have hW : ContDiff ℝ ∞ (prolongation v χ) := contDiff_prolongation hv χ.contDiff
    have hWs : HasCompactSupport (prolongation v χ) :=
      hasCompactSupport_prolongation hsupp χ.hasCompactSupport
    obtain ⟨K₂, C₂, hK₂, hC₂⟩ := exists_lipschitzWith_bound (hW.of_le (by simp)) hWs
    have : CompleteSpace (E × (E →L[ℝ] E)) := FiniteDimensional.complete ℝ _
    obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_flow hK₂ hC₂
    have hΨk : ContDiff ℝ k (Ψ 1) := ih _ _ hW hWs Ψ hΨ0 hΨ
    have hder : ∀ x, HasFDerivAt (Θ 1) (Ψ 1 (x, ContinuousLinearMap.id ℝ E)).2 x := fun x =>
      hasFDerivAt_flow_one hv1 hsupp hK h0 hΘ hχ hχ1 (hΨ (x, ContinuousLinearMap.id ℝ E))
        (hΨ0 _)
    have hfd : fderiv ℝ (Θ 1) = fun x => (Ψ 1 (x, ContinuousLinearMap.id ℝ E)).2 :=
      funext fun x => (hder x).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, by simp, ?_⟩
    rw [hfd]
    exact contDiff_snd.comp (hΨk.comp (contDiff_id.prodMk contDiff_const))

/-- The time-one map of the flow of a compactly supported smooth field is smooth. -/
theorem contDiff_flow_one {v : E → E} (hv : ContDiff ℝ ∞ v) (hsupp : HasCompactSupport v)
    {Θ : ℝ → E → E} (h0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) :
    ContDiff ℝ ∞ (Θ 1) :=
  contDiff_infty.2 fun k => contDiff_flow_one_nat k E v hv hsupp Θ h0 hΘ

/-- The flow of a compactly supported smooth field is smooth in time and initial point
together: near a given time it is read off the time-one map of the flow of the field
`(x, τ) ↦ (φ τ • v x, 0)` on `E × ℝ`, where `φ` is a compactly supported smooth function with
`φ τ = τ` near the given time. -/
theorem contDiff_flow {v : E → E} (hv : ContDiff ℝ ∞ v) (hsupp : HasCompactSupport v)
    {Θ : ℝ → E → E} (h0 : ∀ x, Θ 0 x = x) (hΘ : ∀ x, IsSol (fun _ => v) fun t => Θ t x) :
    ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, x₀⟩
  -- a bump function on the time axis
  let ψ : ContDiffBump (0 : ℝ) := ⟨|t₀| + 1, |t₀| + 2, by positivity, by linarith⟩
  set φ : ℝ → ℝ := fun τ => τ * ψ τ with hφ
  have hφc : ContDiff ℝ ∞ φ := contDiff_id.mul ψ.contDiff
  -- the field on `E × ℝ`
  set V : E × ℝ → E × ℝ := fun p => (φ p.2 • v p.1, 0) with hV
  have hVc : ContDiff ℝ ∞ V :=
    ((hφc.comp contDiff_snd).smul (hv.comp contDiff_fst)).prodMk contDiff_const
  have hVs : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact
      (IsCompact.prod hsupp ψ.hasCompactSupport) fun p hp => ?_
    by_contra hmem
    apply hp
    rw [mem_prod, not_and_or] at hmem
    rcases hmem with h | h
    · simp [hV, image_eq_zero_of_notMem_tsupport h]
    · simp [hV, hφ, image_eq_zero_of_notMem_tsupport h]
  -- its flow
  set Φ : ℝ → E × ℝ → E × ℝ := fun s p => (Θ (s * φ p.2) p.1, p.2) with hΦ
  have hΦ0 : ∀ p, Φ 0 p = p := fun p => by simp [hΦ, h0]
  have hΦs : ∀ p, IsSol (fun _ => V) fun s => Φ s p := fun p s =>
    (isSol_comp_mul (hΘ p.1) (φ p.2) s).prodMk (hasDerivAt_const s p.2)
  have hsm : ContDiff ℝ ∞ (Φ 1) := contDiff_flow_one hVc hVs hΦ0 hΦs
  have hsm' : ContDiff ℝ ∞ fun p : ℝ × E => Θ (φ p.1) p.2 := by
    have h := contDiff_fst.comp (hsm.comp (contDiff_snd.prodMk contDiff_fst))
    simpa [hΦ, Function.comp_def] using h
  refine hsm'.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ p : ℝ × E in 𝓝 (t₀, x₀), |p.1| < |t₀| + 1 := by
    have hc : Continuous fun p : ℝ × E => |p.1| := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hopen] with p hp
  have h1 : ψ p.1 = 1 := ψ.one_of_mem_closedBall (by simpa [Real.norm_eq_abs] using hp.le)
  simp [hφ, h1]

end Smooth

/-- **Smooth dependence on initial conditions.**  A compactly supported smooth vector field `v`
on a finite-dimensional real normed space has a flow `Θ` defined for all times, which is smooth
as a function of time and initial point, is a one-parameter group and fixes the zeros of the
field. -/
theorem exists_contDiff_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} (hv : ContDiff ℝ ∞ v) (hsupp : HasCompactSupport v) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ t x, HasDerivAt (fun s => Θ s x) (v (Θ t x)) t) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t x, v x = 0 → Θ t x = x) := by
  obtain ⟨K, C, hK, hC⟩ := exists_lipschitzWith_bound (hv.of_le (by simp)) hsupp
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Θ, h0, hΘ⟩ := exists_flow hK hC
  exact ⟨Θ, contDiff_flow hv hsupp h0 hΘ, h0, fun t x => hΘ x t, flow_add hK h0 hΘ,
    fun t x hx => flow_eq_self_of_eq_zero hK h0 hΘ t hx⟩

end SmoothFlow

/-
Trajectories of index one are isolated up to translation.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.DistinctClasses
import Canon.InstantonFloer.Closed.Proofs.Gluing.GaugePoincare
import Canon.InstantonFloer.Closed.Proofs.Gluing.NearUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.RegularAdjoint
import Canon.InstantonFloer.Closed.Proofs.Spectral.FlowGauge
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ChainIndex
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FiniteOrbits
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ClosedIndexOne

/-!
# Trajectories of index one are isolated

Let trajectories with the start of a regular trajectory `L` of index one between irreducible
non-degenerate points converge to it uniformly, with uniformly exponentially decaying velocity.
The phase of a translate against a bump times the velocity of `L` changes sign at small
translations, so late in the sequence a small translate has phase zero and is close to `L`, hence
is `L`.  A uniform limit of trajectories of index one between two classes has index one as the
flow between its ends is the same, so the trajectories of the two classes are isolated up to
translation.

## Main results

* `FarTopology.InstantonClosed.eventually_eq_translate`: isolation of one trajectory.
* `FarTopology.InstantonClosed.eventually_mem_translationOrbit`: isolation between two classes.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A rate of exponential decay lies below a continuous one with a bounded primitive. -/
theorem exists_primitive_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) :
    ∃ (ν n : ℝ → ℝ) (K : ℝ), Continuous ν ∧ (∀ t, 0 ≤ ν t) ∧ (∀ t, HasDerivAt n (ν t) t) ∧
      (∀ t, n t ∈ Icc 0 K) ∧ ∀ t, C * Real.exp (-δ * |t|) ≤ ν t := by
  refine ⟨fun t => C / Real.cosh (δ * t),
    fun t => C / δ * (Real.arctan (Real.sinh (δ * t)) + Real.pi / 2), C / δ * Real.pi,
    continuous_const.div (Real.continuous_cosh.comp (continuous_const_mul δ))
      fun t => (Real.cosh_pos _).ne',
    fun t => div_nonneg hC (Real.cosh_pos _).le, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine ((((Real.hasDerivAt_arctan _).comp t ((Real.hasDerivAt_sinh _).comp t
      ((hasDerivAt_id t).const_mul δ))).add_const _).const_mul _).congr_deriv ?_
    have h := Real.cosh_pos (δ * t)
    simp only [id_eq, mul_one, Function.comp_apply]
    field_simp
    rw [Real.cosh_sq']
  · have h1 := Real.neg_pi_div_two_lt_arctan (Real.sinh (δ * t))
    have h2 := Real.arctan_lt_pi_div_two (Real.sinh (δ * t))
    exact ⟨mul_nonneg (by positivity) (by linarith),
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
  · show _ ≤ C / Real.cosh (δ * t)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
    refine div_le_div_of_nonneg_left hC (Real.cosh_pos _) ?_
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.2 (le_abs_self (δ * t)), Real.exp_le_exp.2 (neg_le_abs (δ * t))]

/-- **A phase changes sign at small translations**: late translates of a path near `u` by at most
`η` pair to zero against a bump times the derivative of `u`. -/
theorem exists_zero_phase {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {u V : ℝ → X} (hud : ∀ t, HasDerivAt u (V t) t) (hV : Continuous V) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {l r : ℝ} (hlr : l ≤ r) (hJ : 0 < ∫ t in l..r, ρ t * ‖V t‖ ^ 2) {η : ℝ}
    (hη : 0 < η) :
    ∃ θ > 0, ∀ w : ℝ → X, Continuous w → (∀ t, ‖w t - u t‖ ≤ θ) →
      ∃ σ, |σ| ≤ η ∧ ∫ t in l..r, ⟪w (t + σ) - u t, ρ t • V t⟫ = 0 := by
  set J := ∫ t in l..r, ρ t * ‖V t‖ ^ 2
  set J₁ := ∫ t in l..r, ‖ρ t • V t‖
  have hJ₁ : 0 ≤ J₁ := intervalIntegral.integral_nonneg hlr fun t _ => norm_nonneg _
  set ε := J / (4 * (J₁ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨d₀, hd₀, hmod⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := l - 1) (b := r + 1)).uniformContinuousOn_of_continuous hV.continuousOn)
    ε hε
  set s₀ := min η (min 1 d₀)
  have hs₀ : 0 < s₀ := lt_min hη (lt_min one_pos hd₀)
  have hs1 : s₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsd : s₀ ≤ d₀ := (min_le_right _ _).trans (min_le_right _ _)
  have htaylor : ∀ t ∈ Icc l r, ∀ σ, |σ| ≤ s₀ →
      ‖u (t + σ) - u t - σ • V t‖ ≤ ε * |σ| := fun t ht σ hσ => by
    have h := (convex_uIcc t (t + σ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => u s - s • V t) (f' := fun s => V s - V t) (C := ε)
      (fun s _ => ((hud s).sub (((hasDerivAt_id s).smul_const (V t)).congr_deriv
        (one_smul ℝ _))).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
    · simp only [add_sub_cancel_left, Real.norm_eq_abs] at h
      refine le_trans (le_of_eq (congrArg norm ?_)) h
      rw [add_smul]
      abel
    · have hst : |s - t| ≤ |σ| := by simpa using abs_sub_left_of_mem_uIcc hs
      rw [← dist_eq_norm]
      refine hmod s ?_ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
      · have := abs_le.1 (hst.trans (hσ.trans hs1))
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [Real.dist_eq]
        exact hst.trans (hσ.trans hsd)
  refine ⟨ε * s₀, by positivity, fun w hw hwu => ?_⟩
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have hc : Continuous fun t => ρ t • V t := hρ.smul hV
  set F : ℝ → ℝ := fun σ => ∫ t in l..r, ⟪w (t + σ) - u t, ρ t • V t⟫
  have hFc : Continuous F :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun σ t => ⟪w (t + σ) - u t, ρ t • V t⟫) ((((hw.comp (continuous_snd.add
        continuous_fst)).sub (huc.comp continuous_snd)).inner (hc.comp continuous_snd))) _ _
  have hFJ : ∀ σ, |σ| = s₀ → |F σ - σ * J| ≤ s₀ * J / 2 := fun σ hσ => by
    have hJi : σ * J = ∫ t in l..r, ⟪σ • V t, ρ t • V t⟫ := by
      simp only [J, ← intervalIntegral.integral_const_mul, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact intervalIntegral.integral_congr fun t _ => mul_left_comm _ _ _
    have hi₁ : Continuous fun t => ⟪w (t + σ) - u t, ρ t • V t⟫ :=
      ((hw.comp (continuous_id.add continuous_const)).sub huc).inner hc
    have hi₂ : Continuous fun t => ⟪σ • V t, ρ t • V t⟫ := (hV.const_smul σ).inner hc
    rw [hJi, ← intervalIntegral.integral_sub (hi₁.intervalIntegrable _ _)
      (hi₂.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hlr).trans
      ((intervalIntegral.integral_mono_on (g := fun t => 2 * ε * s₀ * ‖ρ t • V t‖) hlr
        ((hi₁.sub hi₂).abs.intervalIntegrable _ _)
        ((hc.norm.const_mul _).intervalIntegrable _ _) fun t ht => ?_).trans ?_)
    · simp only [Pi.sub_apply, ← inner_sub_left]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [show w (t + σ) - u t - σ • V t =
        (u (t + σ) - u t - σ • V t) + (w (t + σ) - u (t + σ)) by abel]
      refine (norm_add_le _ _).trans ((add_le_add ((htaylor t ht σ hσ.le).trans_eq
        (by rw [hσ])) (hwu _)).trans_eq ?_)
      ring
    · rw [intervalIntegral.integral_const_mul,
        show 2 * ε * s₀ * J₁ = s₀ * J * J₁ / (2 * (J₁ + 1)) by simp only [ε]; field_simp; ring,
        div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_pos hs₀ hJ]
  obtain ⟨σ, hσ, hσ0⟩ := intermediate_value_Icc (show -s₀ ≤ s₀ by linarith) hFc.continuousOn
    (show (0 : ℝ) ∈ Icc (F (-s₀)) (F s₀) by
      have h1 := abs_le.1 (hFJ (-s₀) (by rw [abs_neg, abs_of_pos hs₀]))
      have h2 := abs_le.1 (hFJ s₀ (abs_of_pos hs₀))
      constructor <;> linarith [mul_pos hs₀ hJ])
  exact ⟨σ, (abs_le.2 hσ).trans (min_le_left _ _), hσ0⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

variable {α β : Form M} {L : ℝ → Form M} {A : ℕ → ℝ → Form M} {γ : ℕ → Form M}

/-- **A regular trajectory of index one is isolated up to translation** among the trajectories
with the same start and uniformly decaying velocity. -/
theorem eventually_eq_translate (hred : HasOnlyTrivialReducible P π)
    (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π) (hαi : IsIrreducible e α)
    (hβi : IsIrreducible e β) (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (hne : α ≠ β) (hL : IsFlowLine P π α β L) (hreg : IsRegular P π L)
    (hone : HasIndexOne P π L) (hA : ∀ n, IsFlowLine P π α (γ n) (A n))
    (hγ : ∀ n, IsConnection (γ n)) {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ n t a x, ‖vectorField P π (A n t) a x‖ ≤ C * Real.exp (-δ * |t|))
    (huni : ∀ a, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 a p.2)
      (fun p => L p.1 a p.2) atTop) :
    ∀ᶠ n in atTop, ∃ c : ℝ, A n = fun t => L (t + c) := by
  obtain ⟨κ, hκ, hκd⟩ := exists_mul_norm_le_gaugeEnd_flowLine hL hα.1 hβ.1
    (isIrreducible_of_isFlowLine hred hL hα hβ hne) hαi hβi
  obtain ⟨hVc, -⟩ := exists_norm_vectorFieldForm_le hL hα.1 hβ.1
  set V : ℝ → formFields e := fun t => vectorFieldForm P π (hL.1 t)
  -- the test path
  set bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ρ₀ : ℝ → ℝ := ⇑bump
  have hρ₀s : ∀ t, t ∉ Icc (-2 : ℝ) 2 → ρ₀ t = 0 := fun t ht => bump.zero_of_le_dist <| by
    rw [Real.dist_eq, sub_zero]
    exact le_of_not_gt fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have hρ₀ : ContDiff ℝ ∞ ρ₀ := bump.contDiff
  have hρ₀c : Continuous ρ₀ := hρ₀.continuous
  have hV0 : V 0 ≠ 0 := fun h0 => formVelocity_ne_zero_of_isFlowLine hL hne 0 <| by
    have h := congrArg (fun x : formFields e => (toPair (x : PairFields e)).2) h0
    simp only [V, vectorFieldForm, toPair_toFormFields, ZeroMemClass.coe_zero, map_zero,
      Prod.snd_zero] at h
    rw [formVelocity_of_isFlowLine hL, h]
  set J := ∫ t, ρ₀ t * ‖V t‖ ^ 2
  have hJ : 0 < J := by
    show 0 < ∫ t, ρ₀ t * ‖V t‖ ^ 2
    rw [integral_eq_intervalIntegral_of_forall (by norm_num : (-2 : ℝ) ≤ 2)
      fun t ht => by rw [hρ₀s t ht, zero_mul]]
    refine intervalIntegral.integral_pos (by norm_num) (hρ₀c.mul (hVc.norm.pow 2)).continuousOn
      (fun t _ => mul_nonneg bump.nonneg (sq_nonneg _)) ⟨0, by norm_num, ?_⟩
    rw [show ρ₀ 0 = 1 from bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      one_mul]
    positivity
  obtain ⟨c, hc, hadj⟩ := exists_adjoint_bound hL hα.1 hβ.1 hreg hone
    (injective_hessianEnd_of_isNondegenerate hα.1 hαi hαn)
    (injective_hessianEnd_of_isNondegenerate hβ.1 hβi hβn) hρ₀ (by norm_num : (-2 : ℝ) ≤ 2)
    hρ₀s hJ.ne'
  -- the bound of the velocities
  obtain ⟨δ', hδ', C', hC', hvel⟩ := exists_norm_vectorField_le_exp hL
  set δ₀ := min δ δ'
  have hδ₀ : 0 < δ₀ := lt_min hδ hδ'
  set C₀ := max |C| C' * Real.exp δ₀
  have hC₀ : 0 ≤ C₀ := by positivity
  obtain ⟨ν, N, K, hν, hν0, hN, hNK, hle⟩ := exists_primitive_bound hδ₀ hC₀
  have hshift : ∀ {D σ : ℝ}, D ≤ max |C| C' → ∀ {d : ℝ}, δ₀ ≤ d → |σ| ≤ 1 → ∀ t,
      D * Real.exp (-d * |t + σ|) ≤ ν t := fun {D σ} hD {d} hd hσ t => by
    refine le_trans ?_ (hle t)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul hD (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have h1 : |t| ≤ |t + σ| + 1 := by
      have h := abs_sub (t + σ) σ
      rw [add_sub_cancel_right] at h
      linarith
    nlinarith [abs_nonneg (t + σ)]
  obtain ⟨r, hr, huniq⟩ := exists_radius_eq_of_phases P π (K := K) hκ hc
  -- small translations
  set u : ℝ → formFields e := fun t => diffField e hα.1 (hL.1 t)
  have hud : ∀ t, HasDerivAt u (V t) t := fun t => hasDerivAt_of_isometry (formFields e).subtypeₗᵢ
    (hasDerivAt_diffField_flowLine hL hα.1 hβ.1 t)
  obtain ⟨Lip, hLip0, hLip⟩ := exists_lipschitz_flowLine hL hα.1 hβ.1
  set η := min 1 (r / (2 * Lip))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨θ, hθ, hzero⟩ := exists_zero_phase hud hVc hρ₀c (l := (-2 : ℝ)) (r := 2) (by norm_num)
    (by rwa [← integral_eq_intervalIntegral_of_forall (by norm_num : (-2 : ℝ) ≤ 2)
      fun t ht => by rw [hρ₀s t ht, zero_mul]]) hη
  set m := 2 * meanNorm e.toFun (fun _ : M => (1 : ℝ))
  have hm : 0 ≤ m := mul_nonneg zero_le_two ENNReal.toReal_nonneg
  set ζ := min (θ / (m + 1)) (r / 2)
  have hζ : 0 < ζ := lt_min (by positivity) (half_pos hr)
  filter_upwards [eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (huni a) ζ hζ]
    with n hn
  have hclose : ∀ t a x, ‖A n t a x - L t a x‖ ≤ ζ := fun t a x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn a (t, x)).le
  set w : ℝ → formFields e := fun t => diffField e hα.1 ((hA n).1 t)
  have hwd : ∀ t, HasDerivAt w (vectorFieldForm P π ((hA n).1 t)) t := fun t =>
    hasDerivAt_of_isometry (formFields e).subtypeₗᵢ
      (hasDerivAt_diffField_flowLine (hA n) hα.1 (hγ n) t)
  have hwu : ∀ t, ‖w t - u t‖ ≤ θ := fun t => by
    simp only [w, u, ← diffField_sub, Submodule.coe_norm]
    refine (norm_fields_le _ hζ.le fun x => ?_).trans ?_
    · rw [toPair_diffField]
      exact ⟨by simpa using hζ.le, fun a => hclose t a x⟩
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hm).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
  obtain ⟨σ, hσ1, hσ0⟩ :=
    hzero w (continuous_iff_continuousAt.2 fun t => (hwd t).continuousAt) hwu
  have hB := isFlowLine_translate (hA n) hα.1 (hγ n) σ
  have key := huniq hα.1 hβ.1 (hγ n) hL hB hκd (fun (_ : Unit) t => ρ₀ t • V t)
    (fun _ => hρ₀c.smul hVc)
    (fun _ t ψ => by rw [real_inner_smul_left, inner_vectorFieldForm_gaugeEnd, mul_zero])
    hadj ν N hν hν0 hN hNK (fun t a x => ⟨(hvel t a x).trans ?_, (hdec n _ a x).trans ?_⟩)
    (fun t a x => ?_) fun _ => ?_
  · refine ⟨-σ, funext fun t => ?_⟩
    simpa using congrFun key (t + -σ)
  · simpa using hshift (σ := 0) (le_max_right _ _) (min_le_right _ _) (by simp) t
  · refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) ?_
    exact hshift (le_max_left _ _) (min_le_left _ _) (hσ1.trans (min_le_left _ _)) t
  · have h1 : Lip * |t + σ - t| ≤ r / 2 := by
      rw [add_sub_cancel_left]
      refine (mul_le_mul_of_nonneg_left (hσ1.trans (min_le_right _ _)) hLip0.le).trans_eq ?_
      field_simp
    refine (norm_sub_le_norm_sub_add_norm_sub _ (L (t + σ) a x) _).trans ?_
    linarith [hclose (t + σ) a x, hLip t (t + σ) a x, min_le_right (θ / (m + 1)) (r / 2)]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    refine Eq.trans ?_ hσ0
    have hh : ∀ t, t ∉ Icc (-2 : ℝ) 2 → ⟪diffField e (hL.1 t) (hB.1 t), ρ₀ t • V t⟫ = 0 :=
      fun t ht => by rw [hρ₀s t ht, zero_smul, inner_zero_right]
    rw [← integral_eq_intervalIntegral_of_forall (by linarith) fun t ht => hh t fun h =>
      ht ⟨by linarith [h.1], by linarith [h.2]⟩,
      integral_eq_intervalIntegral_of_forall (by norm_num) hh]
    exact intervalIntegral.integral_congr fun t _ => by simp only [w, u, ← diffField_sub]

variable {δ : ℝ} (d : OrientationData P π) {a b : IrreducibleCriticalClass P π}

/-- **Trajectories of index one between two classes are isolated up to translation**, for an
admissible perturbation. -/
theorem eventually_mem_translationOrbit (hπ : IsAdmissible P π) (hδ : IsShift P π δ)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {L : ℝ → Form M}
    (hL : IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep b)) L) {A : ℕ → ℝ → Form M}
    (hA : ∀ n, ∃ O ∈ trajectoryOrbits d a b, A n ∈ O)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, A n ∈ translationOrbit L := by
  choose O hO hAO using hA
  choose p hp hpO hline using fun n => exists_isFlowLine_of_mem_orbit d a b (hO n) (hAO n)
  have ha : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hb : ∀ {h : M → ℍ[ℝ]}, h ∈ gaugeGroup M → gaugeTransform e h (d.rep b) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e h (d.rep b)) := fun {h} hh =>
    ⟨gaugeTransform_mem_criticalSet P π hh (rep_mem_criticalSet d b),
      isIrreducible_gaugeTransform (isIrreducible_rep d b) hh⟩
  have huni0 : ∀ i, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 i p.2)
      (fun p => L p.1 i p.2) atTop := fun i => by
    simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i
  -- the limit has index one
  have hends : ∀ i, TendstoUniformly (fun n => gaugeTransform e (p n).2 (d.rep b) i)
      (gaugeTransform e g (d.rep b) i) atTop :=
    tendstoUniformly_end (e := e) (S := Ici 0) (s := fun m : ℕ => (m : ℝ))
      (fun m => mem_Ici.2 m.cast_nonneg) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      (fun n => (hline n).2.2.2.2) hL.2.2.2.2 fun ε hε => by
        filter_upwards [eventually_all.2 fun i =>
          Metric.tendstoUniformly_iff.1 (huni0 i) ε hε] with n hn m i x
        rw [dist_comm]
        exact hn i ((m : ℝ), x)
  obtain ⟨ψ, hψg, hψ⟩ := exists_flow_potential P π (δ := δ)
    fun h hh K hK => exists_isSpectralFlow_eq_gaugeDegree e P π δ hh hK
  obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  have hone : HasIndexOne P π L := by
    obtain ⟨n, hn⟩ :=
      (eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hends i) r hr).exists
    have hseg := isPath_segment ha.1.1 (hb hg).1.1
    have hseg' := isPath_segment ha.1.1 (hb (hp n).1).1.1
    obtain ⟨k, hk⟩ := exists_isSpectralFlow_shiftedHessian P π δ hseg
    have h1 := hψ _ _ _ _ hseg hk
    have h2 := hψ _ _ _ _ hseg' (isSpectralFlow_neg_one_of_hasIndexOne P π ha (hb (hp n).1)
      (hp n).2.1 (hp n).2.2 hδ hseg')
    rw [hψg _ (rep_mem_criticalSet d b).1 _ hg] at h1
    rw [hψg _ (rep_mem_criticalSet d b).1 _ (hp n).1,
      ← heq _ (rep_mem_criticalSet d b) _ hg _ (hp n).1 fun i x => by
        rw [← dist_eq_norm]; exact (hn i x).le] at h2
    have hk1 : k = -1 := Int.cast_injective (α := ℝ) (by push_cast at h2 ⊢; linarith)
    exact (hasIndexOne_iff_isSpectralFlow P π ha (hb hg) hL hδ hseg).2 (hk1 ▸ hk)
  obtain ⟨δ', hδ', C, hC⟩ := hdec
  obtain ⟨ρ, hρ, hball⟩ := hπ.1
  refine (eventually_eq_translate (hball π hρ) ha.1 (hb hg).1 ha.2 (hb hg).2
    (hπ.2.1 _ ha.1) (hπ.2.1 _ (hb hg).1) (fun he => ?_) hL
    (hπ.2.2 _ ha.1 _ (hb hg).1 _ hL) hone hline (fun n => (hb (hp n).1).1.1) hδ'
    (C := C 0 []) (fun n t i x => ?_) huni0).mono fun n ⟨c, hc⟩ => ⟨c, hc⟩
  · exact ne_of_mem_indexOneTrajectories d hδ (p := (L, g)) ⟨hg, hL, hone⟩
      (eq_of_gaugeTransform_rep_eq d hg he.symm).symm
  · simpa [OrientedFrame.iteratedDeriv, formVelocity_of_isFlowLine (hline n)] using
      hC n 0 [] t i x

end FarTopology.InstantonClosed

end

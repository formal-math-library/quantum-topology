/-
Flow lines from turned solutions.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Decay
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Flow lines from turned solutions

A solution of the equation which turns its solutions, turned back, is a flow line.  Likewise the
solutions of the linearised equation give variations of the flow line, whose limits are along the
circles.

## Main results

* `SemilinearFlow.exists_isFlowLine_of_turned`: flow lines.
* `SemilinearFlow.exists_variation_of_turned`: variations.
-/

open Asymptotics Filter MeasureTheory Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- Integrals of functions which decay late have limits. -/
private theorem exists_tendsto_integral {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (h : f =O[atTop] fun t => Real.exp (-δ * t)) :
    ∃ l, Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (𝓝 l) :=
  ⟨_, intervalIntegral_tendsto_integral_Ioi 0
    (integrable_of_isBigO_exp_neg hδ hf.continuousOn h) tendsto_id⟩

/-- **Primitives of functions which decay** at both ends have limits. -/
theorem exists_hasDerivAt_tendsto {f : ℝ → ℝ} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (h' : f =O[atTop] fun t => Real.exp (-δ * t)) (h : f =O[atBot] fun t => Real.exp (δ * t)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ (∀ t, HasDerivAt θ (f t) t) ∧ ∃ l l', Tendsto θ atBot (𝓝 l) ∧
      Tendsto θ atTop (𝓝 l') := by
  obtain ⟨l', hl'⟩ := exists_tendsto_integral hf hδ h'
  obtain ⟨l, hl⟩ := exists_tendsto_integral (f := fun t => f (-t)) (by fun_prop) hδ (by
    simpa [Function.comp_def] using h.comp_tendsto tendsto_neg_atTop_atBot)
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, f s, intervalIntegral.integral_same,
    fun t => (hf.integral_hasStrictDerivAt 0 t).hasDerivAt, -l, l', ?_, hl'⟩
  refine (hl.comp tendsto_neg_atBot_atTop).neg.congr fun t => ?_
  rw [Function.comp_apply, intervalIntegral.integral_comp_neg, neg_neg, neg_zero,
    intervalIntegral.integral_symm, neg_neg]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H} {U : Set H}

section FlowLine

variable (hJ : IsCircleAction b lam J) {T δ : ℝ} (hδ : 0 < δ)
include hJ hδ

/-- The velocity of the angles has a primitive with limits. -/
private theorem exists_angle_tendsto {z : ℝ →ᵇ H}
    (h' : (fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t))
    (h : (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ (∀ t, HasDerivAt θ ⟪brake J x x' T t, z t⟫ t) ∧ ∃ l l',
      Tendsto θ atBot (𝓝 l) ∧ Tendsto θ atTop (𝓝 l') := by
  have h1 (p q : H) (l : Filter ℝ) : (fun t => ⟪p, z t - q⟫) =O[l] fun t => z t - q :=
    (innerSL ℝ p).isBigO_comp _ l
  refine exists_hasDerivAt_tendsto (by fun_prop) hδ (((h1 (J x') x' _).trans h').congr' ?_ .rfl)
    (((h1 (-J x) x _).trans h).congr' ?_ .rfl)
  · filter_upwards [brake_eventually_atTop (J := J) (x := x) (x' := x') (T := T)] with t ht
    rw [ht, inner_sub_right, hJ.inner_self, sub_zero]
  · filter_upwards [brake_eventually_atBot (J := J) (x := x) (x' := x') (T := T)] with t ht
    rw [ht, inner_sub_right, inner_neg_left _ x, hJ.inner_self, neg_zero, sub_zero]

/-- **Turned solutions, turned back**, are flow lines. -/
theorem exists_isFlowLine_of_turned (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) (hx : x ∈ U)
    (hx' : x' ∈ U) {z : ℝ →ᵇ H} (hzU : ∀ t, z t ∈ U)
    (hs : IsSolution b lam (fun t => -turnTerm J N (brake J x x' T t) (z t)) z)
    (h' : (fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t))
    (h : (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t)) :
    ∃ p ∈ U, ∃ p' ∈ U, ∃ y, IsFlowLine b lam N p p' y ∧ (∀ t, y t ∈ U) ∧ y 0 = z 0 := by
  obtain ⟨hzx, hzx'⟩ := tendsto_of_isBigO_exp hδ h' h
  obtain ⟨θ, hθ0, hθ, l, l', hl, hl'⟩ := exists_angle_tendsto (T := T) hJ hδ h' h
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hr {F : Filter ℝ} {s : ℝ} {p : H} (h1 : Tendsto θ F (𝓝 s)) (h2 : Tendsto z F (𝓝 p)) :
      Tendsto (fun t => rotate J (θ t) (z t)) F (𝓝 (rotate J s p)) := by
    have h3 : Continuous fun p : ℝ × H => rotate J p.1 p.2 := by
      simp only [rotate_apply]
      fun_prop
    exact Tendsto.comp (f := fun t => (θ t, z t)) (h3.tendsto (s, p)) (h1.prodMk_nhds h2)
  refine ⟨rotate J l x, (hNJ l x hx).1, rotate J l' x', (hNJ l' x' hx').1,
    fun t => rotate J (θ t) (z t), ⟨?_, ?_, ?_, ?_⟩, fun t => (hNJ _ _ (hzU t)).1, ?_⟩
  · simp only [rotate_apply]
    fun_prop
  · exact hJ.isSolution_unturn hfin hNJ (e := brake J x x' T) (z := z) hs hzU (θ := θ) hθ
  · exact hr hl hzx
  · exact hr hl' hzx'
  · simp [hθ0]

end FlowLine

/-- Bounded solutions of linear equations decay at both ends, if the right side vanishes there. -/
theorem exists_isBigO_exp_ends [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {B : ℝ → H →L[ℝ] H} {B₀ B₁ : H →L[ℝ] H}
    (hB : Continuous B) (h₀ : Tendsto B atBot (𝓝 B₀)) (h₁ : Tendsto B atTop (𝓝 B₁))
    (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ)
    {f : ℝ → H} (hf : Continuous f) (hf₀ : ∀ᶠ t in atBot, f t = 0) (hf₁ : ∀ᶠ t in atTop, f t = 0)
    {u : ℝ →ᵇ H} (hu : IsSolution b lam (fun t => f t - B t (u t)) u) :
    ∃ δ > 0, (u =O[atTop] fun t => Real.exp (-δ * t)) ∧ u =O[atBot] fun t => Real.exp (δ * t) := by
  have hu1 (u : ℝ →ᵇ H) : u =O[atTop] fun _ => (1 : ℝ) :=
    .of_bound ‖u‖ (.of_forall fun t => by simpa using u.norm_coe_le_norm t)
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_isBigO_exp hfin hB h₁ hB₁ hf hf₁ u.continuous
    (hu1 u) hu
  have h2 : IsSolution b (-lam) (fun t => -f (-t) - -B (-t) (u (-t))) fun t => u (-t) := by
    convert isSolution_reverse hu using 2 with t
    abel
  obtain ⟨δ₀, hδ₀, h3⟩ := exists_isBigO_exp (lam := -lam) (by simpa using hfin)
    (hB.comp continuous_neg).neg (h₀.comp tendsto_neg_atTop_atBot).neg (fun τ h3 => hB₀ (-τ) (by
      simpa using isEigenvalueAt_reverse h3)) (hf.comp continuous_neg).neg
    ((tendsto_neg_atTop_atBot.eventually hf₀).mono fun t ht => by simp [ht])
    (u.continuous.comp continuous_neg) (hu1 (u.compContinuous ⟨_, continuous_neg⟩)) h2
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, h1.trans (isBigO_exp_of_le (min_le_right _ _)), ?_⟩
  simpa [Function.comp_def] using
    (h3.trans (isBigO_exp_of_le (min_le_left δ₀ δ₁))).comp_tendsto tendsto_neg_atBot_atTop

/-- **Variations of turned solutions, turned back**, are variations of flow lines. -/
theorem exists_variation_of_turned [CompleteSpace H]
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (hJ : IsCircleAction b lam J)
    (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U)
    (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x)) (hx : x ∈ U)
    (hx' : x' ∈ U) (h : IsHyperbolicAt b lam J N x) (h' : IsHyperbolicAt b lam J N x') {T δ : ℝ}
    (hδ : 0 < δ) {z u : ℝ →ᵇ H} (hzU : ∀ t, z t ∈ U)
    (hzx' : (fun t => z t - x') =O[atTop] fun t => Real.exp (-δ * t))
    (hzx : (fun t => z t - x) =O[atBot] fun t => Real.exp (δ * t))
    (hu : IsSolution b lam (fun t => -turnDeriv J N (brake J x x' T t) (z t) (u t)) u) {p p' : H}
    {y : ℝ → H} (hy : IsFlowLine b lam N p p' y) (hyU : ∀ t, y t ∈ U) {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hz : ∀ t, z t = rotate J (φ t) (y t))
    (hφ : ∀ t, HasDerivAt φ (-⟪brake J x x' T t, z t⟫) t) :
    ∃ (v : ℝ → H) (l l' : ℝ), Continuous v ∧
      IsSolution b lam (fun t => -fderiv ℝ N (y t) (v t)) v ∧
      Tendsto v atBot (𝓝 (l • J p)) ∧ Tendsto v atTop (𝓝 (l' • J p')) ∧ v 0 = u 0 := by
  set e : ℝ →ᵇ H := brake J x x' T
  have hNd : DifferentiableOn ℝ N U := hN.differentiableOn (by simp)
  obtain ⟨hzx, hzx'⟩ := tendsto_of_isBigO_exp hδ hzx' hzx
  -- the variation decays
  obtain ⟨δ', hδ', hu', hu''⟩ : ∃ δ > 0, (u =O[atTop] fun t => Real.exp (-δ * t)) ∧
      u =O[atBot] fun t => Real.exp (δ * t) := by
    obtain ⟨h1, h2, h3⟩ := tendsto_turnDeriv_brake (J := J) hU hN T z.continuous hzU hx hx' hzx hzx'
    exact exists_isBigO_exp_ends hfin h1 h2 h3 (h.not_isEigenvalueAt_turnDeriv_neg hJ
      (hJ.fderiv_apply hU hNd hNJ hx)) (by
        rw [hJ.turnDeriv_self]
        exact h'.2.2) (f := 0) continuous_const (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
      (by simpa using hu)
  obtain ⟨τ, hτ0, hτ, l, l', hl, hl'⟩ : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ (∀ t, HasDerivAt τ ⟪e t, u t⟫ t) ∧
      ∃ l l', Tendsto τ atBot (𝓝 l) ∧ Tendsto τ atTop (𝓝 l') := by
    have h1 (F : Filter ℝ) : (fun t => ⟪e t, u t⟫) =O[F] u := .of_bound ‖e‖ (.of_forall fun t =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (e.norm_coe_le_norm t)
        (norm_nonneg _)))
    exact exists_hasDerivAt_tendsto (by fun_prop) hδ' ((h1 _).trans hu') ((h1 _).trans hu'')
  have h1 := hJ.isSolution_rotate hfin hu fun t => (hφ t).fun_neg
  have h2 := isSolution_smul (hJ.isSolution_apply hfin hy.isSolution) hτ
  have hv {F : Filter ℝ} {s : ℝ} {q : H} (h1 : Tendsto u F (𝓝 0)) (h2 : Tendsto τ F (𝓝 s))
      (h3 : Tendsto y F (𝓝 q)) :
      Tendsto (fun t => rotate J (-φ t) (u t) + τ t • J (y t)) F (𝓝 (s • J q)) := by
    have h4 : Tendsto (fun t => rotate J (-φ t) (u t)) F (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      simp only [hJ.norm_rotate]
      exact tendsto_zero_iff_norm_tendsto_zero.1 h1
    simpa using h4.add (h2.smul ((J.continuous.tendsto q).comp h3))
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun t => (hτ t).continuousAt
  have hyc := hy.continuous
  refine ⟨fun t => rotate J (-φ t) (u t) + τ t • J (y t), l, l', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rotate_apply]
    fun_prop
  · convert h1.add h2 using 2 with t
    · have hy' : rotate J (-φ t) (z t) = y t := by rw [hz, hJ.rotate_neg_rotate]
      have h3 := fderiv_rotate hU hNd hNJ (hzU t) (-φ t) (u t)
      rw [hy'] at h3
      simp only [Pi.add_apply, map_neg, neg_neg]
      rw [map_add, map_smul, hJ.fderiv_apply hU hNd hNJ (hyU t), h3, turnDeriv_apply, map_add,
        map_add, map_smul, map_smul, hJ.rotate_comm, hJ.rotate_comm, hy']
      module
    · rfl
  · exact hv (hu''.trans_tendsto (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ'))) hl
      hy.tendsto_atBot
  · exact hv (hu'.trans_tendsto (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ')))) hl' hy.tendsto_atTop
  · simp [hφ0, hτ0]

end SemilinearFlow

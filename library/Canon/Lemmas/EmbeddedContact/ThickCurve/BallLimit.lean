/-
Limits of thick curves in a ball.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.HolomorphicLimit
import Canon.Lemmas.EmbeddedContact.ThickCurve.UniqueZeros

/-!
# Limits of thick curves in a ball

Thick curves for the standard complex structure in a ball tend near its centre to the zeros of a
holomorphic function, for a subsequence.

## Main results

* `EmbeddedContact.exists_tendstoZeros_ball`: the convergence of a subsequence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- **Thick curves for the standard structure in a ball** tend near the centre to the zeros of a
holomorphic function, for a subsequence. -/
theorem exists_tendstoZeros_ball {K : ℝ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
    {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {a : ℂ × ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ᶠ n in atTop, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    (hZ : ∀ᶠ n in atTop, IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) K (ε n)
      (ball a ρ) (Z n) (τ n)) (hτ : ∀ᶠ n in atTop, ∫ p in ball a ρ, ‖τ n p‖ ≤ K)
    (hD : ∀ᶠ n in atTop, ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball a ρ) →
      (∀ z, ‖z‖ = 1 → D z ∉ Z n) →
        ∃ m : ℤ, ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ δ > 0, ∃ f, TendstoZeros (ball a δ) (Z ∘ ψ) (τ ∘ ψ) f := by
  obtain ⟨N, hN⟩ := (h0.and (hZ.and (hτ.and hD))).exists_forall_of_atTop
  have hK : 0 ≤ K := (setIntegral_nonneg measurableSet_ball fun _ _ => norm_nonneg _).trans
    (hN N le_rfl).2.2.1
  -- coordinates in which the ball is large
  set m : ℝ := 1 + 1 / ρ with hmdef
  have hm : 1 ≤ m := le_add_of_nonneg_right (by positivity)
  have hm0 : 0 < m := one_pos.trans_le hm
  have hmρ : m⁻¹ < ρ := by
    rw [inv_lt_comm₀ hm0 hρ, hmdef, one_div]
    exact lt_one_add _
  let T : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 m⁻¹ (inv_pos.2 hm0).ne')
  have hT (y : ℂ × ℂ) : T y = m⁻¹ • y := rfl
  have hTs (y : ℂ × ℂ) : T.symm y = m • y := by
    rw [T.symm_apply_eq, hT, inv_smul_smul₀ hm0.ne']
  have hT1 (y : ℂ × ℂ) : ‖m • T y - y‖ ≤ ‖y‖ / 2 := by
    rw [hT, smul_inv_smul₀ hm0.ne', sub_self, norm_zero]
    positivity
  have hTb : MapsTo (fun y => a + T y) (ball 0 1) (closedBall a m⁻¹) := fun y hy => by
    rw [mem_closedBall, dist_self_add_left, hT, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le]
    exact mul_le_of_le_one_right (by positivity) (mem_ball_zero_iff.1 hy).le
  have hTρ : MapsTo (fun y => a + T y) (ball 0 1) (ball a ρ) :=
    hTb.mono_right (closedBall_subset_ball hmρ)
  have h1 (n : ℕ) : IsThickCurve (fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) (64 * m ^ 2 * K)
      (m * ε (n + N)) (ball 0 1) ((fun y => a + T y) ⁻¹' Z (n + N)) fun y =>
        (τ (n + N) (a + T y)).compContinuousLinearMap T.toContinuousLinearMap := by
    obtain ⟨h1, h2, -⟩ := hN (n + N) (Nat.le_add_left _ _)
    have h3 := h2.affine (V := ball 0 1) h1 isOpen_ball hm hT1 hTρ (K' := 64 * m ^ 2 * K) (by
      have := one_le_pow₀ hm (n := 2)
      nlinarith)
    have h4 : T.symm.toContinuousLinearMap.comp ((I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).comp
        T.toContinuousLinearMap) = I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
      ContinuousLinearMap.ext fun x => by
        change T.symm (I • T x) = I • x
        rw [hTs, hT, smul_comm m I, smul_inv_smul₀ hm0.ne']
    rwa [h4] at h3
  have h2 (n : ℕ) : ∫ y in ball 0 1, ‖(τ (n + N) (a + T y)).compContinuousLinearMap
      T.toContinuousLinearMap‖ ≤ 64 * m ^ 2 * K := by
    obtain ⟨-, h2, h3, -⟩ := hN (n + N) (Nat.le_add_left _ _)
    have h4 : IntegrableOn (τ (n + N)) (ball a ρ) :=
      .of_bound measure_ball_lt_top
        (h2.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) _
        (ae_restrict_of_forall_mem measurableSet_ball h2.norm_le)
    refine (integral_norm_comp_le hm0 hT1 measurableSet_ball
      (h4.mono_set hTρ.image_subset)).trans ?_
    gcongr
    exact (setIntegral_mono_set h4.norm (ae_of_all _ fun _ => norm_nonneg _)
      hTρ.image_subset.eventuallyLE).trans h3
  obtain ⟨ψ, hψ, δ, hδ, f, hf⟩ := exists_tendstoZeros (fun n => mul_pos hm0
    (hN (n + N) (Nat.le_add_left _ _)).1) (by
      have := (hε.comp (tendsto_add_atTop_nat N)).const_mul m
      rwa [mul_zero] at this) h1 h2 fun n D hD hDb hDZ => by
        obtain ⟨k, hk⟩ := (hN (n + N) (Nat.le_add_left _ _)).2.2.2 (fun z => a + T (D z))
          (contDiff_const.add (T.contDiff.comp hD)) (hTρ.comp hDb) hDZ
        refine ⟨k, hk ▸ setIntegral_congr_fun measurableSet_ball fun z _ => ?_⟩
        have h3 : fderiv ℝ (fun z => a + T (D z)) z = T.toContinuousLinearMap.comp (fderiv ℝ D z) :=
          ((T.toContinuousLinearMap.hasFDerivAt.comp z
            (hD.differentiable (by simp) z).hasFDerivAt).const_add a).fderiv
        rw [h3]
        exact comp_apply_pair _ _ _ _
  have hd (x : ℂ × ℂ) :
      HasFDerivAt (fun x => m • (x - a)) (m • ContinuousLinearMap.id ℂ (ℂ × ℂ)) x :=
    ((hasFDerivAt_id x).sub_const a).const_smul m
  refine ⟨fun n => ψ n + N, fun i j hij => Nat.add_lt_add_right (hψ hij) _, δ / m, by positivity, _,
    hf.comp (Θ := fun x => m • (x - a)) isOpen_ball (fun x _ => ?_) (fun x hx => ?_) (fun x _ => ?_)
      (fun n x _ hx => ?_) fun n x _ u v => ?_⟩
  · exact ((m • ContinuousLinearMap.id ℂ (ℂ × ℂ)).analyticAt _).fun_comp
      (analyticAt_id.fun_sub analyticAt_const)
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hm0.le, ← dist_eq_norm]
    exact (lt_div_iff₀' hm0).1 hx
  · rw [(hd x).fderiv]
    exact fun u v huv => smul_right_injective _ hm0.ne' huv
  · change a + T (m • (x - a)) ∈ Z (ψ n + N)
    rwa [hT, inv_smul_smul₀ hm0.ne', add_sub_cancel]
  · rw [((hd x).restrictScalars ℝ).fderiv]
    refine Eq.trans ?_ (comp_apply_pair _ _ _ _).symm
    change τ (ψ n + N) x ![u, v] = τ (ψ n + N) (a + T (m • (x - a))) ![T (m • u), T (m • v)]
    simp only [hT, inv_smul_smul₀ hm0.ne', add_sub_cancel]

end EmbeddedContact

/-
Bounded solutions of linear equations on a punctured surface that are near a regular one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.LinearEstimate

/-!
# Bounded solutions of linear equations

A bounded solution of a linear equation on a punctured surface that is near a regular one vanishes,
if a linear form of it does: its products with slowly decaying functions are of class `L²_1` and
nearly solve the equation.

## Main result

* `EmbeddedContact.exists_forall_eq_zero`: bounded solutions vanish.
-/

universe u

open Asymptotics Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set
open Manifold FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace EmbeddedContact

/-- A function that vanishes up to `R` and then grows with slope one. -/
private theorem exists_ramp (R : ℝ) : ∃ (ρ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ρ ∧ (∀ t, 0 ≤ ρ t) ∧
    (∀ t ≤ R, ρ t = 0) ∧ (∀ t, |deriv ρ t| ≤ D) ∧ ∀ t, R + 1 ≤ t → ρ t = t - R := by
  obtain ⟨D, hD, h⟩ := exists_bound_deriv_stepCutoff
  have h0 := contDiff_stepCutoff R
  refine ⟨fun t => (1 - stepCutoff R t) * (t - R), D + 1,
    (contDiff_const.sub h0).mul (contDiff_id.sub contDiff_const), fun t => ?_, fun t ht => ?_,
    fun t => ?_, fun t ht => ?_⟩
  · dsimp only
    obtain ht | ht := le_total t R
    · rw [stepCutoff_eq_one ht, sub_self, zero_mul]
    · exact mul_nonneg (by linarith [stepCutoff_le_one R t]) (sub_nonneg.2 ht)
  · dsimp only
    rw [stepCutoff_eq_one ht, sub_self, zero_mul]
  · have h1 : HasDerivAt (fun t => (1 - stepCutoff R t) * (t - R))
        (-deriv (stepCutoff R) t * (t - R) + (1 - stepCutoff R t) * 1) t :=
      (((h0.differentiable (by simp) t).hasDerivAt).const_sub 1).mul
        ((hasDerivAt_id t).sub_const R)
    rw [h1.deriv, mul_one]
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_le.2 ⟨?_, ?_⟩))
    · by_cases ht : t ∈ Icc R (R + 1)
      · rw [abs_mul, abs_neg]
        refine (mul_le_mul (h R t) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hD).trans_eq (mul_one D)
        · linarith [ht.1]
        · linarith [ht.2]
      · rw [deriv_stepCutoff_eq_zero ht, neg_zero, zero_mul, abs_zero]
        exact hD
    · linarith [stepCutoff_le_one R t]
    · linarith [stepCutoff_nonneg R t]
  · dsimp only
    rw [stepCutoff_eq_zero ht, sub_zero, one_mul]

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- The derivatives along the frame. -/
theorem frameDeriv_surfaceFrame [T1Space v.Domain] {f : v.Domain → ℂ} {z : surface v}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) :
    frameDeriv (surfaceFrame Y) 0 (fun z : surface v => f z) z = (fieldJet Y f z).2.1 ∧
      frameDeriv (surfaceFrame Y) 1 (fun z : surface v => f z) z = (fieldJet Y f z).2.2 := by
  have h2 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) z (hf.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) (I := 𝓘(ℝ, ℂ)) z).mdifferentiableAt one_ne_zero)
  rw [mfderiv_opens_subtype_val] at h2
  have h3 (w : ℂ) : (show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : surface v => f z) z) w =
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) w := DFunLike.congr_fun h2 w
  constructor
  · refine (h3 (1 * Y z)).trans ?_
    rw [one_mul]
    rfl
  · exact h3 (I * Y z)

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hY : IsSurfaceField v σ l Y)

/-- Decaying functions of the height are square integrable. -/
theorem memLp_comp_height {H : v.Domain → ℝ} (hH : IsHeight v σ (fun p => (σ p : ℤ)) H) {g : ℝ → ℝ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) (hgO : g =O[atTop] fun t => Real.exp (-ε * t)) :
    MemLp (fun z : surface v => g (H z)) 2 (surfaceMetric hY).volume := by
  have h1 : MemLp (fun z : surface v => ((g (H z) : ℝ) : ℂ)) 2 (surfaceMetric hY).volume := by
    refine memLp_of_isBigO hY (f := fun z => ((g (H z) : ℝ) : ℂ))
      (continuous_ofReal.comp_continuousOn (hg.comp_continuousOn hH.contMDiffOn.continuousOn))
      fun p hp => ⟨ε, hε, ?_⟩
    have h1 : H =ᶠ[𝓝[≠] p] fun z => |(endCoordinate v p (σ p) z).re| := by
      filter_upwards [hH.eventually_eq p hp, eventually_abs_re_endCoordinate p (σ p)] with z k1 k2
      rw [k1, k2]
    have h2 : Tendsto H (𝓝[≠] p) atTop :=
      (tendsto_re_endCoordinate p (σ p)).congr' ((hH.eventually_eq p hp).mono fun z hz => hz.symm)
    refine (isBigO_norm_left.1 ((isBigO_norm_left.2 (hgO.comp_tendsto h2)).congr_left
      fun z => (norm_real (g (H z))).symm)).trans_eventuallyEq ?_
    filter_upwards [h1] with z hz
    rw [Function.comp_apply, hz]
  exact h1.re

/-- Products of bounded functions with decaying functions of the height are of class `L²_1`. -/
theorem exists_weakJet_eq_smul {H : v.Domain → ℝ} (hH : IsHeight v σ (fun p => (σ p : ℤ)) H)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {ε D : ℝ} (hε : 0 < ε)
    (hgO : g =O[atTop] fun t => Real.exp (-ε * t)) (hgd : ∀ t, |deriv g t| ≤ D * |g t|)
    {h : v.Domain → ℂ} (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior)
    (hb : ∃ C, ∀ z ∈ v.interior, ‖fieldJet Y h z‖ ≤ C) :
    ∃ K : SobolevField hY, ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY K z =
      g (H z) • fieldJet Y h z +
        (0, frameDeriv (surfaceFrame Y) 0 (fun z : surface v => g (H z)) z • h z,
          frameDeriv (surfaceFrame Y) 1 (fun z : surface v => g (H z)) z • h z) := by
  obtain ⟨C, hC⟩ := hb
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have hHe := hH.isExhaustion hY
  obtain ⟨B, hB⟩ := hHe.exists_bound
  have h1 := memLp_comp_height hY hH hg.continuous hε hgO
  have h2 (z : surface v) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h z :=
    hh.contMDiffAt (isOpen_punctured.mem_nhds z.2)
  have h3 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : surface v => h z :=
    fun z => contMDiffAt_subtype_iff.2 (h2 z)
  have h3' : F.IsSmooth fun z : surface v => h z := MetricBundle.isSmooth_trivial.2 h3
  have h4 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : surface v => g (H z) :=
    hg.contMDiff.comp hHe.contMDiff
  have h5 (i : Fin 2) (z : surface v) : F.deriv i (fun z : surface v => g (H z) • h z) z =
      frameDeriv (surfaceFrame Y) i (fun z : surface v => g (H z)) z • h z +
        g (H z) • frameDeriv (surfaceFrame Y) i (fun z : surface v => h z) z :=
    (MetricBundle.deriv_smul (h4.mdifferentiableAt (by simp)) (h3'.isDiffAt z)).trans
      (congrArg (_ + g (H z) • ·) (MetricBundle.deriv_trivial i _ z))
  have h6 (z : surface v) : ‖h z‖ ≤ C := (norm_fst_le (fieldJet Y h z)).trans (hC z z.2)
  have h7 (i : Fin 2) (z : surface v) :
      ‖frameDeriv (surfaceFrame Y) i (fun z : surface v => h z) z‖ ≤ C := by
    have k1 := (norm_snd_le (fieldJet Y h z)).trans (hC z z.2)
    obtain ⟨k2, k3⟩ := frameDeriv_surfaceFrame (Y := Y) (h2 z)
    revert i
    rw [Fin.forall_fin_two, k2, k3]
    exact ⟨(norm_fst_le _).trans k1, (norm_snd_le _).trans k1⟩
  have h8 (i : Fin 2) (z : surface v) :
      ‖F.deriv i (fun z : surface v => g (H z) • h z) z‖ ≤ (D * |B| * C + C) * ‖g (H z)‖ := by
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul, mul_comm C]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h7 i z) (norm_nonneg _))
    rw [hHe.frameDeriv_comp (hg.differentiable (by simp)), norm_mul]
    refine (mul_le_mul (mul_le_mul (hgd (H z)) ((hB z i).trans (le_abs_self B)) (abs_nonneg _)
      ((abs_nonneg _).trans (hgd (H z)))) (h6 z) (norm_nonneg _) (mul_nonneg
        ((abs_nonneg _).trans (hgd (H z))) (abs_nonneg B))).trans_eq ?_
    rw [Real.norm_eq_abs]
    ring
  have h9 : MemLp (fun z : surface v => g (H z) • h z) 2 (surfaceMetric hY).volume := by
    refine h1.of_le_mul (c := C) (h4.continuous.smul h3.continuous).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h6 z) (norm_nonneg _)
  have h10 : MemLp (F.gradient fun z : surface v => g (H z) • h z) 2
      (surfaceMetric hY).volume := by
    refine h1.of_le_mul (c := 2 * (D * |B| * C + C))
      (h3'.smul h4).stronglyMeasurable_gradient.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have k1 := h8 0 z
    have k2 := h8 1 z
    refine (abs_le_of_sq_le_sq' ?_ (by linarith [norm_nonneg (F.deriv 0 (fun z : surface v =>
      g (H z) • h z) z)])).2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have k3 := pow_le_pow_left₀ (norm_nonneg _) k1 2
    have k4 := pow_le_pow_left₀ (norm_nonneg _) k2 2
    refine (add_le_add k3 k4).trans ?_
    nlinarith [sq_nonneg ((D * |B| * C + C) * ‖g (H z)‖)]
  obtain ⟨K, hK⟩ := MetricBundle.exists_isJet_of_memLp hHe (h3'.smul h4) h9 h10
  refine ⟨K, ?_⟩
  filter_upwards [hK.fst_ae_eq, hK.snd_ae_eq] with z k1 k2
  have k3 (i : Fin 2) : F.jetGradient K z i = _ :=
    (congrFun (congrArg WithLp.ofLp k2) i).trans (h5 i z)
  obtain ⟨k4, k5⟩ := frameDeriv_surfaceFrame (Y := Y) (h2 z)
  refine Prod.ext (k1.trans (add_zero _).symm) (Prod.ext ((k3 0).trans ?_) ((k3 1).trans ?_))
  · rw [k4, add_comm]
    rfl
  · rw [k5, add_comm]
    rfl

omit [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Products with slowly decaying functions. -/
theorem IsNearTerm.smul_add {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {N : v.Domain → Set v.Domain} {Q Z : Set v.Domain} {K μ η : ℝ} {z : v.Domain} {q : ℂ × ℂ × ℂ}
    (h : IsNearTerm v σ l B S N Q Z K (μ / 4) (η / 4) z (q.2.1 + I * q.2.2) q) (hμ : 0 < μ)
    (hη : 0 < η) {b δ r r₁ r₂ : ℝ} (hb : ‖B z‖ ≤ b) (hr : 0 < r) (h1 : |r₁| ≤ δ * r)
    (h2 : |r₂| ≤ δ * r) (hδ : δ ≤ 1) (hδμ : (2 + b) * δ ≤ μ / 2) (hδη : 2 * δ ≤ η / 2) :
    let q' := r • q + (0, r₁ • q.1, r₂ • q.1)
    IsNearTerm v σ l B S N Q Z K μ η z (q'.2.1 + I * q'.2.2) q' := by
  intro q'
  obtain ⟨w, a, c⟩ := q
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h1) hr
  have hw : r * ‖w‖ = ‖q'.1‖ := by
    have k1 : q'.1 = r • w := by simp [q']
    rw [k1, norm_smul, Real.norm_of_nonneg hr.le]
  have hw' : r * ‖w‖ ≤ ‖q'‖ := hw.trans_le (norm_fst_le q')
  have hs {t : ℝ} (ht : |t| ≤ δ * r) : ‖t • w‖ ≤ δ * ‖q'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right ht (norm_nonneg w)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw' hδ0
  have h3 : ‖((0 : ℂ), r₁ • w, r₂ • w)‖ ≤ δ * ‖q'‖ := by
    refine max_le ?_ (max_le (hs h1) (hs h2))
    rw [norm_zero]
    positivity
  have h4 : r * ‖(w, a, c)‖ ≤ 2 * ‖q'‖ := by
    have k1 := norm_sub_le q' (0, r₁ • w, r₂ • w)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le] at k1
    have k2 := mul_le_mul_of_nonneg_right hδ (norm_nonneg q')
    linarith
  have h5 : ‖r₁ • w + I * r₂ • w‖ ≤ 2 * δ * ‖q'‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith [hs h1, hs h2]
  have h6 : q'.2.1 + I * q'.2.2 = r • (a + I * c) + (r₁ • w + I * r₂ • w) := by
    simp [q']
    ring
  constructor
  · intro hz
    have k1 := mul_le_mul_of_nonneg_left (h.1 hz) hr.le
    have k2 : q'.2.1 + I * q'.2.2 - B z q' = r • (a + I * c - B z (w, a, c)) +
        (r₁ • w + I * r₂ • w) - B z (0, r₁ • w, r₂ • w) := by
      rw [h6, map_add, map_smul, smul_sub]
      ring
    have k3 := (B z).le_of_opNorm_le_of_le hb h3
    rw [k2, ← hw]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have k4 := mul_le_mul_of_nonneg_right hδμ (norm_nonneg q')
    have k5 := mul_le_mul_of_nonneg_left h4 hμ.le
    dsimp only at k1
    linarith
  · intro p hp hz
    have k1 := mul_le_mul_of_nonneg_left (h.2 p hp hz) hr.le
    have k2 : endTurn v p (σ p) (l p) z * (q'.2.1 + I * q'.2.2) +
        S p (endCoordinate v p (σ p) z).im q'.1 = r • (endTurn v p (σ p) (l p) z * (a + I * c) +
          S p (endCoordinate v p (σ p) z).im w) +
            endTurn v p (σ p) (l p) z * (r₁ • w + I * r₂ • w) := by
      have k3 : q'.1 = r • w := by simp [q']
      rw [h6, k3, map_smul]
      simp only [real_smul]
      ring
    rw [k2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_mul _ (_ + _), norm_endTurn, one_mul]
    have k4 := mul_le_mul_of_nonneg_right hδη (norm_nonneg q')
    have k5 := mul_le_mul_of_nonneg_left h4 hη.le
    dsimp only at k1
    linarith

variable {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {θ : v.Domain → ℂ}

/-- **Bounded solutions of linear equations near a regular one vanish**, if a linear form does. -/
theorem exists_forall_eq_zero
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
    (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior) :
    ∃ η > 0, ∀ B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
    ContinuousOn B v.interior → (∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C) → IsRegularTerm hY θ B →
    ∀ s : v.Domain → ℝ, (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
    ∀ N : v.Domain → Set v.Domain, (∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) → ∀ K : ℝ,
      ∃ (μ : ℝ) (Q : Set v.Domain), 0 < μ ∧ IsCompact Q ∧ Q ⊆ v.interior ∧
        ∀ (h : v.Domain → ℂ) (Z : Set v.Domain), ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior →
          (∃ C, ∀ z ∈ v.interior, ‖fieldJet Y h z‖ ≤ C) →
          ∫ z : surface v, (θ z * h z).re ∂(surfaceMetric hY).volume = 0 →
          (surfaceMetric hY).volume {z : surface v | ↑z ∈ Z} ≤ ENNReal.ofReal μ →
          (∀ z ∈ v.interior, IsNearTerm v σ l B (fun p => S p (s p)) N Q Z K μ η z
            (surfaceOperator v Y 0 h z) (fieldJet Y h z)) → ∀ z ∈ v.interior, h z = 0 := by
  obtain ⟨η, hη, h⟩ := exists_forall_norm_sobolev_le hY hS hθ hθs
  refine ⟨η / 4, by positivity, fun B hB hb hR s hs N hN K => ?_⟩
  obtain ⟨μ, C, Q, hμ, hQ, hQi, -, h⟩ := h B hB hb hR s hs N hN K
  refine ⟨μ / 4, Q, by positivity, hQ, hQi, fun f Z hf hfb hfθ hZ hn => ?_⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b ≥ 0, ∀ z ∈ v.interior, ‖B z‖ ≤ b :=
    hb.elim fun b hb => ⟨max b 0, le_max_right _ _, fun z hz => (hb z hz).trans (le_max_left _ _)⟩
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hHe := hH.isExhaustion hY
  obtain ⟨D', hD'⟩ := hHe.exists_bound
  obtain ⟨R, hR⟩ := hH.exists_forall_lt (P := fun z => θ z = 0) fun p hp =>
    nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.1 fun h => hθs h hp)
  obtain ⟨ρ, D, hρ, hρ0, hρR, hρD, hρ1⟩ := exists_ramp R
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hρD 0)
  obtain ⟨δ, hδ, hδ1, hδμ, hδη⟩ : ∃ δ > 0, δ ≤ 1 ∧ (2 + b) * δ ≤ μ / 2 ∧ 2 * δ ≤ η / 2 := by
    refine ⟨min 1 (min (μ / 2 / (2 + b)) (η / 4)), by positivity, min_le_left _ _, ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right 1 (min (μ / 2 / (2 + b)) (η / 4))).trans (min_le_right _ _)]
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ε * D * |D'| ≤ δ := by
    refine ⟨δ / (D * |D'| + 1), by positivity, ?_⟩
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set g : ℝ → ℝ := fun t => Real.exp (-ε * ρ t) with hgd
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul hρ).exp
  have hg0 (t : ℝ) : 0 < g t := Real.exp_pos _
  have hg1 (t : ℝ) : |deriv g t| ≤ ε * D * |g t| := by
    have h1 : HasDerivAt g (g t * (-ε * deriv ρ t)) t :=
      (((hρ.differentiable (by simp)) t).hasDerivAt.const_mul (-ε)).exp
    rw [h1.deriv, abs_mul, abs_mul, abs_neg, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρD t) hε.le) (abs_nonneg _)
  have hgO : g =O[atTop] fun t => Real.exp (-ε * t) := by
    refine IsBigO.of_bound (Real.exp (ε * R)) ?_
    filter_upwards [eventually_ge_atTop (R + 1)] with t ht
    rw [Real.norm_of_nonneg (hg0 t).le, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
      hgd]
    dsimp only
    rw [hρ1 t ht]
    ring_nf
    exact le_rfl
  obtain ⟨k, hk⟩ := exists_weakJet_eq_smul hY hH hg hε hgO hg1 hf hfb
  have h1 := h k 0 Z (hZ.trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
  · have h2 : ∫ z : surface v, (θ z * (weakJet hY k z).1).re ∂(surfaceMetric hY).volume = 0 := by
      rw [← hfθ]
      refine integral_congr_ae ?_
      filter_upwards [hk] with z hz
      obtain h2 | h2 := le_or_gt (H z) R
      · have h3 : g (H z) = 1 := by simp [hgd, hρR _ h2]
        rw [hz, h3]
        simp [fieldJet]
      · rw [hR z z.2 h2, zero_mul, zero_mul]
    rw [h2, norm_zero, abs_zero, add_zero, mul_zero, norm_le_zero_iff] at h1
    have h3 : Continuous fun z : surface v => f z :=
      hf.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
    have h4 : (fun z : surface v => f z) =ᵐ[(surfaceMetric hY).volume] fun _ => 0 := by
      filter_upwards [hk, weakJet_zero_ae (hY := hY)] with z k1 k2
      rw [h1, k2] at k1
      have k3 := congrArg Prod.fst k1
      simpa [fieldJet, (hg0 _).ne'] using k3.symm
    have h5 := (h3.ae_eq_iff_eq _ continuous_const).1 h4
    exact fun z hz => congrFun h5 ⟨z, hz⟩
  · filter_upwards [hk, Lp.coeFn_zero ℂ 2 (surfaceMetric hY).volume] with z k1 k2
    have k3 (i : Fin 2) :
        |frameDeriv (surfaceFrame Y) i (fun z : surface v => g (H z)) z| ≤ δ * g (H z) := by
      rw [hHe.frameDeriv_comp (hg.differentiable (by simp)), abs_mul]
      refine (mul_le_mul (hg1 _) ((hD' z i).trans (le_abs_self D')) (abs_nonneg _)
        (by positivity)).trans ?_
      rw [abs_of_pos (hg0 _), mul_right_comm]
      exact mul_le_mul_of_nonneg_right hεδ (hg0 _).le
    have k4 := hn z z.2
    have k5 : surfaceOperator v Y 0 f z = (fieldJet Y f z).2.1 + I * (fieldJet Y f z).2.2 := by
      obtain ⟨L, hL, h2⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := f) z.2
      rw [h2, hL, Pi.zero_apply, zero_apply, add_zero]
      rfl
    rw [k5] at k4
    rw [k2, Pi.zero_apply, sub_zero, k1]
    exact k4.smul_add hμ hη (hb z z.2) (hg0 _) (k3 0) (k3 1) hδ1 hδμ hδη

end EmbeddedContact

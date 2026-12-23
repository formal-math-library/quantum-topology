/-
Bounded solutions of a regular linear equation on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoundedZero

/-!
# Bounded solutions of regular linear equations

A regular linear equation on a punctured surface has only one solution of class `L²_1` with a given
value of a linear form. Here we show that it has no other bounded solution: the product of the
difference with a slowly decaying function is of class `L²_1` and nearly solves the equation.
Nothing is assumed about the derivatives of the solution.

## Main results

* `EmbeddedContact.IsRegularTerm.exists_eq_of_norm_le`: bounded solutions are of class `L²_1`.
* `EmbeddedContact.IsRegularTerm.eq_zero_of_norm_le`: bounded solutions vanish if the form does.
-/

universe u

open Asymptotics Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set
open Manifold FurtherProofs.InstantonKnot FurtherProofs.PropertyP
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace EmbeddedContact

/-- A weight that is one up to `R` and then decays slowly. -/
private theorem exists_weight (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ t, 0 < g t ∧ g t ≤ 1) ∧ (∀ t ≤ R, g t = 1) ∧ (∀ t, |deriv g t| ≤ δ * g t) ∧
      g =O[atTop] fun t => Real.exp (-δ * t) := by
  set T : ℝ → ℝ := fun s => Real.smoothTransition (s - R) with hT
  have hTc : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  set ρ : ℝ → ℝ := fun t => ∫ s in R..t, T s with hρ
  have h1 (t : ℝ) : HasDerivAt ρ (T t) t :=
    (hTc.continuous.integral_hasStrictDerivAt R t).hasDerivAt
  have h2 : deriv ρ = T := funext fun t => (h1 t).deriv
  have h3 : ContDiff ℝ ∞ ρ :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, h2 ▸ hTc⟩
  have h4 (t : ℝ) :
      HasDerivAt (fun t => Real.exp (-δ * ρ t)) (Real.exp (-δ * ρ t) * (-δ * T t)) t :=
    ((h1 t).const_mul (-δ)).exp
  have h5 (t : ℝ) (ht : t ≤ R) : ρ t = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs.2)
  refine ⟨fun t => Real.exp (-δ * ρ t), (contDiff_const.mul h3).exp, fun t => ⟨Real.exp_pos _, ?_⟩,
    fun t ht => ?_, fun t => ?_, ?_⟩
  · refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) ?_)
    obtain ht | ht := le_total t R
    · exact (h5 t ht).ge
    · exact intervalIntegral.integral_nonneg ht fun s _ => Real.smoothTransition.nonneg _
  · simp only [h5 t ht, mul_zero, Real.exp_zero]
  · rw [(h4 t).deriv, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [abs_mul, abs_neg, abs_of_pos hδ, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right hδ.le (Real.smoothTransition.le_one _)
  · refine IsBigO.of_bound (Real.exp (-δ * ρ (R + 1) + δ * (R + 1))) ?_
    filter_upwards [eventually_ge_atTop (R + 1)] with t ht
    have h5 : ρ t = ρ (R + 1) + (t - (R + 1)) := by
      have h6 : ∫ s in (R + 1)..t, T s = t - (R + 1) := by
        refine (intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs => ?_).trans
          integral_one
        rw [uIcc_of_le ht] at hs
        exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
      rw [← h6]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hTc.continuous.intervalIntegrable _ _) (hTc.continuous.intervalIntegrable _ _)).symm
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, h5,
      ← Real.exp_add]
    exact Real.exp_le_exp.2 (le_of_eq (by ring))

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hY : IsSurfaceField v σ l Y) {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {h θ : v.Domain → ℂ}

/-- The jet of the product with a function with compact support. -/
private theorem exists_weakJet_eq {φ : surface v → ℝ} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior) :
    ∃ K : SobolevField hY, ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY K z =
      φ z • fieldJet Y h z +
        (0, frameDeriv (surfaceFrame Y) 0 φ z • h z, frameDeriv (surfaceFrame Y) 1 φ z • h z) := by
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have h2 (z : surface v) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h z :=
    hh.contMDiffAt (isOpen_punctured.mem_nhds z.2)
  have h3 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : surface v => h z :=
    fun z => contMDiffAt_subtype_iff.2 (h2 z)
  have h4 : F.IsSmooth fun z : surface v => h z := MetricBundle.isSmooth_trivial.2 h3
  obtain ⟨K, hK⟩ := MetricBundle.IsSmooth.exists_isJet (h4.smul hφ) (hc.smul_right (f' := _))
  have h5 (i : Fin 2) (z : surface v) : F.deriv i (fun z : surface v => φ z • h z) z =
      frameDeriv (surfaceFrame Y) i φ z • h z +
        φ z • frameDeriv (surfaceFrame Y) i (fun z : surface v => h z) z :=
    (MetricBundle.deriv_smul (hφ.mdifferentiableAt (by simp)) (h4.isDiffAt z)).trans
      (congrArg (_ + φ z • ·) (MetricBundle.deriv_trivial i _ z))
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

/-- The linear equation for products. -/
private theorem norm_smul_add_sub_le {B : ℂ × ℂ × ℂ →L[ℝ] ℂ} {b δ r r₁ r₂ : ℝ} (hB : ‖B‖ ≤ b)
    {w a c : ℂ} (h : a + I * c = B (w, a, c)) (h1 : |r₁| ≤ δ) (h2 : |r₂| ≤ δ) :
    let q := r • (w, a, c) + (0, r₁ • w, r₂ • w)
    ‖q.2.1 + I * q.2.2 - B q‖ ≤ (2 + b) * δ * ‖w‖ := by
  intro q
  have hb : 0 ≤ b := (norm_nonneg B).trans hB
  have h3 {s : ℝ} (hs : |s| ≤ δ) : ‖s • w‖ ≤ δ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg w)
  have h4 : q.2.1 + I * q.2.2 - B q = r₁ • w + I * r₂ • w - B (0, r₁ • w, r₂ • w) := by
    have k1 : B q = r • (a + I * c) + B (0, r₁ • w, r₂ • w) := by rw [map_add, map_smul, h]
    rw [k1]
    simp [q]
    ring
  have h5 : ‖B (0, r₁ • w, r₂ • w)‖ ≤ b * (δ * ‖w‖) := by
    refine B.le_of_opNorm_le_of_le hB (max_le ?_ (max_le (h3 h1) (h3 h2)))
    rw [norm_zero]
    exact (norm_nonneg _).trans (h3 h1)
  have h6 : ‖r₁ • w + I * r₂ • w‖ ≤ δ * ‖w‖ + δ * ‖w‖ := by
    refine (norm_add_le _ _).trans (add_le_add (h3 h1) ?_)
    rw [norm_mul, norm_I, one_mul]
    exact h3 h2
  rw [h4]
  linarith [norm_sub_le (r₁ • w + I * r₂ • w) (B (0, r₁ • w, r₂ • w))]

variable [CompactSpace v.Domain]

section Bounded

variable (hR : IsRegularTerm hY θ B) (hB : ContinuousOn B v.interior)
  (hb : ∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C) (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
  (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior) (hhb : ∃ C, ∀ z ∈ v.interior, ‖h z‖ ≤ C)
  (he : ∀ z ∈ v.interior, surfaceOperator v Y 0 h z = B z (fieldJet Y h z))

include hR hB hb hθ hθs hh hhb he

/-- **Bounded solutions of regular linear equations** are of class `L²_1`. -/
theorem IsRegularTerm.exists_eq_of_norm_le : ∃ K : SobolevField hY,
    (∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z)) ∧
    (∀ᵐ z ∂(surfaceMetric hY).volume, (weakJet hY K z).1 = h z) := by
  obtain ⟨c, hc, hcb⟩ := hR.exists_norm_le hY hB hb hθ hθs
  obtain ⟨K₀, ⟨he₀, hi₀⟩, -⟩ := hR 0 (∫ z : surface v, (θ z * h z).re ∂(surfaceMetric hY).volume)
  have he₀ : ∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K₀ z).2.1 + I * (weakJet hY K₀ z).2.2 = B z (weakJet hY K₀ z) := by
    filter_upwards [he₀, Lp.coeFn_zero ℂ 2 (surfaceMetric hY).volume] with z k1 k2
    rw [k1, k2, Pi.zero_apply, add_zero]
  refine ⟨K₀, he₀, ?_⟩
  set q : surface v → ℂ × ℂ × ℂ := fun z => fieldJet Y h z - weakJet hY K₀ z with hq
  have hqe : ∀ᵐ z ∂(surfaceMetric hY).volume, (q z).2.1 + I * (q z).2.2 = B z (q z) := by
    filter_upwards [he₀] with z k1
    have k2 : (fieldJet Y h z).2.1 + I * (fieldJet Y h z).2.2 = B z (fieldJet Y h z) := by
      obtain ⟨L, hL, m1⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := h) z.2
      rw [← he z z.2, m1, hL, Pi.zero_apply, zero_apply, add_zero]
      rfl
    rw [hq, map_sub, ← k1, ← k2]
    simp only [Prod.snd_sub, Prod.fst_sub]
    ring
  obtain ⟨b, hb0, hb⟩ : ∃ b ≥ 0, ∀ z ∈ v.interior, ‖B z‖ ≤ b :=
    hb.elim fun b hb => ⟨max b 0, le_max_right _ _, fun z hz => (hb z hz).trans (le_max_left _ _)⟩
  obtain ⟨A, hA⟩ := hhb
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hHe := hH.isExhaustion hY
  obtain ⟨D, hD⟩ := hHe.exists_bound
  obtain ⟨R, hR⟩ := hH.exists_forall_lt (P := fun z => θ z = 0) fun p hp =>
    nhdsWithin_le_nhds (notMem_tsupport_iff_eventuallyEq.1 fun h => hθs h hp)
  -- the weight
  obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, c * (2 + b) * (ε * |D|) ≤ 1 / 2 := by
    refine ⟨1 / (2 * (c * (2 + b) * |D| + 1)), by positivity, ?_⟩
    rw [← mul_assoc, mul_right_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨g, hg, hg0, hgR, hgd, hgO⟩ := exists_weight R hε
  have hgc : Continuous fun z : surface v => g (H z) := hg.continuous.comp hHe.contMDiff.continuous
  have hhc : Continuous fun z : surface v => h z :=
    hh.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  obtain ⟨u, hu⟩ : ∃ u : SquareField hY,
      u =ᵐ[(surfaceMetric hY).volume] fun z => g (H z) • (q z).1 := by
    have k1 : MemLp (fun z : surface v => g (H z) • h z) 2 (surfaceMetric hY).volume := by
      refine (memLp_comp_height hY hH hg.continuous hε hgO).of_le_mul (c := A) ?_
        (ae_of_all _ fun z => ?_)
      · exact (hgc.smul hhc).aestronglyMeasurable
      · rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hA z z.2) (norm_nonneg _)
    have k2 : MemLp (fun z : surface v => g (H z) • (weakJet hY K₀ z).1) 2
        (surfaceMetric hY).volume := by
      refine (Lp.memLp (jetPart hY 0 K₀)).of_le
        (hgc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (jetPart hY 0 K₀)))
          (ae_of_all _ fun z => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hg0 _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg0 _).2
    refine ⟨(k1.sub k2).toLp, (k1.sub k2).coeFn_toLp.trans (ae_of_all _ fun z => ?_)⟩
    exact (smul_sub _ _ _).symm
  obtain ⟨ψ, C, hC, hψ, hψb, -, hψd, hψ0, hψ1⟩ := hHe.exists_cutoffs
  set φ : ℕ → ℝ → ℝ := fun n t => ψ n t * g t with hφ
  have hφc (n : ℕ) : ContDiff ℝ ∞ (φ n) := (hψ n).mul hg
  have hφd (n : ℕ) (t : ℝ) : deriv (φ n) t = deriv (ψ n) t * g t + ψ n t * deriv g t :=
    deriv_fun_mul ((hψ n).differentiable (by simp) _) (hg.differentiable (by simp) _)
  have hφb (n : ℕ) : IsBoundedCutoff (surfaceMetric hY).frame fun z : surface v => φ n (H z) := by
    refine hHe.isBoundedCutoff_comp (hφc n) (C := max 1 (C + ε)) fun t => ⟨?_, ?_⟩
    · rw [hφ, abs_mul, abs_of_pos (hg0 t).1]
      exact (mul_le_one₀ (hψb n t).1 (hg0 t).1.le (hg0 t).2).trans (le_max_left _ _)
    · rw [hφd]
      refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans (le_max_right _ _))
      · rw [abs_mul, abs_of_pos (hg0 t).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hg0 t).2).trans (hψb n t).2
      · rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hψb n t).1).trans ((hgd t).trans ?_)
        exact mul_le_of_le_one_right hε.le (hg0 t).2
  have h1 (n : ℕ) : ∃ K : SobolevField hY, ∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
      weakJet hY K z = φ n (H z) • q z +
        (0, frameDeriv (surfaceFrame Y) 0 (fun z : surface v => φ n (H z)) z • (q z).1,
          frameDeriv (surfaceFrame Y) 1 (fun z : surface v => φ n (H z)) z • (q z).1) := by
    obtain ⟨K, hK⟩ := exists_weakJet_eq hY (φ := fun z : surface v => φ n (H z))
      ((hφc n).contMDiff.comp hHe.contMDiff)
      (hHe.hasCompactSupport_comp (r := 2 * (n + 1 : ℝ)) fun t ht => by
        simp only [hφ, hψ0 n t ht, zero_mul]) hh
    refine ⟨K - (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul (hφb n) K₀, ?_⟩
    filter_upwards [hK, ae_weakJet_jetSmul hY (hφb n) K₀, weakJet_sub_ae K
      ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul (hφb n) K₀)] with z k1 k2 k3
    refine k3.trans ?_
    rw [k1, k2, hq]
    have k4 : (fieldJet Y h z - weakJet hY K₀ z).1 = h z - (weakJet hY K₀ z).1 := rfl
    dsimp only
    rw [k4, smul_sub, smul_sub, smul_sub, add_sub_add_comm]
    simp
  choose K hK using h1
  -- the products nearly solve the equation
  obtain ⟨T, hT⟩ := exists_termMap hY hB ⟨b, hb⟩
  set D₀ := (MetricBundle.trivial (surfaceMetric hY) ℂ).diracOperator ![.id ℝ ℂ, mulI] 0
  have h2 (n : ℕ) : ‖D₀ (K n) - T (K n)‖ ≤
      (2 + b) * (C / (n + 1)) * ‖u‖ + (2 + b) * (ε * |D|) * ‖K n‖ := by
    have h3 := FloerAnalysis.GLUB.Lp_norm_le_sum_of_ae_le (f := D₀ (K n) - T (K n))
      (c := ![(2 + b) * (C / (n + 1)), (2 + b) * (ε * |D|)]) (g := ![u, jetPart hY 0 (K n)]) ?_ ?_
    · have h4 := mul_le_mul_of_nonneg_left (norm_jetPart_le hY 0 (K n))
        (by positivity : 0 ≤ (2 + b) * (ε * |D|))
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at h3
      simp at h3
      linarith
    · intro i
      fin_cases i <;> simp <;> positivity
    · filter_upwards [ae_diracOperator_eq hY (K n), hT (K n), Lp.coeFn_sub (D₀ (K n)) (T (K n)),
        hK n, hu, hqe] with z k1 k2 k3 k5 k6 k8
      have k7 (i : Fin 2) : |frameDeriv (surfaceFrame Y) i (fun z : surface v => φ n (H z)) z| ≤
          C / (n + 1) * g (H z) + ε * |D| * |φ n (H z)| := by
        have m1 := (hψd n z).2 i
        rw [hHe.frameDeriv_comp ((hψ n).differentiable (by simp))] at m1
        rw [hHe.frameDeriv_comp ((hφc n).differentiable (by simp)), hφd, add_mul]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [mul_right_comm, abs_mul, abs_of_pos (hg0 _).1]
          exact mul_le_mul_of_nonneg_right m1 (hg0 _).1.le
        · rw [abs_mul, abs_mul, hφ, abs_mul, abs_of_pos (hg0 _).1]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left (hgd _) (abs_nonneg _))
            ((hD z i).trans (le_abs_self D)) (abs_nonneg _) ?_).trans_eq (by ring)
          have := (hg0 (H z)).1
          positivity
      have k9 := norm_smul_add_sub_le (r := φ n (H z)) (w := (q z).1) (hb z z.2) k8 (k7 0) (k7 1)
      have k10 : jetPart hY 0 (K n) z = φ n (H z) • (q z).1 := by
        refine (congrArg Prod.fst k5).trans ?_
        rw [Prod.fst_add, Prod.smul_fst, add_zero]
      dsimp only at k9
      rw [k3, Pi.sub_apply, k1, k2, k5]
      refine k9.trans (le_of_eq ?_)
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, k6, k10, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hg0 _).1]
      simp
      ring
  -- so they tend to zero
  have hi₁ : Integrable (fun z : surface v => (θ z * h z).re) (surfaceMetric hY).volume :=
    (continuous_re.comp ((hθ.comp continuous_subtype_val).mul hhc)).integrable_of_hasCompactSupport
      (((hasCompactSupport_surface hθs).mul_right).comp_left zero_re)
  have hi₂ : Integrable (fun z : surface v => (θ z * (weakJet hY K₀ z).1).re)
      (surfaceMetric hY).volume :=
    have h : MemLp (fun z : surface v => θ z) 2 (surfaceMetric hY).volume :=
      memLp_of_tsupport_subset hY hθ hθs 2
    (h.integrable_mul (Lp.memLp (jetPart hY 0 K₀))).re
  have h3 : ∀ᶠ n : ℕ in atTop, ‖K n‖ ≤ 2 * c * (2 + b) * C * ‖u‖ * (1 / (n + 1)) := by
    filter_upwards [eventually_ge_atTop ⌈R⌉₊] with n hn
    have k1 := hcb (K n) (D₀ (K n) - T (K n)) (by
      filter_upwards [ae_diracOperator_eq hY (K n), hT (K n),
        Lp.coeFn_sub (D₀ (K n)) (T (K n))] with z k1 k2 k3
      rw [k3, Pi.sub_apply, k1, k2]
      ring)
    have k2 : ∫ z : surface v, (θ z * (weakJet hY (K n) z).1).re ∂(surfaceMetric hY).volume =
        0 := by
      rw [← sub_self (∫ z : surface v, (θ z * h z).re ∂(surfaceMetric hY).volume)]
      nth_rw 2 [← hi₀]
      rw [← integral_sub hi₁ hi₂]
      refine integral_congr_ae ?_
      filter_upwards [hK n] with z hz
      rw [← sub_re, ← mul_sub]
      obtain k3 | k3 := le_or_gt (H z) R
      · have k4 : φ n (H z) = 1 := by
          have := Nat.ceil_le.1 hn
          simp only [hφ, hψ1 n (H z) (by linarith), hgR _ k3, one_mul]
        rw [hz, k4, one_smul, Prod.fst_add, add_zero]
        rfl
      · rw [hR z z.2 k3, zero_mul, zero_mul]
    rw [k2, abs_zero, add_zero] at k1
    have k3 := k1.trans (mul_le_mul_of_nonneg_left (h2 n) hc.le)
    have k4 := mul_le_mul_of_nonneg_right hε1 (norm_nonneg (K n))
    have k5 : c * ((2 + b) * (C / (n + 1)) * ‖u‖ + (2 + b) * (ε * |D|) * ‖K n‖) =
      c * (2 + b) * C * ‖u‖ * (1 / (n + 1)) + c * (2 + b) * (ε * |D|) * ‖K n‖ := by ring
    linarith
  have h4 : Tendsto (fun n => ‖jetPart hY 0 (K n)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _)
      (h3.mono fun n hn => (norm_jetPart_le hY 0 (K n)).trans hn) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * c * (2 + b) * C * ‖u‖)
  have h5 : eLpNorm u 2 (surfaceMetric hY).volume = 0 := by
    refine le_antisymm ((Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n => jetPart hY 0 (K n))
      (fun n => Lp.aestronglyMeasurable _) _ ?_).trans_eq ?_) zero_le
    · filter_upwards [ae_all_iff.2 hK, hu] with z k1 k2
      obtain ⟨N, hN⟩ := exists_nat_gt (H z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have k3 : jetPart hY 0 (K n) z = _ := congrArg Prod.fst (k1 n)
      have k4 : φ n (H z) = g (H z) := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        simp only [hφ, hψ1 n (H z) (by linarith), one_mul]
      rw [k3, k2, k4, Prod.fst_add, Prod.smul_fst, add_zero]
    · refine Tendsto.liminf_eq ?_
      have k1 := (ENNReal.continuous_ofReal.tendsto 0).comp h4
      rw [ENNReal.ofReal_zero] at k1
      refine k1.congr fun n => ?_
      rw [Function.comp_apply, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  filter_upwards [hu, (eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable u) two_ne_zero).1 h5] with z k1
    k2
  have k3 := (smul_eq_zero.1 (k1.symm.trans k2)).resolve_left (hg0 _).1.ne'
  exact (sub_eq_zero.1 k3).symm

/-- **Bounded solutions of regular linear equations vanish**, if the linear form does. -/
theorem IsRegularTerm.eq_zero_of_norm_le
    (hi : ∫ z : surface v, (θ z * h z).re ∂(surfaceMetric hY).volume = 0) {z : v.Domain}
    (hz : z ∈ v.interior) : h z = 0 := by
  obtain ⟨K, h1, h2⟩ := hR.exists_eq_of_norm_le hY hB hb hθ hθs hh hhb he
  have h3 : ∀ᵐ z ∂(surfaceMetric hY).volume, (0 : SquareField hY) z = 0 := Lp.coeFn_zero ..
  have h4 : K = 0 := by
    refine (hR 0 0).unique ⟨?_, (integral_congr_ae ?_).trans hi⟩ ⟨?_, ?_⟩
    · filter_upwards [h1, h3] with z k1 k2
      rw [k1, k2, add_zero]
    · filter_upwards [h2] with z k1
      rw [k1]
    · filter_upwards [weakJet_zero_ae (hY := hY), h3] with z k1 k2
      rw [k1, k2]
      simp
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [weakJet_zero_ae (hY := hY)] with z k1
      simp [k1]
  have h5 : (fun z : surface v => h z) =ᵐ[(surfaceMetric hY).volume] fun _ => 0 := by
    filter_upwards [h2, weakJet_zero_ae (hY := hY)] with z k1 k2
    rw [← k1, h4, k2]
    rfl
  have h6 : Continuous fun z : surface v => h z :=
    hh.continuousOn.comp_continuous continuous_subtype_val fun z => z.2
  exact congrFun ((h6.ae_eq_iff_eq _ continuous_const).1 h5) ⟨z, hz⟩

end Bounded

end EmbeddedContact

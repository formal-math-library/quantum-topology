/-
Estimates for linear equations on a punctured surface that are near a regular one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJets
import Canon.Lemmas.FloerApplications.Taubes.Surface.PathEnds
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap

/-!
# Linear equations that are near a regular one

On a punctured surface let the equation `dk(Y) + i dk(i Y) = B (z, k, dk)` be regular.  A function
of class `L²_1` that solves a nearby equation is bounded by its inhomogeneous part.  Nearby means:
off a small set the equation is near the regular one, and near the punctures it is near one with a
nondegenerate loop.

## Main results

* `EmbeddedContact.exists_norm_jetSmul_le`: the equation for products with cut-offs.
* `EmbeddedContact.exists_forall_norm_sobolev_le`: the estimate.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter MeasureTheory Metric Set Manifold
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)

/-- Products of a vector with a cut-off. -/
private theorem norm_smul_le_add {r r₁ r₂ δ : ℝ} (h1 : |r₁| ≤ δ) (h2 : |r₂| ≤ δ) (w a b : ℂ) :
    |r| * ‖(w, a, b)‖ ≤ ‖r • w‖ + ‖r • a + r₁ • w‖ + ‖r • b + r₂ • w‖ + 2 * δ * ‖w‖ := by
  have h3 (c : ℂ) (s : ℝ) (hs : |s| ≤ δ) : ‖r • c‖ ≤ ‖r • c + s • w‖ + δ * ‖w‖ := by
    have h4 := norm_sub_le (r • c + s • w) (s • w)
    rw [add_sub_cancel_right, norm_smul s, Real.norm_eq_abs] at h4
    exact h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (norm_nonneg w)))
  have h4 := h3 a r₁ h1
  have h5 := h3 b r₂ h2
  have h6 : ‖r • (w, a, b)‖ ≤ ‖r • w‖ + ‖r • a‖ + ‖r • b‖ := by
    have h7 : ‖r • (w, a, b)‖ = max ‖r • w‖ (max ‖r • a‖ ‖r • b‖) := rfl
    have h8 := norm_nonneg (r • w)
    have h9 := norm_nonneg (r • a)
    have h10 := norm_nonneg (r • b)
    exact h7.trans_le (max_le (by linarith) (max_le (by linarith) (by linarith)))
  rw [norm_smul, Real.norm_eq_abs] at h6
  linarith

/-- The equation for the product of a function with a cut-off. -/
private theorem norm_cut_le {r r₁ r₂ δ η : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (h : |r| ≤ 2) (h1 : |r₁| ≤ δ)
    (h2 : |r₂| ≤ δ) {w a b g : ℂ} (T : ℂ →L[ℝ] ℂ)
    (h3 : r = 0 ∨ ‖a + I * b - g + T w‖ ≤ η * ‖(w, a, b)‖) :
    ‖r • a + r₁ • w + I * (r • b + r₂ • w) + T (r • w)‖ ≤ 2 * ‖g‖ + η * ‖r • w‖ +
      η * ‖r • a + r₁ • w‖ + η * ‖r • b + r₂ • w‖ + 4 * δ * ‖w‖ := by
  have h4 : r • a + r₁ • w + I * (r • b + r₂ • w) + T (r • w) =
      r • (a + I * b - g + T w) + r • g + (r₁ • w + I * r₂ • w) := by
    rw [map_smul]
    simp only [real_smul]
    ring
  have h5 : ‖r • (a + I * b - g + T w)‖ ≤ η * (|r| * ‖(w, a, b)‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    obtain rfl | h3 := h3
    · simp
    · refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg r)).trans_eq (by ring)
  have h6 := mul_le_mul_of_nonneg_left (norm_smul_le_add (r := r) h1 h2 w a b) hη.1
  have h7 : ‖r • g‖ ≤ 2 * ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg g)
  have h8 : ‖r₁ • w + I * r₂ • w‖ ≤ 2 * (δ * ‖w‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
  have h9 : 0 ≤ δ * ‖w‖ := mul_nonneg ((abs_nonneg _).trans h1) (norm_nonneg w)
  have h10 := mul_le_mul_of_nonneg_right hη.2 h9
  rw [h4]
  refine (norm_add₃_le).trans ?_
  nlinarith

/-- The estimate on the ends. -/
private theorem norm_surfaceMap_jetSmul_le {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hY).volume) {φ : surface v → ℝ}
    (hφ : IsBoundedCutoff (surfaceMetric hY).frame φ) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : η ∈ Icc 0 1)
    (h2 : ∀ z, |φ z| ≤ 2 ∧ ∀ i, |frameDeriv (surfaceFrame Y) i φ z| ≤ δ) (K : SobolevField hY)
    (g : SquareField hY) (h : ∀ᵐ z ∂(surfaceMetric hY).volume, φ z = 0 ∨
      ‖(weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 - g z + T z (weakJet hY K z).1‖ ≤
        η * ‖weakJet hY K z‖) :
    ‖surfaceMap hY hT ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K)‖ ≤
      2 * ‖g‖ + 3 * η * ‖(MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K‖ +
        4 * δ * ‖K‖ := by
  set K' := (MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hφ K with hK'
  have h3 := FloerAnalysis.GLUB.Lp_norm_le_sum_of_ae_le (f := surfaceMap hY hT K')
    (c := ![2, η, η, η, 4 * δ])
    (g := ![g, jetPart hY 0 K', jetPart hY 1 K', jetPart hY 2 K', jetPart hY 0 K]) ?_ ?_
  · have h4 (i : Fin 3) := mul_le_mul_of_nonneg_left (norm_jetPart_le hY i K') hη.1
    have h5 := mul_le_mul_of_nonneg_left (norm_jetPart_le hY 0 K) (by positivity : 0 ≤ 4 * δ)
    have h6 := h4 0
    have h7 := h4 1
    have h8 := h4 2
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at h3
    simp at h3
    linarith
  · have := hη.1
    intro i
    fin_cases i <;> simp <;> linarith
  · filter_upwards [surfaceMap_weakJet_ae hT K', ae_weakJet_eq hY K', ae_weakJet_eq hY K,
      ae_weakJet_jetSmul hY hφ K, h] with z k1 k2 k3 k4 k5
    obtain ⟨w, a, b, hq⟩ : ∃ w a b, weakJet hY K z = (w, a, b) := ⟨_, _, _, rfl⟩
    rw [hq] at k3 k4 k5
    have k6 : jetPart hY 0 K' z = φ z • w := by
      have k6 := congrArg Prod.fst (k2.symm.trans k4)
      simpa using k6
    have k7 : jetPart hY 1 K' z = φ z • a + frameDeriv (surfaceFrame Y) 0 φ z • w :=
      congrArg (fun q => q.2.1) (k2.symm.trans k4)
    have k8 : jetPart hY 2 K' z = φ z • b + frameDeriv (surfaceFrame Y) 1 φ z • w :=
      congrArg (fun q => q.2.2) (k2.symm.trans k4)
    have k9 : jetPart hY 0 K z = w := congrArg Prod.fst k3.symm
    have k10 := norm_cut_le hη (h2 z).1 ((h2 z).2 0) ((h2 z).2 1) (T z) k5
    rw [k1, k2]
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp [k6, k7, k8, k9] at k10 ⊢
    linarith

/-- The linear equation for the product of a function with a cut-off. -/
private theorem norm_cut_sub_le {r r₁ r₂ δ μ ε C : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (h : |r| ≤ 1)
    (h1 : |r₁| ≤ δ) (h2 : |r₂| ≤ δ) {w a b g : ℂ} {B : ℂ × ℂ × ℂ →L[ℝ] ℂ} (hB : ‖B‖ ≤ C)
    (h3 : r = 0 ∨ ‖a + I * b - g - B (w, a, b)‖ ≤ μ * ‖(w, a, b)‖ + ε) :
    ‖r • a + r₁ • w + I * (r • b + r₂ • w) - B (r • w, r • a + r₁ • w, r • b + r₂ • w)‖ ≤
      ‖g‖ + ε + (μ + (2 + C) * δ) * ‖w‖ + μ * ‖a‖ + μ * ‖b‖ := by
  have h4 : r • a + r₁ • w + I * (r • b + r₂ • w) -
      B (r • w, r • a + r₁ • w, r • b + r₂ • w) =
        r • (a + I * b - g - B (w, a, b)) + r • g + (r₁ • w + I * r₂ • w) -
          B (0, r₁ • w, r₂ • w) := by
    have h5 : (r • w, r • a + r₁ • w, r • b + r₂ • w) = r • (w, a, b) + (0, r₁ • w, r₂ • w) := by
      simp
    rw [h5, map_add, map_smul]
    simp only [real_smul]
    ring
  have h5 : ‖r • (a + I * b - g - B (w, a, b))‖ ≤ μ * ‖(w, a, b)‖ + ε := by
    rw [norm_smul, Real.norm_eq_abs]
    obtain rfl | h3 := h3
    · simp only [abs_zero, zero_mul]
      positivity
    · exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h3
  have h6 : ‖(w, a, b)‖ ≤ ‖w‖ + ‖a‖ + ‖b‖ := by
    have h8 := norm_nonneg w
    have h9 := norm_nonneg a
    have h10 := norm_nonneg b
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have h7 : ‖r • g‖ ≤ ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg g) h
  have h8 {s : ℝ} (hs : |s| ≤ δ) : ‖s • w‖ ≤ δ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg w)
  have h9 : ‖r₁ • w + I * r₂ • w‖ ≤ 2 * (δ * ‖w‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, two_mul]
    exact add_le_add (h8 h1) (h8 h2)
  have h10 : ‖B (0, r₁ • w, r₂ • w)‖ ≤ C * (δ * ‖w‖) := by
    refine (B.le_of_opNorm_le hB _).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg B).trans hB))
    refine max_le ?_ (max_le (h8 h1) (h8 h2))
    rw [norm_zero]
    exact (norm_nonneg _).trans (h8 h1)
  have h11 := mul_le_mul_of_nonneg_left h6 hμ
  rw [h4]
  refine (norm_sub_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
  linarith

/-- The linear equation for the product of a function of class `L²_1` with a cut-off. -/
theorem exists_norm_jetSmul_le {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {C : ℝ}
    (hB : ContinuousOn B v.interior) (hb : ∀ z ∈ v.interior, ‖B z‖ ≤ C) {ψ : surface v → ℝ}
    (hψ : IsBoundedCutoff (surfaceMetric hY).frame ψ) {δ μ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hμ : 0 ≤ μ) (h2 : ∀ z, |ψ z| ≤ 1 ∧ ∀ i, |frameDeriv (surfaceFrame Y) i ψ z| ≤ δ)
    (K : SobolevField hY) (g h : SquareField hY)
    (hK : ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, ψ z = 0 ∨
      ‖(weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 - g z - B z (weakJet hY K z)‖ ≤
        μ * ‖weakJet hY K z‖ + ‖h z‖) :
    ∃ G : SquareField hY, (∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
      let q := weakJet hY ((MetricBundle.trivial (surfaceMetric hY) ℂ).jetSmul hψ K) z
      q.2.1 + I * q.2.2 = B z q + G z) ∧
        ‖G‖ ≤ ‖g‖ + ‖h‖ + (3 * μ + (2 + C) * δ) * ‖K‖ := by
  obtain ⟨D, hD⟩ := exists_termMap hY hB ⟨C, hb⟩
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  set K' := F.jetSmul hψ K with hK'
  set D₀ := F.diracOperator ![.id ℝ ℂ, mulI] 0
  refine ⟨D₀ K' - D K', ?_, ?_⟩
  · filter_upwards [ae_diracOperator_eq hY K', hD K', Lp.coeFn_sub (D₀ K') (D K')] with z k1 k2 k3
    dsimp only
    rw [k3, Pi.sub_apply, k1, k2]
    ring
  have h3 := FloerAnalysis.GLUB.Lp_norm_le_sum_of_ae_le (f := D₀ K' - D K')
    (c := ![1, 1, μ + (2 + C) * δ, μ, μ])
    (g := ![g, h, jetPart hY 0 K, jetPart hY 1 K, jetPart hY 2 K]) ?_ ?_
  · have h4 := mul_le_mul_of_nonneg_left (norm_jetPart_le hY 0 K)
      (by positivity : 0 ≤ μ + (2 + C) * δ)
    have h5 := mul_le_mul_of_nonneg_left (norm_jetPart_le hY 1 K) hμ
    have h6 := mul_le_mul_of_nonneg_left (norm_jetPart_le hY 2 K) hμ
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at h3
    simp at h3
    linarith
  · have h4 : 0 ≤ μ + (2 + C) * δ := by positivity
    intro i
    fin_cases i <;> simp <;> linarith
  · filter_upwards [ae_diracOperator_eq hY K', hD K', Lp.coeFn_sub (D₀ K') (D K'),
      ae_weakJet_eq hY K, ae_weakJet_jetSmul hY hψ K, hK] with z k1 k2 k3 k4 k5 k6
    obtain ⟨w, a, b, hq⟩ : ∃ w a b, weakJet hY K z = (w, a, b) := ⟨_, _, _, rfl⟩
    rw [hq] at k4 k5 k6
    have k7 := norm_cut_sub_le hμ (norm_nonneg (h z)) (h2 z).1 ((h2 z).2 0) ((h2 z).2 1)
      (hb z z.2) k6
    have k8 : weakJet hY K' z = (ψ z • w, ψ z • a + frameDeriv (surfaceFrame Y) 0 ψ z • w,
        ψ z • b + frameDeriv (surfaceFrame Y) 1 ψ z • w) := by
      rw [k5]
      simp
    have k9 : w = jetPart hY 0 K z := congrArg Prod.fst k4
    have k10 : a = jetPart hY 1 K z := congrArg (fun q => q.2.1) k4
    have k11 : b = jetPart hY 2 K z := congrArg (fun q => q.2.2) k4
    rw [k3, Pi.sub_apply, k1, k2, k8]
    simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp [← k9, ← k10, ← k11] at k7 ⊢
    linarith

variable {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {θ : v.Domain → ℂ}

/-- **The linear estimate** for equations that are near a regular one off a small set. -/
theorem exists_forall_norm_sobolev_le [CompactSpace v.Domain] [T2Space v.Domain]
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
    (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior) :
    ∃ η > 0, ∀ B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
    ContinuousOn B v.interior → (∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C) → IsRegularTerm hY θ B →
    ∀ s : v.Domain → ℝ, (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
    ∀ N : v.Domain → Set v.Domain, (∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) → ∀ K : ℝ,
      ∃ (μ C : ℝ) (Q : Set v.Domain), 0 < μ ∧ IsCompact Q ∧ Q ⊆ v.interior ∧
        (∀ z ∈ v.interior \ Q, ∃ p ∈ v.punctures, z ∈ N p) ∧
        ∀ (k : SobolevField hY) (g : SquareField hY) (Z : Set v.Domain),
          (surfaceMetric hY).volume {z : surface v | ↑z ∈ Z} ≤ ENNReal.ofReal μ →
          (∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
            IsNearTerm v σ l B (fun p => S p (s p)) N Q Z K μ η z
              ((weakJet hY k z).2.1 + I * (weakJet hY k z).2.2 - g z) (weakJet hY k z)) →
          ‖k‖ ≤ C * (‖g‖ +
            |∫ z : surface v, (θ z * (weakJet hY k z).1).re ∂(surfaceMetric hY).volume|) := by
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  have hHe := hH.isExhaustion hY
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_norm_jetSmul_le hY hS hH
  obtain ⟨C₄, hC₄, h4⟩ := exists_forall_exists_norm_le hY
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨1 / (6 * C₁), by positivity, fun B hB hb hR s hs N hN K => ?_⟩
  obtain ⟨c, hc, h2⟩ := hR.exists_norm_le hY hB hb hθ hθs
  obtain ⟨b, hb0, hb⟩ : ∃ b ≥ 0, ∀ z ∈ v.interior, ‖B z‖ ≤ b :=
    hb.elim fun b hb => ⟨max b 0, le_max_right _ _, fun z hz => (hb z hz).trans (le_max_left _ _)⟩
  obtain ⟨T, hT, hTS⟩ := exists_isSurfacePotential σ l (A := fun p => S p (s p))
    fun p hp => ((hS p hp).2 _ (hs p hp)).1
  obtain ⟨R₁, h1⟩ := h1 s T hT hs
  obtain ⟨R₂, hR₂⟩ := hH.exists_forall_lt (P := fun z => θ z = 0 ∧ ∃ p ∈ v.punctures, z ∈ N p ∧
    endTurn v p (σ p) (l p) z • T z = S p (s p) (endCoordinate v p (σ p) z).im) fun p hp => by
      have h5 : ∀ᶠ z in 𝓝[≠] p, θ z = 0 := nhdsWithin_le_nhds
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hθs h hp)
      filter_upwards [h5, hN p hp, hTS p hp] with z k1 k2 k3
      exact ⟨k1, p, hp, k2, k3⟩
  obtain ⟨ψ, Cψ, -, hψ, hψb, hψc, hψd, hψ0, hψ1⟩ := hHe.exists_cutoffs
  -- the slope of the cut-off and the size of the small set
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, (8 * C₁ + c * (2 + b)) * δ = 1 / 4 :=
    ⟨1 / (4 * (8 * C₁ + c * (2 + b))), by positivity, by field_simp⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max R₁ R₂) (Cψ / δ))
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ : (R₁ < n ∧ R₂ < n) ∧ Cψ / δ < n := by
    rwa [max_lt_iff, max_lt_iff] at hn
  have hn4 : Cψ / (n + 1) ≤ δ := by
    rw [div_lt_iff₀ hδ] at hn3
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨r, hr, hr1, hr'⟩ : ∃ r > 0, r ≤ 1 ∧ c * (3 + |K| * C₄) * r ≤ 1 / 4 := by
    have h5 : 0 < c * (3 + |K| * C₄) := by positivity
    refine ⟨min 1 (1 / (4 * (c * (3 + |K| * C₄)))), by positivity, min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) h5.le).trans_eq ?_
    field_simp
  refine ⟨r ^ 4, 2 * (4 * C₁ + c), Subtype.val '' {z : surface v | H z ≤ 2 * (n + 1)},
    by positivity, (hHe.isCompact_le _).image continuous_subtype_val, ?_, fun z hz => ?_,
    fun k g Z hZ hk => ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · obtain ⟨-, p, hp, hzp, -⟩ := hR₂ z hz.1 (by
      by_contra h5
      exact hz.2 ⟨⟨z, hz.1⟩, by
        change H z ≤ 2 * (n + 1)
        linarith, rfl⟩)
    exact ⟨p, hp, hzp⟩
  set F := MetricBundle.trivial (surfaceMetric hY) ℂ
  have hφ : IsBoundedCutoff (surfaceFrame Y) fun z : surface v => 1 - ψ n (H z) := by
    refine hHe.isBoundedCutoff_comp (ψ := fun t => 1 - ψ n t) (contDiff_const.sub (hψ n))
      (C := max 2 Cψ) fun t => ⟨?_, ?_⟩
    · have h5 := abs_le.1 (hψb n t).1
      exact (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
    · rw [deriv_const_sub, abs_neg]
      exact (hψb n t).2.trans (le_max_right _ _)
  have hφd (z : surface v) : |1 - ψ n (H z)| ≤ 2 ∧
      ∀ i, |frameDeriv (surfaceFrame Y) i (fun z : surface v => 1 - ψ n (H z)) z| ≤ δ := by
    have h5 := abs_le.1 (hψd n z).1
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun i => ?_⟩
    have h6 := (hψd n z).2 i
    rw [hHe.frameDeriv_comp ((hψ n).differentiable (by simp))] at h6
    rw [hHe.frameDeriv_comp (ψ := fun t => 1 - ψ n t)
      ((contDiff_const.sub (hψ n)).differentiable (by simp)), deriv_const_sub, neg_mul, abs_neg]
    exact h6.trans hn4
  -- the ends
  have h5 := norm_surfaceMap_jetSmul_le hY (hT.memLp hY) hφ hδ.le (η := 1 / (6 * C₁))
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩ hφd k g (by
      filter_upwards [hk] with z hz
      obtain h5 | h5 := le_or_gt (H z) (n + 1)
      · exact .inl (by rw [hψ1 n _ h5, sub_self])
      · obtain ⟨-, p, hp, hzp, hzT⟩ := hR₂ z z.2 (by linarith)
        have h6 := hz.2 p hp hzp
        dsimp only at h6
        rw [← hzT, smul_apply, smul_eq_mul, ← mul_add, norm_mul, norm_endTurn, one_mul] at h6
        exact .inr h6)
  have h6 := h1 _ hφ (fun z hz => by rw [hψ1 n _ (by linarith), sub_self]) k
  -- the middle
  obtain ⟨h, hh, hhZ⟩ := h4 r {z : surface v | (z : v.Domain) ∈ Z} hr.le hZ k
  obtain ⟨G, hG, hG'⟩ := exists_norm_jetSmul_le hY hB hb (hψc n) hb0 hδ.le
    (by positivity : 0 ≤ r ^ 4) (fun z => ⟨(hψd n z).1, fun i => ((hψd n z).2 i).trans hn4⟩) k g
      (|K| • h) (by
        filter_upwards [hk, hhZ, Lp.coeFn_smul |K| h] with z k1 k2 k3
        obtain h5 | h5 := le_or_gt (2 * (n + 1 : ℝ)) (H z)
        · exact .inl (hψ0 n _ h5)
        · refine .inr ((k1.1 ⟨z, h5.le, rfl⟩).trans (add_le_add le_rfl ?_))
          rw [k3, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_abs]
          by_cases h6 : (z : v.Domain) ∈ Z
          · rw [indicator_of_mem h6]
            exact mul_le_mul (le_abs_self K) (k2 h6) (norm_nonneg _) (abs_nonneg K)
          · rw [indicator_of_notMem h6, zero_mul]
            positivity)
  have h7 := h2 _ G hG
  have h8 : ∫ z : surface v, (θ z * (weakJet hY (F.jetSmul (hψc n) k) z).1).re
      ∂(surfaceMetric hY).volume = ∫ z : surface v, (θ z * (weakJet hY k z).1).re
        ∂(surfaceMetric hY).volume := by
    refine integral_congr_ae ?_
    filter_upwards [ae_weakJet_jetSmul hY (hψc n) k] with z hz
    obtain h5 | h5 := le_or_gt (H z) (n + 1)
    · rw [hz, hψ1 n _ h5]
      simp
    · rw [(hR₂ z z.2 (by linarith)).1, zero_mul, zero_mul]
  rw [h8] at h7
  have h9 : ‖k‖ ≤ ‖F.jetSmul hφ k‖ + ‖F.jetSmul (hψc n) k‖ := by
    conv_lhs => rw [← jetSmul_add_jetSmul hY hφ (hψc n) (fun z => sub_add_cancel _ _) k]
    exact norm_add_le _ _
  have h10 : ‖F.jetSmul hφ k‖ ≤ 4 * C₁ * ‖g‖ + 8 * C₁ * δ * ‖k‖ := by
    have h11 := h6.trans (mul_le_mul_of_nonneg_left h5 hC₁0.le)
    have h12 : C₁ * (2 * ‖g‖ + 3 * (1 / (6 * C₁)) * ‖F.jetSmul hφ k‖ + 4 * δ * ‖k‖) =
        2 * C₁ * ‖g‖ + ‖F.jetSmul hφ k‖ / 2 + 4 * C₁ * δ * ‖k‖ := by
      field_simp
      ring
    rw [h12] at h11
    linarith
  have h11 : ‖|K| • h‖ ≤ |K| * C₄ * r * ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_abs]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg K)).trans_eq (by ring)
  have h12 : c * (3 * r ^ 4 + |K| * C₄ * r) ≤ 1 / 4 := by
    have h13 : r ^ 4 ≤ r := pow_le_of_le_one hr.le hr1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans ((mul_assoc _ _ _).symm.trans_le hr')
    linarith
  have h13 := h7.trans (mul_le_mul_of_nonneg_left (add_le_add (hG'.trans (add_le_add (add_le_add
    le_rfl h11) le_rfl)) le_rfl) hc.le)
  have h14 := mul_le_mul_of_nonneg_right h12 (norm_nonneg k)
  have h15 : (8 * C₁ + c * (2 + b)) * δ * ‖k‖ = 1 / 4 * ‖k‖ := by rw [hδ']
  have h16 := mul_nonneg hC₁0.le (abs_nonneg
    (∫ z : surface v, (θ z * (weakJet hY k z).1).re ∂(surfaceMetric hY).volume))
  linarith

end EmbeddedContact

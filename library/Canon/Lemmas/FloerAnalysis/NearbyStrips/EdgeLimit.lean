/-
The limits of differences of holomorphic maps of strips are real on the edges.
-/
import Canon.Lemmas.FloerAnalysis.NearbyStrips.LineForms
import Canon.Lemmas.FloerAnalysis.Transverse.LinearRegularity

/-!
# The limit is real on the edges

Let holomorphic maps of slightly narrower strips tend to a holomorphic disc, so that the imaginary
parts of the differences on the edges are small. Then the limit of the differences, divided by their
size, is real on the edges, in the weak sense.

## Main result

* `FloerAnalysis.NearbyStrips.IsApproaching.tendsto_integral_edge`
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- The integral of a function that is zero outside an interval. -/
private theorem abs_integral_le {φ ψ : ℝ → ℝ} {c T : ℝ} (hψ : Continuous ψ)
    (h0 : ∀ t ∉ Icc (-T) T, φ t = 0) (h : ∀ t, |φ t| ≤ c * ψ t) :
    |∫ t, φ t| ≤ c * ∫ t in Icc (-T) T, ψ t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← integral_const_mul,
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((continuous_const.mul hψ).continuousOn.integrableOn_compact
    isCompact_Icc) (.of_forall h)

/-- An integral is bounded by the integral of the square. -/
private theorem two_mul_integral_le {φ : ℝ → ℝ} (hφ : Continuous φ) {T a : ℝ} (hT : 0 ≤ T)
    (ha : 0 < a) :
    2 * ∫ t in Icc (-T) T, φ t ≤ 2 * T * a + (∫ t in (-T)..T, φ t ^ 2) / a := by
  have hi {φ : ℝ → ℝ} (hφ : Continuous φ) : IntegrableOn φ (Icc (-T) T) :=
    hφ.continuousOn.integrableOn_compact isCompact_Icc
  have h1 : 0 ≤ ∫ t in Icc (-T) T, (a + φ t ^ 2 / a - 2 * φ t) := integral_nonneg fun t => by
    have h2 : a + φ t ^ 2 / a - 2 * φ t = (φ t - a) ^ 2 / a := by field_simp; ring
    simp only [h2, Pi.zero_apply]
    positivity
  rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
    (hi (by fun_prop)), integral_const_mul, integral_div, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h1
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  linarith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections d p}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R C ℓ : ℝ} {μ N : ℕ → ℝ} {U : ℕ → ℂ → X}

variable [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hp : 2 < p) (hp' : p ≠ ⊤)
  (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u)
  (hξ : IsSectionOf Φ ρ ξ u)
include hp hp' h hΦ hhol hξ

/-- The limit is real on one of the two edges. -/
private theorem IsApproaching.tendsto_integral
    (hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) C ℓ μ N U)
    {η : ℝ × ℝ → Fin d → ℂ} (hlim : ∀ K, IsCompact K → K ⊆ Transverse.openStrip →
      TendstoUniformlyOn (fun n q => (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩) η atTop K)
    {w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hw0 : ∀ t : ℝ, ∀ v ∈ realVectors d, w (1 / 2 + σ * (1 / 2), t) v = 0) :
    Tendsto (fun r => ∫ t, w (1 / 2 + σ * (1 / 2 - r), t) (η (1 / 2 + σ * (1 / 2 - r), t)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA⟩ := hw.continuous.bounded_above_of_compact_support hwc
  obtain ⟨A', hA'⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  obtain ⟨T, hT, hwT⟩ : ∃ T : ℝ, 0 ≤ T ∧ ∀ s t, t ∉ Icc (-T) T → w (s, t) = 0 := by
    obtain ⟨T, hT, h1⟩ := hwc.isCompact.isBounded.subset_closedBall_lt 0 0
    refine ⟨T, hT.le, fun s t ht => image_eq_zero_of_notMem_tsupport fun h => ht (abs_le.1 ?_)⟩
    exact (norm_snd_le (s, t)).trans (mem_closedBall_zero_iff.1 (h1 h))
  set l : ℝ → (Fin d → ℂ) →L[ℝ] ℝ := fun t => w (1 / 2 + σ * (1 / 2), t) with hl
  have hls : ContDiff ℝ ∞ l := hw.comp (contDiff_const.prodMk contDiff_id)
  have hlT : tsupport l ⊆ Icc (-T) T :=
    closure_minimal (fun t ht => by_contra fun h => ht (hwT _ _ h)) isClosed_Icc
  have hwT' (s t) (ht : t ∉ Icc (-(T + 1)) (T + 1)) : w (s, t) = 0 :=
    hwT s t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := (hU.integral_le 0).exists
    exact nonneg_of_mul_nonneg_left ((integral_nonneg fun _ => by positivity).trans hn)
      (pow_pos (hU.size_pos n) 2)
  set B := T + 1 + C / 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hIm (v : Fin d → ℂ) (t : ℝ) : |l t v| ≤ A * ‖TorusChart.coordIm d v‖ := by
    set v' : Fin d → ℂ := fun k => (v k).im * I with hv'
    have h1 : l t v = l t v' := by
      rw [← sub_eq_zero, ← map_sub]
      exact hw0 t _ fun k => by simp [hv']
    have h2 : ‖v'‖ ≤ ‖TorusChart.coordIm d v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun k => by simpa [hv', TorusChart.coordIm] using norm_le_pi_norm (TorusChart.coordIm d v) k
    rw [h1]
    exact ((l t).le_opNorm v').trans (mul_le_mul (hA _) h2 (norm_nonneg _) hA0)
  suffices h0 : ∀ ε > 0, ∃ C' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |∫ t, w (1 / 2 + σ * (1 / 2 - r), t) (η (1 / 2 + σ * (1 / 2 - r), t))| ≤ ε + C' * r by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨C', hC'⟩ := h0 (ε / 2) (half_pos hε)
    have h1 : Tendsto (fun r => C' * r) (𝓝[>] 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans_eq (by simp)
    filter_upwards [hC', h1.eventually (gt_mem_nhds (half_pos hε))] with r h2 h3
    rw [Real.dist_0_eq_abs]
    linarith
  intro ε hε
  obtain ⟨δ, hδ, O, hO, hOW, C₁, hC₁, h1⟩ := exists_abs_integral_sub_le hp hp' h hΦ hhol hξ
    (ε := ε / (2 * (2 * A * B + 1))) (by positivity) hσ hls hlT
  refine ⟨A' * B + C₁ * B, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hU.pos hδ.1)] with r hr
  have hrℓ := hr.2.trans_le (min_le_left _ _)
  have hrδ := hr.2.trans_le (min_le_right _ _)
  set e : ℝ := 1 / 2 + σ * (1 / 2 - r) with he
  have he1 : e ∈ Ioo 0 1 := by
    obtain rfl | rfl := hσ
    · exact ⟨by linarith [hδ.2], by linarith [hr.1]⟩
    · exact ⟨by linarith [hr.1], by linarith [hδ.2]⟩
  have h2 : Tendsto (fun n => ∫ t, w (e, t) ((N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨e, t⟩)) atTop
      (𝓝 (∫ t, w (e, t) (η (e, t)))) := by
    have h3 (f : ℝ → Fin d → ℂ) : ∫ t, w (e, t) (f t) =
        ∫ t in (-(T + 1))..(T + 1), w (e, t) (f t) := by
      refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
      have h4 : t ∈ Icc (-T) T := by_contra fun h => ht (by simp [hwT e t h])
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    simp only [h3]
    refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn ?_ ?_
    · filter_upwards [hU.isNearbyStrip O hO, hU.tendsto.eventually (gt_mem_nhds hr.1)] with n hn hμr
      exact ((hw.continuous.comp (by fun_prop : Continuous fun t : ℝ => (e, t))).clm_apply
        ((hn.continuous_gap h ξ hOW (hU.width_pos n) hσ
          ⟨hμr.le, by linarith [hδ.2]⟩).const_smul (N n)⁻¹)).continuousOn
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε' hε' => ?_
      have h4 := Metric.tendstoUniformlyOn_iff.1 (hlim ({e} ×ˢ Icc (-(T + 1)) (T + 1))
        (isCompact_singleton.prod isCompact_Icc) (prod_mono (singleton_subset_iff.2 he1)
          (subset_univ _))) (ε' / (A + 1)) (by positivity)
      filter_upwards [h4] with n hn t ht
      rw [uIcc_of_le (by linarith)] at ht
      have h5 := hn (e, t) ⟨rfl, ht⟩
      rw [dist_eq_norm] at h5 ⊢
      rw [← map_sub]
      refine ((w (e, t)).le_opNorm _).trans_lt ((mul_le_mul_of_nonneg_right (hA _)
        (norm_nonneg _)).trans_lt ?_)
      rw [lt_div_iff₀ (by positivity)] at h5
      refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)).trans_lt ((mul_comm _ _).trans_lt h5)
  refine le_of_tendsto h2.abs ?_
  set κ : ℝ := ε / (2 * (A * (T + 2) + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  filter_upwards [hU.isNearbyStrip O hO, hU.tendsto.eventually (gt_mem_nhds hr.1),
    hU.integral_line_le (T + 1), (hU.tendsto_edge (T + 1)).eventually (gt_mem_nhds (pow_pos hκ0 2))]
    with n hn hμr hline hedge
  have hN := hU.size_pos n
  set D : ℝ → ℝ → Fin d → ℂ :=
    fun r t => gap Ψ (CR.rep ξ) (U n) ⟨1 / 2 + σ * (1 / 2 - r), t⟩ with hD
  have hDc (a) (ha : a ∈ Icc (μ n) r) : Continuous (D a) :=
    hn.continuous_gap h ξ hOW (hU.width_pos n) hσ ⟨ha.1, by linarith [ha.2, hδ.2]⟩
  have hDB (a) (ha : a ∈ Icc (μ n) r) : ∫ t in Icc (-(T + 1)) (T + 1), ‖D a t‖ ≤ B * N n := by
    have h3 := two_mul_integral_le (hDc a ha).norm (T := T + 1) (by positivity) hN
    have h4 := hline σ hσ a ⟨ha.1, ha.2.trans hrℓ.le⟩
    have h5 : (∫ t in (-(T + 1))..(T + 1), ‖D a t‖ ^ 2) / N n ≤ C * N n := by
      rw [div_le_iff₀ hN]
      exact h4.trans_eq (by ring)
    rw [hB]
    linarith
  have h3 := h1 (μ n) (hU.width_pos n) (U n) hn r ⟨hμr.le, hrδ.le⟩ (B * N n) hDB
  simp only [map_smul, smul_eq_mul, integral_const_mul, abs_mul, abs_inv, abs_of_pos hN]
  rw [inv_mul_le_iff₀ hN]
  have hμ' : μ n ∈ Icc (μ n) r := ⟨le_rfl, hμr.le⟩
  have hr' : r ∈ Icc (μ n) r := ⟨hμr.le, le_rfl⟩
  have hi {φ : ℝ → ℝ} (hφ : Continuous φ) : IntegrableOn φ (Icc (-(T + 1)) (T + 1)) :=
    hφ.continuousOn.integrableOn_compact isCompact_Icc
  have hwi (s) : Integrable fun t => w (s, t) (D r t) :=
    ((hw.continuous.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).clm_apply
      (hDc r hr')).integrable_of_hasCompactSupport (.intro (isCompact_Icc (a := -T) (b := T))
        fun t ht => by simp [hwT s t ht])
  have h4 : |∫ t, w (e, t) (D r t) - l t (D r t)| ≤ A' * r * (B * N n) := by
    refine (abs_integral_le (hDc r hr').norm (fun t ht => by simp [hl, hwT' _ t ht]) fun t => ?_
      ).trans (mul_le_mul_of_nonneg_left (hDB r hr') (mul_nonneg A'.2 hr.1.le))
    refine ((w (e, t) - l t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (hA'.norm_sub_le _ _).trans_eq ?_
    have h5 : e - (1 / 2 + σ * (1 / 2)) = -σ * r := by rw [he]; ring
    rw [Prod.mk_sub_mk, h5, sub_self, Prod.norm_mk, norm_zero, norm_mul,
      Real.norm_of_nonneg hr.1.le]
    obtain rfl | rfl := hσ <;> simp [hr.1.le]
  have h5 : ∫ t, ‖l t‖ * (‖D r t‖ + ‖D (μ n) t‖) ≤ A * (B * N n + B * N n) := by
    refine (le_abs_self _).trans ((abs_integral_le (c := A) ((hDc r hr').norm.add
      (hDc _ hμ').norm) (fun t ht => by simp [hl, hwT' _ t ht]) fun t => ?_).trans
        (mul_le_mul_of_nonneg_left ((integral_add (hi (hDc r hr').norm)
          (hi (hDc _ hμ').norm)).trans_le (add_le_add (hDB r hr') (hDB _ hμ'))) hA0))
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hA _) (by positivity)
  have h6 : |∫ t, l t (D (μ n) t)| ≤ ε / 2 * N n := by
    have h7 : Continuous fun t => ‖TorusChart.coordIm d (D (μ n) t)‖ :=
      ((TorusChart.coordIm d).continuous.comp (hDc _ hμ')).norm
    refine (abs_integral_le (T := T + 1) h7 (fun t ht => by simp [hl, hwT' _ t ht])
      fun t => hIm _ t).trans ?_
    have h8 := two_mul_integral_le h7 (T := T + 1) (by positivity) (mul_pos hκ0 hN)
    have h9 : ∫ t in (-(T + 1))..(T + 1), ‖TorusChart.coordIm d (D (μ n) t)‖ ^ 2 ≤
        κ ^ 2 * N n ^ 2 := by
      have h10 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) := (TorusChart.coordIm d).continuous.comp
        (hn.continuous_gap h ξ hOW (hU.width_pos n) hσ ⟨le_rfl, by linarith [hδ.2]⟩)
      have h11 := h10 1 (.inl rfl)
      have h12 := h10 (-1) (.inr rfl)
      rw [show 1 / 2 + 1 * (1 / 2 - μ n) = 1 - μ n by ring] at h11
      rw [show 1 / 2 + -1 * (1 / 2 - μ n) = μ n by ring] at h12
      refine (intervalIntegral.integral_mono_on (by linarith) ((h7.pow 2).intervalIntegrable _ _)
        (((h12.norm.pow 2).add (h11.norm.pow 2)).intervalIntegrable _ _) fun t _ => ?_).trans
          ((div_lt_iff₀ (pow_pos hN 2)).1 hedge).le
      obtain rfl | rfl := hσ
      · simp only [hD, show 1 / 2 + 1 * (1 / 2 - μ n) = 1 - μ n by ring]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · simp only [hD, show 1 / 2 + -1 * (1 / 2 - μ n) = μ n by ring]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have h10 : (∫ t in (-(T + 1))..(T + 1), ‖TorusChart.coordIm d (D (μ n) t)‖ ^ 2) / (κ * N n) ≤
        κ * N n := by
      rw [div_le_iff₀ (by positivity)]
      exact h9.trans_eq (by ring)
    have h11 : A * (T + 2) * κ ≤ ε / 2 := by
      rw [hκ, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      linarith
    calc A * ∫ t in Icc (-(T + 1)) (T + 1), ‖TorusChart.coordIm d (D (μ n) t)‖
        ≤ A * ((T + 2) * (κ * N n)) := by
          gcongr
          linarith [mul_pos hκ0 hN]
      _ = A * (T + 2) * κ * N n := by ring
      _ ≤ ε / 2 * N n := by gcongr
  rw [integral_sub (hwi e) (hwi _)] at h4
  have h7 : ε / (2 * (2 * A * B + 1)) * (A * (B * N n + B * N n)) ≤ ε / 2 * N n := by
    have h8 : ε / (2 * (2 * A * B + 1)) * (2 * A * B) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right h8 hN.le)
  have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ε / (2 * (2 * A * B + 1)) by positivity)
  have h9 := abs_le.1 h4
  have h10 := abs_le.1 h3
  have h11 := abs_le.1 h6
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The limit is real on the edges**, in the weak sense. -/
theorem IsApproaching.tendsto_integral_edge
    (hU : IsApproaching Ψ (CR.rep ξ) (fun ζ => stripForm u (ζ.re, ζ.im)) C ℓ μ N U)
    {η : ℝ × ℝ → Fin d → ℂ} (hlim : ∀ K, IsCompact K → K ⊆ Transverse.openStrip →
      TendstoUniformlyOn (fun n q => (N n)⁻¹ • gap Ψ (CR.rep ξ) (U n) ⟨q.1, q.2⟩) η atTop K)
    {w : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hw0 : ∀ t : ℝ, ∀ v ∈ realVectors d, w (0, t) v = 0 ∧ w (1, t) v = 0) :
    Tendsto (fun s => ∫ t, w (s, t) (η (s, t))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => ∫ t, w (s, t) (η (s, t))) (𝓝[<] 1) (𝓝 0) := by
  have h1 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) := hU.tendsto_integral hp hp' h hΦ hhol hξ hlim hw hwc hσ
  constructor
  · refine (h1 (.inr rfl) fun t v hv => ?_).congr fun s => ?_
    · simpa using (hw0 t v hv).1
    · simp
  · have h2 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨((continuous_const.sub continuous_id).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun s hs => mem_Ioi.2 (sub_pos.2 hs)⟩
    refine ((h1 (.inl rfl) fun t v hv => ?_).comp h2).congr fun s => ?_
    · rw [show (1 / 2 + 1 * (1 / 2) : ℝ) = 1 by norm_num]
      exact (hw0 t v hv).2
    · simp only [Function.comp_apply, show 1 / 2 + 1 * (1 / 2 - (1 - s)) = s by ring]

end FloerAnalysis.NearbyStrips

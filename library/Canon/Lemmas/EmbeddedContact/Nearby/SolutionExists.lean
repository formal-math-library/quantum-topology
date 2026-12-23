/-
Solutions of equations on a punctured surface near a given one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Extension
import Canon.Lemmas.EmbeddedContact.Nearby.Solvable
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.UniformBounds
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing

/-!
# Solutions near a given one

On a punctured surface let `df(Y) + i df(i Y) = R (z, f, df)` have only one small solution `f`.
Then the equations that converge to it have solutions near `f`.

## Main results

* `EmbeddedContact.exists_forall_eventually_exists`: these solutions.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)
  {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s))
  {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)

include hY hS hθ hθs

/-- **Nearby equations have a solution near the given one.** -/
theorem exists_forall_eventually_exists : ∃ η₀ ε₀ : ℝ, 0 < η₀ ∧ 0 < ε₀ ∧
    ∀ {K ε η r r₁ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ}
      {f : v.Domain → ℂ} {s : v.Domain → ℝ}, ε ≤ ε₀ → η < η₀ → 0 < r → r < r₁ →
      (∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) →
      IsThinLimit hY (fun p => S p (s p)) K ε r₁ η R R' f → IsOnlySolution hY θ r R f →
      (∃ η' < η₀, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
        IsNearlyLinear v σ l (S p) p N r₁ η' ε κ R) →
      ∀ κ > 0, ∀ᶠ n in atTop, ∃ (f' : v.Domain → ℂ) (k : SobolevField hY),
        IsTermSolution v Y (R' n) f' ∧
        (∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY k z = fieldJet Y f' z) ∧
        ∫ z : surface v, (θ z * f' z).re ∂(surfaceMetric hY).volume = 0 ∧
        ∀ z ∈ v.interior, ‖fieldJet Y f' z - fieldJet Y f z‖ ≤ κ := by
  obtain ⟨η₁, hη₁, H₁⟩ := exists_forall_exists_eq hY hS hθ hθs
  obtain ⟨ε₁, hε₁, H₂⟩ := exists_isTermSolution_of_weakJet hY
  obtain ⟨ε₂, hε₂, H₃⟩ := exists_forall_norm_fieldJet_sub_le hY
  obtain ⟨η₂, ε₃, hη₂, hε₃, H₄⟩ := exists_forall_tendsto_fieldJet hY hS
  obtain ⟨C, hC, HE⟩ := exists_term_extension hY
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (η₁ / C) η₂, min (min ε₁ ε₂ / C) ε₃, by positivity, by positivity,
    fun {K ε η r r₁ R R' f s} hε hη hr hr₁ hs hR hf hend κ hκ => ?_⟩
  obtain ⟨r', hr', hfr'⟩ := hf.exists_lt
  have hfr (z : v.Domain) (hz : z ∈ v.interior) : ‖fieldJet Y f z‖ ≤ r := (hfr' z hz).trans hr'.le
  obtain ⟨η', hη', hend⟩ := hend
  have hq := contMDiffOn_fieldJet hY hf.contMDiffOn
  have hq0 := H₄ hr hr₁ (hR.isTameTerm.mono (hε.trans (min_le_right _ _))) (fun p hp κ hκ =>
    (hend p hp κ hκ).imp fun N hN => ⟨hN.1, hN.2.mono (hη'.le.trans (min_le_right _ _))
      (hε.trans (min_le_right _ _)) le_rfl⟩) hf.toIsTermSolution hfr
  -- the linearised equation
  obtain ⟨η'', h1, h2⟩ : ∃ η'' , max η 0 < η'' ∧ η'' < η₁ / C :=
    exists_between (max_lt (hη.trans_le (min_le_left _ _)) (by positivity))
  have h0 : 0 < η'' := (le_max_right _ _).trans_lt h1
  have h2' : C * η'' ≤ η₁ := by
    rw [mul_comm, ← le_div_iff₀ hC0]
    exact h2.le
  obtain ⟨N₀, hN₀, HN⟩ := hR.exists_forall_isNearTerm ((le_max_left _ _).trans_lt h1) h0
    hf.contMDiffOn hr₁ hfr hq0
  obtain ⟨T, hT, hTS⟩ := exists_isSurfacePotential σ l (A := fun p => S p (s p)) fun p hp =>
    ((hS p hp).2 _ (hs p hp)).1
  set B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z => fderiv ℝ (R z) (fieldJet Y f z)
  set N : v.Domain → Set v.Domain := fun p => N₀ p ∩ {z | endTurn v p (σ p) (l p) z • T z =
    S p (s p) (endCoordinate v p (σ p) z).im}
  have hN (p : v.Domain) (hp : p ∈ v.punctures) : N p ∈ 𝓝[≠] p := inter_mem (hN₀ p hp) (hTS p hp)
  have hmono {Q Z : Set v.Domain} {K μ η η' : ℝ} {z : v.Domain} {a : ℂ} {q : ℂ × ℂ × ℂ}
      (h : IsNearTerm v σ l B (fun p => S p (s p)) N₀ Q Z K μ η z a q) (hη : η ≤ η') :
      IsNearTerm v σ l B (fun p => S p (s p)) N Q Z K μ η' z a q :=
    ⟨h.1, fun p hp hz => (h.2 p hp hz.1).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg q))⟩
  have hBN (z : v.Domain) (hz : z ∈ v.interior) (q : ℂ × ℂ × ℂ) :
      IsNearTerm v σ l B (fun p => S p (s p)) N ∅ ∅ 0 0 η'' z (B z q) q := by
    obtain ⟨κ, hκ, n, hn⟩ := HN ∅ (empty_subset _) isCompact_empty 1 one_pos
    obtain ⟨Z, -, h⟩ := hn n le_rfl
    exact ⟨fun h => h.elim, (hmono ((h z hz (fieldJet Y f z) (by simpa using hκ)).2 (R z)
      (mem_insert _ _) q) le_rfl).2⟩
  have hBc : ContinuousOn B v.interior :=
    (hR.isTameTerm.contMDiffOn_fderiv.comp (contMDiffOn_id.prodMk hq) fun z hz =>
      ⟨hz, mem_ball_zero_iff.2 ((hfr z hz).trans_lt hr₁)⟩).continuousOn
  have hBK (z : v.Domain) (hz : z ∈ v.interior) : ‖B z‖ ≤ K :=
    hR.isTameTerm.norm_fderiv_le z _ hz ((hfr z hz).trans_lt hr₁)
  obtain ⟨μ, C₁, Q, hμ, hQ, hQv, hQN, H₁⟩ := H₁ B hBc ⟨K, hBK⟩ hf.isRegularTerm s hs N hN
    (fun z hz q => ⟨fun h => h.elim, fun p hp hzp => ((hBN z hz q).2 p hp hzp).trans
      (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left h0.le hC).trans h2') (norm_nonneg q))⟩)
    (C * (2 * K))
  -- the extended equations
  obtain ⟨κ₁, hκ₁, n₀, HN⟩ := HN Q hQv hQ (μ / C) (by positivity)
  obtain ⟨κ₂, hκ₂, h3, h4, h5⟩ : ∃ κ₂ > 0, 5 * κ₂ ≤ κ₁ ∧ r + 5 * κ₂ < r₁ ∧ κ₂ ≤ κ := by
    have := sub_pos.2 hr₁
    refine ⟨min (κ₁ / 5) (min ((r₁ - r) / 6) κ), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (κ₁ / 5) (min ((r₁ - r) / 6) κ)]
    · linarith [(min_le_right (κ₁ / 5) (min ((r₁ - r) / 6) κ)).trans (min_le_left _ _)]
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K', E, HE⟩ := HE (hR.isTameTerm.mono (le_max_left ε 0)) hq hfr hq0 hκ₂ hr.le h4
    (le_max_right _ _) h0.le hT (fun p hp => ⟨hN p hp, fun z hz => hz.2⟩) hBN hQ hQv
  have hε' : C * max ε 0 ≤ min ε₁ ε₂ := by
    rw [mul_comm, ← le_div_iff₀ hC0]
    exact max_le (hε.trans (min_le_left _ _)) (by positivity)
  have hER := HE R (hR.isTameTerm.mono (le_max_left _ _))
  have hEn (n : ℕ) := HE (R' n) ((hR.isTameTerm_of_nat n).mono (le_max_left _ _))
  -- the error of the given solution
  obtain ⟨k₀, hk₀⟩ := hf.exists_weakJet
  obtain ⟨δ, g, hδ, hg, -, hb⟩ := hR.exists_bound
  set F : ℕ → surface v → ℂ := fun n z => R' n z (fieldJet Y f z) - R z (fieldJet Y f z)
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) (surfaceMetric hY).volume := by
    have h {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (hR : IsTameTerm v Y K ε r₁ R) :
        Continuous fun z : surface v => R z (fieldJet Y f z) :=
      (hR.contMDiffOn.continuousOn.comp (continuousOn_id.prodMk hq.continuousOn) fun z hz =>
        ⟨hz, mem_ball_zero_iff.2 ((hfr z hz).trans_lt hr₁)⟩).comp_continuous
          continuous_subtype_val fun z => z.2
    exact ((h (hR.isTameTerm_of_nat n)).sub (h hR.isTameTerm)).aestronglyMeasurable
  have hFb (n : ℕ) (z : surface v) : ‖F n z‖ ≤ min (δ n) (K * ‖fieldJet Y f z‖ + g z) :=
    ((hb z z.2).2 n _ ((hfr z z.2).trans_lt hr₁)).1
  have hGm : MemLp (fun z : surface v => K * ‖fieldJet Y f z‖ + g z) 2 (surfaceMetric hY).volume :=
    (((memLp_weakJet k₀).ae_eq hk₀).norm.const_mul K).add hg
  have hFL (n : ℕ) : MemLp (F n) 2 (surfaceMetric hY).volume :=
    hGm.mono' (hFm n) (.of_forall fun z => (hFb n z).trans (min_le_right _ _))
  have hlim := GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top hGm
    (.of_forall hFm) (.of_forall fun n => .of_forall fun z => (hFb n z).trans (min_le_right _ _))
    (.of_forall fun z => squeeze_zero_norm (fun n => (hFb n z).trans (min_le_left _ _)) hδ)
  obtain ⟨δ', hδ', H₃⟩ := H₃ (|K'| * (1 + r) + 2 * r + 1) (‖k₀‖ + 1) κ₂ hκ₂
  have hev : ∀ᶠ n in atTop, C₁ * ‖(hFL n).toLp (F n)‖ ≤ min δ' 1 := by
    have h6 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).const_mul C₁
    rw [ENNReal.toReal_zero, mul_zero] at h6
    filter_upwards [h6.eventually_le_const (lt_min hδ' one_pos)] with n hn
    rwa [Lp.norm_toLp]
  filter_upwards [hev, eventually_ge_atTop n₀, hδ.eventually_le_const one_pos] with n hn1 hn2 hn3
  obtain ⟨Z, hZ, HN⟩ := HN n hn2
  obtain ⟨hE1, hE2⟩ := hEn n
  have h6 : ContinuousOn (fun x : v.Domain × ℂ × ℂ × ℂ => E (R' n) x.1 (fieldJet Y f x.1 + x.2) -
      E (R' n) x.1 (fieldJet Y f x.1)) (v.interior ×ˢ univ) := by
    have h7 : ContinuousOn (fun x : v.Domain × ℂ × ℂ × ℂ => fieldJet Y f x.1)
        (v.interior ×ˢ univ) := hq.continuousOn.comp continuousOn_fst fun x hx => hx.1
    have h8 {a : v.Domain × ℂ × ℂ × ℂ → ℂ × ℂ × ℂ} (ha : ContinuousOn a (v.interior ×ˢ univ)) :
        ContinuousOn (fun x => E (R' n) x.1 (a x)) (v.interior ×ˢ univ) :=
      hE1.contMDiffOn.continuousOn.comp (continuousOn_fst.prodMk ha) fun x hx => ⟨hx.1, mem_univ _⟩
    exact (h8 (h7.add continuousOn_snd)).sub (h8 h7)
  have h7 (z : v.Domain) (hz : z ∈ v.interior) (q q' : ℂ × ℂ × ℂ) :
      IsNearTerm v σ l B (fun p => S p (s p)) N Q Z (C * (2 * K)) μ η₁ z
        (E (R' n) z (fieldJet Y f z + q) - E (R' n) z (fieldJet Y f z) -
          (E (R' n) z (fieldJet Y f z + q') - E (R' n) z (fieldJet Y f z))) (q - q') := by
    have h8 := (hE2 z hz).2 (Z := Z) (K₁ := 2 * K) (μ := μ / C)
      (mul_nonneg two_pos.le ((norm_nonneg _).trans (hBK z hz))) (by positivity)
      (fun q hq' q' => hmono ((HN z hz q (hq'.trans_le h3)).2 (R' n z)
        (mem_insert_of_mem _ rfl) q') le_rfl) (fieldJet Y f z + q) (fieldJet Y f z + q')
    rw [add_sub_add_left_eq_sub, mul_div_cancel₀ _ hC0.ne'] at h8
    rw [sub_sub_sub_cancel_right]
    exact ⟨h8.1, fun p hp hzp => (h8.2 p hp hzp).trans
      (mul_le_mul_of_nonneg_right h2' (norm_nonneg _))⟩
  obtain ⟨k, hk, hk'⟩ := H₁ _ Z h6 (fun z _ => by rw [add_zero, sub_self])
    (hZ.trans (ENNReal.ofReal_le_ofReal (div_le_self hμ.le hC))) h7 ((hFL n).toLp (F n)) 0
  obtain ⟨he, hθk⟩ := (hk' k).2 rfl
  rw [abs_zero, add_zero] at hk
  replace hk := hk.trans hn1
  have hkk : ∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
      weakJet hY (k₀ + k) z = fieldJet Y f z + weakJet hY k z := by
    filter_upwards [weakJet_add_ae k₀ k, hk₀] with z h8 h9
    rw [h8, h9]
  have hsol (z : v.Domain) (hz : z ∈ v.interior) :
      (fieldJet Y f z).2.1 + I * (fieldJet Y f z).2.2 = R z (fieldJet Y f z) := by
    rw [← surfaceOperator_zero_eq Y f hz, hf.operator_eq z hz]
  have hself (z : v.Domain) : ‖fieldJet Y f z - fieldJet Y f z‖ ≤ κ₂ := by
    rw [sub_self, norm_zero]
    exact hκ₂.le
  -- the new solution
  obtain ⟨f', hf', hkf'⟩ := H₂ K' (E (R' n)) (hE1.mono_slope (hε'.trans (min_le_left _ _)))
    (k₀ + k) (by
      filter_upwards [hkk, he, (hFL n).coeFn_toLp] with z h8 h9 h10
      have h11 := (hE2 z z.2).1 _ (hself z)
      have h12 : F n z = R' n z (fieldJet Y f z) - R z (fieldJet Y f z) := rfl
      rw [h8, Prod.snd_add, Prod.fst_add, Prod.snd_add]
      linear_combination h9 + h10 + h12 + hsol z z.2 - h11)
  have hRr (z : v.Domain) (hz : z ∈ v.interior) : ‖R z (fieldJet Y f z)‖ ≤ 2 * r := by
    rw [← hsol z hz]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    have := (norm_snd_le _).trans (hfr z hz)
    linarith [norm_fst_le (fieldJet Y f z).2, norm_snd_le (fieldJet Y f z).2]
  have hfull {R'' : v.Domain → ℂ × ℂ × ℂ → ℂ} (h8 : IsFullTerm v Y K' (C * max ε 0) (E R''))
      (h9 : ∀ z ∈ v.interior, ‖E R'' z (fieldJet Y f z)‖ ≤ 2 * r + 1) :
      IsFullTerm v Y (|K'| * (1 + r) + 2 * r + 1) ε₂ (E R'') ∧
        ∀ z ∈ v.interior, ‖E R'' z 0‖ ≤ |K'| * (1 + r) + 2 * r + 1 := by
    have h10 := mul_nonneg (abs_nonneg K') hr.le
    refine ⟨(h8.mono_slope (hε'.trans (min_le_right _ _))).mono (by linarith [le_abs_self K']),
      fun z hz => ?_⟩
    have h11 := h8.norm_sub_le hz 0 (fieldJet Y f z)
    rw [zero_sub, norm_neg] at h11
    have h12 := mul_le_mul (le_abs_self K') (hfr z hz) (norm_nonneg _) (abs_nonneg _)
    linarith [norm_le_norm_add_norm_sub' (E R'' z 0) (E R'' z (fieldJet Y f z)), h9 z hz,
      abs_nonneg K']
  have h8 := hfull hE1 fun z hz => by
    have h9 := ((hb z hz).2 n _ ((hfr z hz).trans_lt hr₁)).1.trans (min_le_left _ _)
    rw [(hE2 z hz).1 _ (hself z)]
    linarith [norm_le_norm_add_norm_sub' (R' n z (fieldJet Y f z)) (R z (fieldJet Y f z)), hRr z hz]
  have h9 := hfull hER.1 fun z hz => by
    rw [(hER.2 z hz).1 _ (hself z)]
    linarith [hRr z hz]
  have h10 : IsTermSolution v Y (E R) f :=
    ⟨hf.contMDiffOn, fun z hz => by rw [hf.operator_eq z hz, (hER.2 z hz).1 _ (hself z)]⟩
  have hclose : ∀ z ∈ v.interior, ‖fieldJet Y f' z - fieldJet Y f z‖ ≤ κ₂ :=
    H₃ ![E (R' n), E R] ![f', f] ![k₀ + k, k₀] (Fin.forall_fin_two.2
      ⟨⟨h8.1, h8.2, hf', (norm_add_le _ _).trans (by linarith [hk.trans (min_le_right _ _)]), hkf'⟩,
        h9.1, h9.2, h10, le_add_of_nonneg_right zero_le_one, hk₀⟩) (by
          simpa using hk.trans (min_le_left _ _))
  refine ⟨f', k₀ + k, ⟨hf'.contMDiffOn, fun z hz => by
    rw [hf'.operator_eq z hz, (hE2 z hz).1 _ (hclose z hz)]⟩, hkf', ?_, fun z hz =>
      (hclose z hz).trans h5⟩
  have h11 : ∫ z : surface v, (θ z * f' z).re ∂(surfaceMetric hY).volume =
      ∫ z : surface v, ((θ z * (weakJet hY k₀ z).1).re + (θ z * (weakJet hY k z).1).re)
        ∂(surfaceMetric hY).volume := by
    refine integral_congr_ae ?_
    filter_upwards [hkf', weakJet_add_ae k₀ k] with z h11 h12
    have h13 : f' z = (weakJet hY k₀ z).1 + (weakJet hY k z).1 :=
      congrArg Prod.fst (h11.symm.trans h12)
    rw [h13, mul_add, add_re]
  rw [h11, integral_add (integrable_mul_weakJet hθ hθs k₀) (integrable_mul_weakJet hθ hθs k), hθk,
    add_zero, ← hf.integral_eq]
  refine integral_congr_ae ?_
  filter_upwards [hk₀] with z h12
  rw [h12]
  rfl

end EmbeddedContact

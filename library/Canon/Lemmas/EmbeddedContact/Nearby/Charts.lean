/-
Charts near a closed orbit for all structures of a sequence.
-/
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Nearby.Clamp
import Canon.Lemmas.EmbeddedContact.Nearby.DiscChart
import Canon.Lemmas.EmbeddedContact.Nearby.OneRotation
import Canon.Lemmas.EmbeddedContact.Nearby.Sequence
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed

/-!
# Charts for all structures of a sequence

Almost complex structures tend to that of a symplectisation, and across a closed orbit there are
holomorphic discs for all of them with bounded second derivatives. Then there are fibred charts of
one size for all structures.

## Main results

* `EmbeddedContact.Flat.IsContactTube.image_mem_nhdsSet`: tubes are neighbourhoods of their axis.
* `EmbeddedContact.Flat.IsContactTube.exists_metricLength_le`: the coordinates have bounded
  derivatives.
* `EmbeddedContact.IsNearSequence.hasCharts`: the charts.
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Function Manifold3 Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {L T ρ : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- **Tubes** are neighbourhoods of their axis. -/
theorem Flat.IsContactTube.image_mem_nhdsSet (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α)
    {κ : ℝ} (hκ : 0 < κ) : Ψ '' {p | ‖p.2‖ < κ} ∈ 𝓝ˢ (range fun t => Ψ (t, 0)) := by
  rw [mem_nhdsSet_iff_forall]
  rintro _ ⟨t, rfl⟩
  have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ < ρ :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (h.norm_axis_lt t)
  rw [← (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (h1.mono fun _ => h.contMDiffAt)
    (h.bijective_modelDeriv hα t)).map_nhds_eq']
  exact image_mem_map (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
    (by simpa using hκ))

/-- **The coordinates** near a closed orbit have bounded derivatives. -/
theorem Flat.IsContactTube.exists_metricLength_le (h : IsContactTube α T ρ Ψ H)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hT : 0 < T) {r : ℝ} (hr : r < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → ∀ w,
      metricLength α J (Ψ p) (tubeDeriv 1 Ψ p w) ≤ C * ‖w‖ := by
  obtain ⟨C₀, -, hχ⟩ := FloerAnalysis.exists_ball_clamp ℂ
  obtain ⟨r', hr', hr'ρ⟩ := exists_between (max_lt hr h.radius_pos)
  obtain ⟨χ, hχc, hχ1, hχρ, -⟩ := hχ ((le_max_right r 0).trans hr'.le) hr'ρ
  let g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, χ p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (hχc.comp contDiff_snd)
  have hΨg : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Ψ ∘ g) :=
    h.contMDiffOn.comp_contMDiff hg.contMDiff fun p => hχρ p.2
  obtain ⟨C, hC, h1⟩ := exists_metricLength_mfderiv_le hα hJ hΨg
    (isCompact_Icc (a := 0) (b := T) |>.prod (isCompact_closedBall (0 : ℂ) r))
  refine ⟨C, hC, fun p hp w => ?_⟩
  set t := toIcoMod hT 0 p.1
  have ht : t ∈ Ico 0 (0 + T) := toIcoMod_mem_Ico hT 0 p.1
  rw [zero_add] at ht
  have hp' : p.1 = t + toIcoDiv hT 0 p.1 * T := by
    have h2 := toIcoMod_add_toIcoDiv_zsmul hT 0 p.1
    rw [zsmul_eq_mul] at h2
    exact h2.symm
  have h4 : tubeDeriv 1 Ψ p w = (w.1, modelDeriv Ψ (t, p.2) w.2) := by
    have h3 := h.modelDeriv_add_mul (t := t) (hp.trans_lt hr) (toIcoDiv hT 0 p.1)
    rw [← hp'] at h3
    rw [tubeDeriv_apply, one_mul, ← h3]
  have h2 : Ψ ∘ g =ᶠ[𝓝 (t, p.2)] Ψ := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (hp.trans_lt ((le_max_left r 0).trans_lt hr'))] with q hq
    exact congrArg Ψ (Prod.ext rfl (hχ1 _ (le_of_lt hq)))
  have h3 := h1 (t, p.2) ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp⟩ w
  rw [h2.self_of_nhds, h2.mfderiv_eq] at h3
  rw [h4, ← (h.eq_iff (t, p.2) p (hp.trans_lt hr) (hp.trans_lt hr)).2 ⟨rfl, _, hp'⟩]
  exact h3

/-- **Charts** for all structures of a sequence. -/
theorem IsNearSequence.hasCharts (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hs : IsNearSequence o α J L α' X') (hΨ : Flat.IsContactTube α T ρ Ψ H)
    (hγ : IsReebOrbit α (fun t => Ψ (t, 0)) T) (hTL : T < L) {B : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    (hB : ContDiff ℝ ∞ B) (hB' : ∀ τ, Flat.IsNondegenerateLoop T fun t => B (τ, t)) {r c : ℝ}
    (hr : 0 < r) {G : ℝ × ℂ → ℝ × ℝ × ℂ} {G' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hG : Flat.HasNormalDiscs (tubeStructure (complexStructure α J) Ψ) T r c G)
    (hG' : ∀ n, Flat.HasNormalDiscs (tubeStructure (X' n) Ψ) T r c (G' n) ∧
      ∀ p, ‖G' n p - G p‖ ≤ δ n)
    (hX : ∀ X ∈ insert (complexStructure α J) (range X'),
      (∀ t a b w, tubeStructure X Ψ (t, 0) (a, b, w) = (-b, a, I * w)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < r → ‖fderiv ℝ (tubeStructure X Ψ) p‖ ≤ c) ∧
      ∃ τ, ∀ t w, (fderiv ℝ (tubeStructure X Ψ) (t, 0) (0, w) (0, 1, 0)).2.2 = B (τ, t) w) :
    HasCharts α J α' X' (range fun t => Ψ (t, 0)) := by
  intro U hU
  have hT := hγ.1
  obtain ⟨V, hV, hCV, hVU⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨r₁, ⟨hr₁, hr₁ρ⟩, hi⟩ := exists_forall_isInvertible_tubeDeriv hα hΨ hT
  obtain ⟨κ, hκV, hκ : 0 < κ⟩ := ((hΨ.eventually_image_subset hT hV fun t => hCV ⟨t, rfl⟩).and
    self_mem_nhdsWithin).exists
  -- the size of the charts
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_between (lt_min hr (lt_min hr₁ hκ))
  rw [lt_min_iff, lt_min_iff] at hr₀'
  obtain ⟨s, hs0, hs'⟩ := exists_between
    (lt_min (half_pos hr₀) (one_div_pos.2 (by positivity : 0 < 4 * (|c| + 1))))
  rw [lt_min_iff] at hs'
  have hs2 : 2 * s ≤ r₀ := by linarith
  have hsr : s < r := by linarith
  have hcs : c * s ≤ 1 / 4 := by
    have h1 := (lt_div_iff₀ (by positivity)).1 hs'.2
    nlinarith [le_abs_self c, abs_nonneg c]
  set ε := s / 2
  have hε : 0 < ε := half_pos hs0
  obtain ⟨C₀, -, hχ⟩ := FloerAnalysis.exists_ball_clamp ℂ
  obtain ⟨χ, hχc, hχ1, hχs, -⟩ := hχ hε.le (half_lt_self hs0)
  let m : ℂ → ℂ := fun z => χ (ε • z)
  have hm : ContDiff ℝ ∞ m := hχc.comp (by fun_prop)
  have hms (z : ℂ) : ‖m z‖ ≤ s := (hχs _).le
  have hm1 (z : ℂ) (hz : ‖z‖ < 1) : m z = ε • z := hχ1 _ (by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le hz.le)
  have hm2 (z : ℂ) (hz : ‖z‖ < 1) : m =ᶠ[𝓝 z] fun z => ε • z := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with z hz
      using hm1 z hz
  obtain ⟨θ, hθ⟩ := Flat.exists_hasRotation hT hB hB'
  obtain ⟨B₁, hB₁⟩ := Flat.exists_norm_fderiv_discStructure_le T c ε (r₀ := r₀) hsr hcs hs2
  obtain ⟨C₁, hC₁, hC₁'⟩ := hΨ.exists_metricLength_le hα hJ hT (hr₀'.2.1.trans hr₁ρ)
  -- the chart for one structure
  have key {X : M → ℝ × Space →L[ℝ] ℝ × Space} (hXX : X ∈ insert (complexStructure α J) (range X'))
      (hXi : IsInvariantStructure X) {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      (hβ : IsReebOrbit β (fun t => Ψ (t, 0)) T) {G : ℝ × ℂ → ℝ × ℝ × ℂ}
      (hG : Flat.HasNormalDiscs (tubeStructure X Ψ) T r c G) :
      IsFibredChart β X 1 (range fun t => Ψ (t, 0)) (Flat.discStructure T ε m (tubeStructure X Ψ) G)
        (Flat.discChart T m Ψ G) ∧
      (HasRotation (Flat.discStructure T ε m (tubeStructure X Ψ) G) θ ∧
        ∀ N, IsNondegenerateTube N (Flat.discStructure T ε m (tubeStructure X Ψ) G)) ∧
      ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → (Flat.discChart T m Ψ G p).2 ∈ U ∧
        ‖fderiv ℝ (Flat.discStructure T ε m (tubeStructure X Ψ) G) p.2‖ ≤ B₁ ∧
        ∀ w, metricLength α J (Flat.discChart T m Ψ G p).2
          (chartDeriv (Flat.discChart T m Ψ G) p w) ≤ C₁ * (2 * max |T| |ε|) * ‖w‖ := by
    obtain ⟨h0, h1, τ, h2⟩ := hX X hXX
    have h3 (t : ℝ) : normalTerm (tubeStructure X Ψ) t = B (τ, t) :=
      ContinuousLinearMap.ext fun w => h2 t w
    have hK := Flat.isLocalTube_tubeStructure hXi hΨ (hr₀'.2.1.trans hr₁ρ)
      (fun p hp => hi p (hp.trans hr₀'.2.1.le)) h0 (C := c) fun p hp => h1 p (hp.trans_lt hr₀'.1)
    have h4 := Flat.isFibredChart_discChart hΨ (hr₀'.2.1.trans hr₁ρ)
      (fun p hp => hi p (hp.trans hr₀'.2.1.le)) hK hG hsr hcs hs2 hε.ne' hm hms hm1
      (fun t v w => by rw [h3, (hB' τ).inner_right]) hβ
    refine ⟨h4, hθ _ h4.toIsTubeStructure ⟨τ, fun t => ?_⟩, fun p hp => ?_⟩
    · rw [Flat.normalTerm_discStructure hK hG hsr hcs hs2 hT.ne' hε.ne' hms hm
        (hm2 0 (by simp)), h3]
    have h5 : ‖(G (T * p.2.1, m p.2.2)).2.2‖ ≤ r₀ :=
      (hG.norm_snd_snd_le hsr hcs (p := (T * p.2.1, m p.2.2)) (hms _)).trans
        ((mul_le_mul_of_nonneg_left (hms _) two_pos.le).trans hs2)
    refine ⟨hVU (hκV ⟨_, h5.trans_lt hr₀'.2.2, rfl⟩), hB₁ _ _ hK hG m hms p.2 (hm2 _ hp),
      fun w => ?_⟩
    rw [Flat.chartDeriv_discChart hG.contDiff (hΨ.contMDiffAt (h5.trans_lt
      (hr₀'.2.1.trans hr₁ρ))) (hm2 _ hp), mul_assoc]
    refine (hC₁' _ h5 _).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    have h6 := ContinuousLinearMap.le_of_opNorm_le _ (hG.norm_discsDeriv_sub_le hsr hcs
      (p := (T * p.2.1, m p.2.2)) (hms _)) (Flat.scale T ε w)
    have h7 := norm_le_norm_add_norm_sub' (discsDeriv G (T * p.2.1, m p.2.2) (Flat.scale T ε w))
      (Flat.scale T ε w)
    have h8 : (discsDeriv G (T * p.2.1, m p.2.2) - .id ℝ (ℝ × ℝ × ℂ)) (Flat.scale T ε w) =
      discsDeriv G (T * p.2.1, m p.2.2) (Flat.scale T ε w) - Flat.scale T ε w := rfl
    rw [h8] at h6
    linarith [Flat.norm_scale_le T ε w, norm_nonneg (Flat.scale T ε w)]
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := key (mem_insert _ _)
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure hγ hG
  have key' (n : ℕ) := key (mem_insert_of_mem _ ⟨n, rfl⟩)
    (hs.isTamedStructure n).toIsInvariantStructure ((hs.isReebOrbit_iff n _ T hTL).2 hγ) (hG' n).1
  refine ⟨θ, _, _, _, _, ⟨h1, h2, h3, fun n => (key' n).1, fun n => (key' n).2.1.1,
    fun n => (key' n).2.1.2, fun p hp => ?_, fun p hp => ⟨(h4 p hp).1, fun n =>
      ((key' n).2.2 p hp).1⟩, fun r' hr' => ?_, max B₁ (C₁ * (2 * max |T| |ε|)), fun n p hp =>
      ⟨((key' n).2.2 p hp).2.1.trans (le_max_left _ _), fun w => (((key' n).2.2 p hp).2.2 w).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w))⟩⟩⟩
  · refine Flat.tendsto_discChart hδ (fun n => (hG' n).2) hG.contDiff.continuous hm.continuous
      (hΨ.contMDiffAt (lt_of_le_of_lt ?_ (hr₀'.2.1.trans hr₁ρ))).continuousAt
    exact (hG.norm_snd_snd_le hsr hcs (p := (T * p.2.1, m p.2.2)) (hms _)).trans
      ((mul_le_mul_of_nonneg_left (hms _) two_pos.le).trans hs2)
  · refine ⟨_, hΨ.image_mem_nhdsSet hα (lt_min (half_pos hs0) (half_pos (mul_pos hε
      (lt_min hr' one_pos)))), .of_forall fun n a x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hy1, hy2⟩ := lt_min_iff.1 (mem_ofPred.1 hy)
    obtain ⟨p, hp, hpx⟩ := Flat.exists_discChart_eq (hG' n).1 hsr hcs hT.ne' hε hm1
      (min_le_right r' 1) (x := y) (by linarith) (by linarith) a
    exact ⟨p, hp.trans_le (min_le_left _ _), hpx⟩

end EmbeddedContact

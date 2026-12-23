/-
The velocity of the limits on either side of a bad time is bounded next to it.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ConcentrationPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingLimit
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ForcingWindow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeResidual
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.OffPointBound
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SlabBound

/-!
# The velocity next to a bad time

Let solutions of bounded energy converge in gauges on either side of a time `m`.  Along a
subsequence their energy concentrates at finitely many points only, away from which the fourth
powers of the velocities are bounded.  So the limit of their squares is square integrable across
`m`, the forcing has little mass on short intervals about `m`, and the weighted estimate of the
limit bounds the velocities of the two limits next to `m`.

## Main results

* `FarTopology.InstantonClosed.IsFrameBochnerFamily.exists_finite_sq_bound`: finitely many points.
* `FarTopology.InstantonClosed.exists_crossing_bound`: the bound on either side.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Fourth powers are bounded away from finitely many points**, along a subsequence. -/
theorem IsFrameBochnerFamily.exists_finite_sq_bound {R C : ℝ} {Φ : ℕ → ℝ → OrientedFrame o}
    (hR : 1 ≤ R) (hC : 0 ≤ C)
    {u p N W : ℕ → ℝ → M → ℝ} {q : ℕ → Fin 3 → ℝ → M → ℝ} {a b E : ℝ} (hab : a < b)
    (hd : ∀ n, IsFrameBochnerFamily e (Φ n) R C (Icc a b) (u n) (p n) (N n) (W n) (q n))
    (hEu : ∀ n, ∫ t in Icc a b, ∫ x, u n t x ∂Manifold.frameVolume e.toFun ≤ E)
    (hEW : ∀ n, ∫ t in Icc a b, ∫ x, W n t x ∂Manifold.frameVolume e.toFun ≤ E) :
    ∃ (φ : ℕ → ℕ) (F : Finset (ℝ × M)), StrictMono φ ∧ ∀ s : Set (ℝ × M), IsCompact s →
      s ⊆ Ioo a b ×ˢ univ → (∀ z ∈ F, z ∉ s) → ∃ Q : ℝ, ∀ᶠ n in atTop,
        ∫ z in s, u (φ n) z.1 z.2 ^ 2 ∂volume.prod (Manifold.frameVolume e.toFun) ≤ Q := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨ε₀, hε₀, hoff⟩ := IsFrameBochnerFamily.exists_eventually_integral_sq_le e hR hC
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n => (hd n).regular.1.continuous
  have hu0 : ∀ n t x, 0 ≤ u n t x := fun n t x => ((hd n).nonneg t x).1
  set μ := fun n => energyMeasure ν (u n)
  obtain ⟨φ, hφ, hfin⟩ :=
    exists_finite_concentrationSet μ (ENNReal.ofReal_pos.2 hε₀).ne'
  set Z := concentrationSet (fun n => μ (φ n)) (ENNReal.ofReal ε₀)
  obtain ⟨hF, -⟩ := hfin (Ioo a b ×ˢ univ) (ENNReal.ofReal E) (isOpen_Ioo.prod isOpen_univ)
    ENNReal.ofReal_ne_top (Eventually.of_forall fun n => by
      rw [energyMeasure_Ioo_prod (huc n) (hu0 n) hab.le MeasurableSet.univ]
      refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (hEu n))
      rw [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]
      simp only [setIntegral_univ])
  refine ⟨φ, hF.toFinset, hφ, fun s hs hsI hsF => ?_⟩
  set O := (Ioo a b ×ˢ (univ : Set M)) \ Z
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_univ).sdiff isClosed_concentrationSet
  have hsO : s ⊆ O := fun z hz => ⟨hsI hz, fun hZ => hsF z (hF.mem_toFinset.2 ⟨hZ, hsI hz⟩) hz⟩
  -- a box about each point
  have hbox : ∀ z ∈ s, ∃ (α β : ℝ) (K : Set M), IsCompact K ∧
      Icc α β ×ˢ K ∈ 𝓝 z ∧ ∃ Q : ℝ, ∀ᶠ n in atTop,
        ∫ t in Icc α β, ∫ x in K, u (φ n) t x ^ 2 ∂ν ≤ Q := by
    intro z hz
    obtain ⟨T, hT, V, hV, hTV⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds (hsO hz))
    obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
    obtain ⟨K, hK, hKcl, hKV⟩ := exists_mem_nhds_isClosed_subset hV
    rw [Real.closedBall_eq_Icc] at hrT
    have hsub : Icc (z.1 - r) (z.1 + r) ×ˢ K ⊆ O := (Set.prod_mono hrT hKV).trans hTV
    have h1 := (hsub (mk_mem_prod (left_mem_Icc.2 (by linarith)) (mem_of_mem_nhds hK))).1.1
    have h2 := (hsub (mk_mem_prod (right_mem_Icc.2 (by linarith)) (mem_of_mem_nhds hK))).1.1
    refine ⟨z.1 - r, z.1 + r, K, hKcl.isCompact, prod_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)) hK, ?_⟩
    refine hoff (S := Icc a b) (fun n => hd (φ n)) h1.1 h2.2 Subset.rfl hKcl.isCompact
      (Eventually.of_forall fun n => hEu (φ n)) (Eventually.of_forall fun n => hEW (φ n))
      fun y hy => ?_
    obtain ⟨N, hN, hev⟩ := notMem_concentrationSet.1 (hsub hy).2
    obtain ⟨T', hT', V', hV', hTV'⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨r', hr', hrT'⟩ := Metric.mem_nhds_iff.1 hT'
    refine ⟨r', hr', interior V', interior_mem_nhds.2 hV', isOpen_interior,
      hev.mono fun n hn => ?_⟩
    have h := (measure_mono ((Set.prod_mono hrT' interior_subset).trans hTV')).trans_lt hn
    rw [Real.ball_eq_Ioo, energyMeasure_Ioo_prod (huc _) (hu0 _) (by linarith)
      isOpen_interior.measurableSet, ENNReal.ofReal_lt_ofReal_iff hε₀] at h
    exact h.le
  choose! α β K hKc hnhds Q hQ using hbox
  obtain ⟨c, hc, hcov⟩ := hs.elim_nhds_subcover (fun z => Icc (α z) (β z) ×ˢ K z) hnhds
  refine ⟨∑ z ∈ c, Q z, ?_⟩
  filter_upwards [(eventually_all_finset c).2 fun z hz => hQ z (hc z hz)] with n hn
  have hcont : Continuous fun z : ℝ × M => u (φ n) z.1 z.2 ^ 2 := (huc _).pow 2
  have hbc : ∀ z ∈ c, IsCompact (Icc (α z) (β z) ×ˢ K z) := fun z hz =>
    isCompact_Icc.prod (hKc z (hc z hz))
  have hint : ∀ z ∈ c, Integrable ((Icc (α z) (β z) ×ˢ K z).indicator
      fun y : ℝ × M => u (φ n) y.1 y.2 ^ 2) (volume.prod ν) := fun z hz =>
    (hcont.continuousOn.integrableOn_compact (hbc z hz)).integrable_indicator
      (hbc z hz).measurableSet
  have h0 : ∀ (z : ℝ × M) y, 0 ≤ (Icc (α z) (β z) ×ˢ K z).indicator
      (fun y : ℝ × M => u (φ n) y.1 y.2 ^ 2) y := fun z y =>
    indicator_nonneg (fun _ _ => sq_nonneg _) y
  calc ∫ y in s, u (φ n) y.1 y.2 ^ 2 ∂volume.prod ν
      ≤ ∫ y in s, ∑ z ∈ c, (Icc (α z) (β z) ×ˢ K z).indicator
          (fun y : ℝ × M => u (φ n) y.1 y.2 ^ 2) y ∂volume.prod ν := by
        refine setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hs)
          (integrable_finsetSum c hint).integrableOn hs.measurableSet fun y hy => ?_
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hy)
        exact (le_of_eq (indicator_of_mem hyz _).symm).trans
          (Finset.single_le_sum (fun z _ => h0 z y) hz)
    _ ≤ ∫ y, ∑ z ∈ c, (Icc (α z) (β z) ×ˢ K z).indicator
          (fun y : ℝ × M => u (φ n) y.1 y.2 ^ 2) y ∂volume.prod ν :=
        setIntegral_le_integral (integrable_finsetSum c hint)
          (ae_of_all _ fun y => Finset.sum_nonneg fun z _ => h0 z y)
    _ ≤ ∑ z ∈ c, Q z := by
        rw [integral_finsetSum c hint]
        refine Finset.sum_le_sum fun z hz => ?_
        rw [integral_indicator (hbc z hz).measurableSet,
          setIntegral_prod _ (hcont.continuousOn.integrableOn_compact (hbc z hz))]
        exact hn z hz

end Family

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

/-- **The velocity is bounded next to a bad time.**  Limits in gauges on either side of a time, of
solutions of bounded energy with velocity bounded on compact sets of other times, have bounded
velocity next to it. -/
theorem exists_crossing_bound {A : ℕ → ℝ → Form M} (hA : ∀ n, IsSmoothPath (A n))
    (hA' : ∀ n t, IsConnection (A n t)) {a m b E : ℝ} (ha : a < m) (hb : m < b)
    (hflow : ∀ n, ∀ t ∈ Icc a b, formVelocity (A n) t = vectorField P π (A n t))
    (hE : ∀ n, ∫ t in Icc a b, l2Inner e (formVelocity (A n) t) (formVelocity (A n) t) ≤ E)
    (hV : ∀ K ⊆ Ioo a b \ {m}, IsCompact K →
      ∃ C, ∀ᶠ n in atTop, ∀ t ∈ K, ∀ i x, ‖formVelocity (A n) t i x‖ ≤ C)
    {g h : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M) (hh : ∀ n, h n ∈ gaugeGroup M)
    {wl wr : ℝ → Form M} (hwl : IsSolutionOn P π wl (Ioo a m))
    (hwr : IsSolutionOn P π wr (Ioo m b)) (hl : ConvergesInGauge e A g wl (Ioo a m))
    (hr : ConvergesInGauge e A h wr (Ioo m b)) :
    ∃ d > 0, ∃ V : ℝ, (∀ t ∈ Ioo (m - d) m, ∀ i x, ‖vectorField P π (wl t) i x‖ ≤ V) ∧
      ∀ t ∈ Ioo m (m + d), ∀ i x, ‖vectorField P π (wr t) i x‖ ≤ V := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := CompactSpace.isFiniteMeasure
  have hn0 : ∀ (b : Form M) x, 0 ≤ velocityDensity b x := fun b x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the families of the squared velocities
  obtain ⟨C, hC, hfam⟩ := exists_isBochnerFamily_velocity P π
  obtain ⟨L, -, hL⟩ := exists_l2_gradientDeriv_le P
  set κ := (L * P.norm π) ^ 2
  have hκ : 0 ≤ κ := sq_nonneg _
  set u := fun n t x => velocityDensity (formVelocity (A n) t) x
  set W := fun n t x => velocityDensity (velocityResidual e (A n) t) x
  have hd : ∀ n, IsBochnerFamily e C (Icc a b) (u n) _ _ (W n) _ := fun n =>
    hfam (hA n) (hA' n) (hflow n)
  have huc : ∀ n, Continuous fun z : ℝ × M => u n z.1 z.2 := fun n =>
    (hd n).regular.1.continuous
  have hWc : ∀ n, Continuous fun z : ℝ × M => W n z.1 z.2 := fun n => (hd n).regular.2.2.2.2
  have hres : ∀ n, ∀ t ∈ Ioo a b,
      velocityResidual e (A n) t = P.gradientDeriv π (A n t) (formVelocity (A n) t) :=
    fun n t ht => velocityResidual_eq_gradientDeriv (hA n) (hA' n) isOpen_Ioo
      (fun s hs => hflow n s (Ioo_subset_Icc_self hs)) ht
  have hsl : ∀ {F : ℝ → M → ℝ}, (Continuous fun z : ℝ × M => F z.1 z.2) →
      Continuous fun t => ∫ x, F t x ∂ν := fun hF => by
    simpa using continuous_setIntegral_slices e hF isCompact_univ
  have hWu : ∀ n, ∀ t ∈ Ioo a b, ∫ x, W n t x ∂ν ≤ κ * ∫ x, u n t x ∂ν := fun n t ht => by
    simp only [W, hres n t ht]
    exact hL π _ _ (hA' n t) (isConnection_formVelocity (hA n) (hA' n) t)
  have hEu : ∀ n, ∫ t in Icc a b, ∫ x, u n t x ∂ν ≤ E := fun n => by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun t _ => ?_) (hE n)
    exact integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun i _ =>
      (real_inner_self_eq_norm_sq _).symm)
  have hE0 : 0 ≤ E :=
    (setIntegral_nonneg measurableSet_Icc fun t _ => integral_nonneg (hn0 _)).trans (hEu 0)
  have hEW : ∀ n, ∫ t in Icc a b, ∫ x, W n t x ∂ν ≤ (κ + 1) * E := fun n => by
    rw [integral_Icc_eq_integral_Ioo]
    refine (setIntegral_mono_on (((hsl (hWc n)).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self) (((hsl (huc n)).const_mul κ).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) measurableSet_Ioo (hWu n)).trans ?_
    rw [← integral_Icc_eq_integral_Ioo, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hEu n) hκ]
  have hEu' : ∀ n, ∫ t in Icc a b, ∫ x, u n t x ∂ν ≤ (κ + 1) * E := fun n =>
    (hEu n).trans (by nlinarith)
  obtain ⟨φ, F, hφ, hsq⟩ :=
    IsFrameBochnerFamily.exists_finite_sq_bound le_rfl hC (ha.trans hb) hd hEu' hEW
  -- one path for both sides
  set w : ℝ → Form M := fun t => if t < m then wl t else wr t
  set U := Ioo a b \ {m}
  have hU : IsOpen U := isOpen_Ioo.sdiff isClosed_singleton
  have hwlE : EqOn w wl (Iio m) := fun t ht => if_pos ht
  have hwrE : EqOn w wr (Ioi m) := fun t ht => if_neg (mem_Ioi.1 ht).not_gt
  have hw : IsSolutionOn P π w U := isSolutionOn_of_locally fun t ht => by
    rcases lt_or_gt_of_ne (fun he : t = m => ht.2 he) with h' | h'
    · exact ⟨Ioo a m, wl, isOpen_Ioo, ⟨ht.1.1, h'⟩, hwl, hwlE.mono fun s hs => hs.2⟩
    · exact ⟨Ioo m b, wr, isOpen_Ioo, ⟨h', ht.1.2⟩, hwr, hwrE.mono fun s hs => hs.1⟩
  have hside : ∀ t ∈ U, ∃ c : ℕ → M → ℍ[ℝ], (∀ n, c n ∈ gaugeGroup M) ∧
      ConvergesInGauge e (fun n => A (φ n)) c w {t} := fun t ht => by
    rcases lt_or_gt_of_ne (fun he : t = m => ht.2 he) with h' | h'
    · exact ⟨_, fun n => hg (φ n), (((hl.congr_limit isOpen_Iio (fun s hs => hs.2) hwlE).comp
        hφ).mono (singleton_subset_iff.2 ⟨ht.1.1, h'⟩))⟩
    · exact ⟨_, fun n => hh (φ n), (((hr.congr_limit isOpen_Ioi (fun s hs => hs.1) hwrE).comp
        hφ).mono (singleton_subset_iff.2 ⟨h', ht.1.2⟩))⟩
  set v := formVelocity w
  have hvc : ∀ t ∈ U, IsConnection (v t) := fun t ht => by
    rw [show v t = vectorField P π (w t) from hw.flow t ht]
    exact isConnection_vectorField P π (hw.isConnection t ht)
  set u₀ := fun t x => velocityDensity (v t) x
  set W₀ := fun t x => velocityDensity (P.gradientDeriv π (w t) (v t)) x
  have hone : ∀ V : Form M, matForm (fun _ => 1) V = V := fun V =>
    funext fun i => funext fun x => by
    simp [matForm, Matrix.one_apply, ite_smul]
  have hzero : ∀ V : Form M, matForm (fun _ => 0) V = 0 := fun V => funext fun i => funext fun x =>
    by simp [matForm]
  have hlim : ∀ t ∈ U, ∀ x, Tendsto (fun n => u (φ n) t x) atTop (𝓝 (u₀ t x)) ∧
      Tendsto (fun n => W (φ n) t x) atTop (𝓝 (W₀ t x)) := fun t ht x => by
    obtain ⟨c, hc, hcv⟩ := hside t ht
    refine ⟨hcv.tendsto_velocityDensity (fun n => hA (φ n)) hc rfl x, ?_⟩
    have h := hcv.tendsto_velocityDensity_residual (fun n => hA (φ n)) (fun n => hA' (φ n)) hc rfl
      (Ts₀ := fun _ _ => 0) (Ts₁ := fun _ _ => 1) (Ts₂ := fun _ _ => 1) (T₀ := fun _ => 0)
      (T₁ := fun _ => 1) (T₂ := fun _ => 1) x (fun _ _ => tendsto_const_nhds)
      (fun _ _ => tendsto_const_nhds) fun _ _ => tendsto_const_nhds
    simp only [hone, hzero, zero_add] at h
    obtain ⟨B, O, hB, hB', hO, htO, hOU, hBw⟩ := hw.exists_model hU ht
    have hev : ∀ᶠ s in 𝓝 t, B s = w s :=
      eventually_of_mem (hO.mem_nhds htO) fun s hs => (hBw s hs).1
    have hBf : ∀ s ∈ O, formVelocity B s = vectorField P π (B s) := fun s hs => by
      rw [(hBw s hs).2, (hBw s hs).1]; exact hw.flow s (hOU hs)
    have h1 := formVelocity_formVelocity_eq_add_residual (e := e) hB t
    rw [velocityResidual_eq_gradientDeriv hB hB' hO hBf htO,
      show formVelocity (formVelocity B) t = formVelocity (formVelocity w) t from
        (eventually_formVelocity_iterate_eq hev 2).self_of_nhds, (hBw t htO).2, (hBw t htO).1] at h1
    rw [h1, add_sub_cancel_left] at h
    exact h
  have hcont : ∀ t ∈ U, ∀ x, ContinuousAt (fun z : ℝ × M => u₀ z.1 z.2) (t, x) := fun t ht x => by
    obtain ⟨B, O, hB, hB', hO, htO, hOU, hBw⟩ := hw.exists_model hU ht
    refine (isSmoothFamily_velocityDensity (isSmoothPath_formVelocity hB)).continuous
      |>.continuousAt.congr ?_
    filter_upwards [(continuous_fst.tendsto (t, x)).eventually (hO.mem_nhds htO)] with z hzO
    simp only [u₀, v, (hBw z.1 hzO).2]
  obtain ⟨J, hJ0, hJ⟩ := exists_norm_gradientDeriv_le P
  have hbdd : ∀ T ⊆ U, IsCompact T → ∃ B : ℝ, ∀ᶠ n in atTop, ∀ t ∈ T, ∀ x, W (φ n) t x ≤ B := by
    intro T hT hTc
    obtain ⟨R, hR⟩ := hV T hT hTc
    refine ⟨3 * (J * P.norm π * (|R| + 1)) ^ 2, (hφ.tendsto_atTop.eventually hR).mono
      fun n hn t ht x => (Finset.sum_le_sum (g := fun _ => (J * P.norm π * (|R| + 1)) ^ 2)
        fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq (by simp)⟩
    rw [hres _ t (hT ht).1]
    exact hJ π _ _ _ (hA' _ t) (isConnection_formVelocity (hA _) (hA' _) t) (by positivity)
      (fun j y => (hn t ht j y).trans (by linarith [le_abs_self R])) i x
  have hwin : ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∫ t in Icc (m - δ) (m + δ),
      ∫ x, max (W (φ n) t x - 0 * (u (φ n) t x + 1)) 0 ∂ν ≤ η := by
    intro η hη
    obtain ⟨a₁, ha₁, ha₁m⟩ := exists_between ha
    obtain ⟨b₁, hmb₁, hb₁⟩ := exists_between hb
    have hI₁ : Icc a₁ b₁ ⊆ Ioo a b := Icc_subset_Ioo ha₁ hb₁
    have hsub : ∀ n, ∫ t in Icc a₁ b₁, ∫ x, u n t x ∂ν ≤ E := fun n =>
      (setIntegral_mono_set (hsl (huc n)).continuousOn.integrableOn_Icc
        (ae_of_all _ fun t => integral_nonneg (hn0 _))
        (hI₁.trans Ioo_subset_Icc_self).eventuallyLE).trans (hEu n)
    obtain ⟨δ, hδ, hδI, hev⟩ := exists_forcing_window_le P π
      (A := fun n => A (φ n)) (v := fun n => formVelocity (A (φ n)))
      (fun n => hA' _) (fun n => isConnection_formVelocity (hA _) (hA' _))
      (fun n i => (isSmoothPath_formVelocity (hA (φ n)) i).continuous)
      (fun n i => continuous_gradientDeriv_velocity P (σ := fun _ => π) continuous_const
        (hA (φ n)) (hA' (φ n)) i)
      (S := Prod.snd '' (F : Set (ℝ × M))) (F.finite_toSet.image _) (a := a₁) (b := b₁)
      (t₀ := m) (E := E) ⟨ha₁m, hmb₁⟩ (Eventually.of_forall fun n => hsub (φ n))
      (fun O hO hFO => by
        obtain ⟨Q, hQ⟩ := hsq (Icc a₁ b₁ ×ˢ Oᶜ) (isCompact_Icc.prod hO.isClosed_compl.isCompact)
          (Set.prod_mono hI₁ (subset_univ _)) fun z hz hz' => hz'.2 (hFO ⟨z, hz, rfl⟩)
        refine ⟨Q, hQ.mono fun n hn => ?_⟩
        rwa [setIntegral_prod (fun z : ℝ × M => u (φ n) z.1 z.2 ^ 2)
          (((huc (φ n)).pow 2).continuousOn.integrableOn_compact
            (isCompact_Icc.prod hO.isClosed_compl.isCompact))] at hn)
      hη
    refine ⟨δ, hδ, hev.mono fun n hn => ?_⟩
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_Icc fun t ht => ?_) hn
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [zero_mul, sub_zero, max_eq_left (hn0 _ _), W, hres _ _ (hI₁ (hδI ht))]
  obtain ⟨K, hK0, hK⟩ := exists_lintegral_forcing_pow_le P π
  obtain ⟨d, hd0, V, hVd⟩ := IsFrameBochnerFamily.exists_bound_next (e := e) (E := (κ + 1) * E)
    (L := 0) le_rfl hC le_rfl hK0 ha hb (fun n => hd (φ n)) (fun n => hEu' (φ n))
    (fun n => hEW (φ n)) hsq (u₀ := u₀) (W₀ := W₀) (fun t x => ⟨hn0 _ _, hn0 _ _⟩) hlim hcont
    hbdd hwin fun t ht k => (hK _ _ (hw.isConnection t ht) (hvc t ht) k).trans (by
      gcongr with x
      exacts [hn0 _ _, le_max_left _ _])
  have hd₁ : 0 < min d (min (m - a) (b - m)) := lt_min hd0 (lt_min (by linarith) (by linarith))
  have hle := min_le_left d (min (m - a) (b - m))
  have hla := (min_le_right d (min (m - a) (b - m))).trans (min_le_left _ _)
  have hlb := (min_le_right d (min (m - a) (b - m))).trans (min_le_right _ _)
  have hbound : ∀ t ∈ U, t ∈ Ioo (m - d) (m + d) → ∀ i x, ‖vectorField P π (w t) i x‖ ≤ √V := by
    intro t htU ht i x
    rw [← hw.flow t htU]
    exact Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun i => ‖v t i x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hVd t ht htU.2 x))
  refine ⟨_, hd₁, √V, fun t ht i x => ?_, fun t ht i x => ?_⟩
  · have h1 := hbound t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.2.ne⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i x
    rwa [hwlE ht.2] at h1
  · have h1 := hbound t ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne'⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ i x
    rwa [hwrE ht.1] at h1

end FarTopology.InstantonClosed

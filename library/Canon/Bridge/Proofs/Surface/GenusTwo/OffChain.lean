/-
The free homotopy class of a curve crossing only the first curve of a full chain, once.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Lemmas.Surface.CrossingLoops
import Canon.Lemmas.Surface.NormalCurve.Reparam
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Surface.Wajnryb.Proofs.ChainsCrossings

/-!
# Curves crossing the first curve of a chain

The complement of a chain of `2 g` curves on a closed surface of genus `g` is simply connected, so
a curve which misses all but the first curve of the chain and crosses that one once is determined
up to free homotopy and direction.

## Main results

* `Canon.IsTransverseChain.exists_sign_loopHomotopic_of_cross_first`.
-/

open Set Function Filter Topology Surface
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {S : ClosedOrientedManifold 2} {g : ℕ} {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}

/-- A crossing in the coordinates of a band: after a choice of direction the loop comes from
below. -/
private theorem exists_crossing_lift {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    {β : ℝ → S.carrier} (hβ : Continuous β) (hβi : ∀ s t, β s = β t → ∃ m : ℤ, t = s + m)
    (h : CrossOnce (he.parallel 0).range (range β)) {u t₀ : ℝ} (hu : β t₀ = e (u, 0)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ L : ℝ → ℝ × ℝ, L 0 = (u, 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt L t ∧ e (L t) = β (t₀ + ε * t)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (L δ).2 ∧ (L (-δ)).2 < 0 := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e (u, 0) := he.isLocalDiffeomorph (u, 0)
  let ψ := hloc.localInverse
  let L : ℝ → ℝ × ℝ := fun t => ψ (β (t₀ + t))
  have hcont : Continuous fun t : ℝ => β (t₀ + t) := hβ.comp (by fun_prop)
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), β (t₀ + t) ∈ ψ.source :=
    hcont.continuousAt.eventually (ψ.open_source.mem_nhds (by
      simp only [add_zero, hu]; exact hloc.localInverse_mem_source))
  have hgood : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt L t ∧ e (L t) = β (t₀ + t) := by
    filter_upwards [hsrc] with t ht
    exact ⟨ContinuousAt.comp (g := ψ)
      (hloc.localInverse.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds ht))
      hcont.continuousAt, hloc.localInverse_right_inv ht⟩
  have hL0 : L 0 = (u, 0) := by
    simp only [L, add_zero, hu]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  -- off the crossing the lift is off the axis
  have h0mem : e (u, 0) ∈ (he.parallel 0).range ∩ range β := ⟨⟨u, rfl⟩, t₀, hu⟩
  have hoff : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → (L t).2 ≠ 0 := by
    filter_upwards [hgood, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht hball hne h2
    obtain ⟨φ, -, hab, -, -⟩ := id h
    have hmem : e (L t) ∈ (he.parallel 0).range ∩ range β :=
      ⟨⟨(L t).1, by rw [← h2]; rfl⟩, t₀ + t, ht.2.symm⟩
    rw [hab, mem_singleton_iff] at hmem h0mem
    obtain ⟨m, hm⟩ := hβi _ _ (hu.trans (h0mem.trans (hmem.symm.trans ht.2)))
    have hm1 : |((m : ℤ) : ℝ)| < 1 := by
      rw [show ((m : ℤ) : ℝ) = t by linarith, ← Real.norm_eq_abs, ← dist_zero_right]
      exact hball
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hm1 : |m| < 1), Int.cast_zero] at hm
    exact hne (by linarith)
  have hrange : range (fun t => β (t₀ + t)) = range β :=
    (show Surjective fun t => t₀ + t from fun x => ⟨x - t₀, by ring⟩).range_comp β
  have hopp := mul_snd_neg_of_crossOnce hcont
    (fun s t hst => (hβi _ _ hst).imp fun m hm => by linarith) (by rwa [hrange])
    (A := (he.parallel 0).range) (by rw [add_zero, hu]; exact ⟨u, rfl⟩) he
    (fun q ⟨x, hx⟩ => (he.injective_mod q (x, 0) hx.symm).1)
    (by simp only [add_zero]; exact hu) hgood.self_of_nhds.1 hL0 (hgood.mono fun t ht => ht.2)
    (eventually_nhdsWithin_iff.2 hoff)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hgood.and hoff)
  have hin : ∀ t ∈ Ioo 0 r, dist t 0 < r := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  obtain ⟨ε, hε, hpos⟩ := exists_eventually_mul_pos (g := fun t => (L t).2) hr
    (fun t ht => (hball (hin t ht)).1.1.snd.continuousWithinAt)
    (fun t ht => (hball (hin t ht)).2 ht.1.ne')
  have hmul : Tendsto (fun t : ℝ => ε * t) (𝓝 0) (𝓝 0) :=
    (continuous_const_mul ε).tendsto' 0 0 (mul_zero ε)
  refine ⟨ε, hε, fun t => L (ε * t), by simp only [mul_zero]; exact hL0,
    (hmul.eventually hgood).mono fun t ht =>
      ⟨ht.1.comp (continuous_const_mul ε).continuousAt, ht.2⟩, ?_⟩
  filter_upwards [hpos, hopp] with δ h1 h2
  rcases hε with rfl | rfl
  · simp only [one_mul] at h1 ⊢
    exact ⟨h1, neg_of_mul_neg_left h2 h1.le⟩
  · simp only [neg_one_mul, neg_neg] at h1 ⊢
    exact ⟨pos_of_mul_neg_left h2 (by linarith), by linarith⟩

variable [ConnectedSpace S.carrier]

/-- **Curves crossing the first curve of a chain once.** On a surface of genus `g` two curves
which cross the first curve of a chain of `2 g` curves once and miss the others are freely
homotopic up to direction. -/
theorem IsTransverseChain.exists_sign_loopHomotopic_of_cross_first
    (hc : IsTransverseChain c (2 * g)) (hg : 1 ≤ g) (hS : homTwoCard S.carrier = 2 ^ (2 * g))
    {β β' : ℝ → S.carrier} (hβ : Continuous β) (hβp : Periodic β 1)
    (hβi : ∀ s t, β s = β t → ∃ m : ℤ, t = s + m) (h : CrossOnce (c 1).range (range β))
    (hoff : ∀ i, 2 ≤ i → i ≤ 2 * g → Disjoint (range β) (c i).range)
    (hβ' : Continuous β') (hβp' : Periodic β' 1)
    (hβi' : ∀ s t, β' s = β' t → ∃ m : ℤ, t = s + m) (h' : CrossOnce (c 1).range (range β'))
    (hoff' : ∀ i, 2 ≤ i → i ≤ 2 * g → Disjoint (range β') (c i).range) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic β fun s => β' (ε * s) := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand S.orientation (c 1)
  have hpar : he.parallel 0 = c 1 := SimpleClosedCurve.ext_toFun (funext hcore)
  obtain ⟨s₀, hs₀, hs₀u⟩ :=
    SimpleClosedCurve.exists_param_of_ncard_eq_one (hc.ncard_inter 1 le_rfl (by omega))
  -- the crossing parameters on the first curve, in one open period
  have hparam : ∀ γ : ℝ → S.carrier, (∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) →
      CrossOnce (c 1).range (range γ) →
      (∀ i, 2 ≤ i → i ≤ 2 * g → Disjoint (range γ) (c i).range) →
      ∃ u ∈ Ioo s₀ (s₀ + 1), ∃ t₀, γ t₀ = e (u, 0) ∧
        ∀ t, γ t ∈ (c 1).range → ∃ m : ℤ, t = t₀ + m := by
    intro γ hγi hγc hd
    obtain ⟨φ, -, hab, -, -⟩ := hγc
    obtain ⟨⟨v, hv⟩, t₀, ht₀⟩ : φ (0, 0) ∈ (c 1).range ∩ range γ := hab ▸ mem_singleton _
    have htu : ∀ t, γ t ∈ (c 1).range → ∃ m : ℤ, t = t₀ + m := fun t ht =>
      hγi t₀ t (ht₀.trans (mem_singleton_iff.1
        ((Set.ext_iff.1 hab (γ t)).1 ⟨ht, mem_range_self t⟩)).symm)
    rw [← ht₀] at hv
    obtain ⟨u, hu, huv⟩ := (c 1).periodic.exists_mem_Ico one_pos v s₀
    refine ⟨u, ⟨hu.1.lt_of_ne fun hus => ?_, hu.2⟩, t₀, by rw [hcore, ← hv]; exact huv, htu⟩
    exact disjoint_left.1 (hd 2 le_rfl (by omega)) ⟨t₀, rfl⟩ (by
      rw [← hv]; exact huv ▸ hus ▸ hs₀)
  obtain ⟨u, hu, t₀, htu, huniq⟩ := hparam β hβi h hoff
  obtain ⟨u', hu', t₀', htu', huniq'⟩ := hparam β' hβi' h' hoff'
  obtain ⟨ε, hε, L, hL0, hLev, hLside⟩ := exists_crossing_lift he hβ hβi (hpar ▸ h) htu
  obtain ⟨ε', hε', L', hL0', hLev', hLside'⟩ := exists_crossing_lift he hβ' hβi' (hpar ▸ h') htu'
  -- a rectangle about the two crossings free of the later curves
  set V : Set S.carrier := (⋃ i ∈ Finset.Icc 2 (2 * g), (c i).range)ᶜ with hV
  have hVo : IsOpen V :=
    ((Finset.Icc 2 (2 * g)).isCompact_biUnion fun i _ => (c i).isCompact_range).isClosed
      |>.isOpen_compl
  obtain ⟨lo, hlo, hlou, hlou'⟩ : ∃ lo, s₀ < lo ∧ lo < u ∧ lo < u' :=
    ⟨(s₀ + min u u') / 2, by linarith [lt_min hu.1 hu'.1], by
      linarith [min_le_left u u', lt_min hu.1 hu'.1], by
      linarith [min_le_right u u', lt_min hu.1 hu'.1]⟩
  obtain ⟨hi, hhi, hhiu, hhiu'⟩ : ∃ hi, hi < s₀ + 1 ∧ u < hi ∧ u' < hi :=
    ⟨(s₀ + 1 + max u u') / 2, by linarith [max_lt hu.2 hu'.2], by
      linarith [le_max_left u u', max_lt hu.2 hu'.2], by
      linarith [le_max_right u u', max_lt hu.2 hu'.2]⟩
  have hsub : Icc lo hi ×ˢ {(0 : ℝ)} ⊆ e ⁻¹' V := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    simp only [hV, mem_preimage, mem_compl_iff, mem_iUnion, Finset.mem_Icc, not_exists]
    rintro i ⟨h2, hi2⟩ hxi
    rw [hcore] at hxi
    rcases h2.eq_or_lt with rfl | h3
    · obtain ⟨m, rfl⟩ := hs₀u x hxi
      have : (0 : ℤ) < m ∧ m < 1 :=
        ⟨by exact_mod_cast (show (0 : ℝ) < m by linarith [hx.1]),
          by exact_mod_cast (show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [hx.2])⟩
      omega
    · exact disjoint_left.1 (hc.disjoint 1 i le_rfl h3 hi2) ⟨x, rfl⟩ hxi
  obtain ⟨η, hη, hηV⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (hVo.preimage he.contMDiff.continuous) hsub
  set K : Set (ℝ × ℝ) := Icc lo hi ×ˢ Ioo (-η) η
  have hKV : ∀ q ∈ K, e q ∈ V := fun q hq => hηV (Metric.mem_thickening_iff.2
    ⟨(q.1, 0), ⟨hq.1, rfl⟩, by
      rw [Prod.dist_eq]
      simpa [Real.dist_eq, abs_lt] using And.intro hq.2.1 hq.2.2⟩)
  set D : Set S.carrier := (chainSupport c (2 * g))ᶜ with hD
  have hKD : ∀ q ∈ K, q.2 ≠ 0 → e q ∈ D := fun q hq hne h => by
    obtain ⟨i, hi1, hi2, hmem⟩ := mem_chainSupport.1 h
    rcases hi1.eq_or_lt with rfl | hi'
    · obtain ⟨v, hv⟩ := hmem
      exact hne (he.injective_mod q (v, 0) ((hcore v).trans hv).symm).1
    · exact hKV q hq (mem_iUnion₂.2 ⟨i, Finset.mem_Icc.2 ⟨hi', hi2⟩, hmem⟩)
  -- one small parameter for both curves
  have hnear : ∀ {v : ℝ} {M : ℝ → ℝ × ℝ} {γ : ℝ → S.carrier}, v ∈ Ioo lo hi → M 0 = (v, 0) →
      (∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt M t ∧ e (M t) = γ t) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-δ) δ, M t ∈ K ∧ ContinuousAt M t ∧ e (M t) = γ t := by
    intro v M γ hv hM0 hM
    have hK : ∀ᶠ t in 𝓝 (0 : ℝ), M t ∈ K := by
      refine (hM.self_of_nhds.1.eventually (?_ : K ∈ 𝓝 (M 0)))
      rw [hM0]
      exact prod_mem_nhds (Icc_mem_nhds hv.1 hv.2) (Ioo_mem_nhds (neg_lt_zero.2 hη) hη)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hK.and hM)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr)] with δ hδ t ht
    exact hball (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1, mem_Iio.1 hδ], by linarith [ht.2, mem_Iio.1 hδ]⟩)
  have hhalf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨δ, ⟨⟨hp, hn⟩, hp', hn'⟩, ⟨hδ2, hδ⟩, hδK, hδK'⟩ :=
    ((hLside.and hLside').and ((hhalf.and eventually_mem_nhdsWithin).and
      ((hnear (γ := fun t => β (t₀ + ε * t)) ⟨hlou, hhiu⟩ hL0 hLev).and
        (hnear (γ := fun t => β' (t₀' + ε' * t)) ⟨hlou', hhiu'⟩ hL0' hLev')))).exists
  rw [mem_Ioi] at hδ
  have hperiod : ∀ {γ : ℝ → S.carrier}, Periodic γ 1 → ∀ {k : ℝ}, k = 1 ∨ k = -1 → ∀ a,
      Periodic (fun t => γ (a + k * t)) 1 := by
    rintro γ hγp k (rfl | rfl) a t
    · simp only [one_mul, ← add_assoc]
      exact hγp _
    · simp only [neg_one_mul, show a + -(t + 1) = a + -t - 1 by ring]
      exact hγp.sub_eq _
  have hrest : ∀ (γ : ℝ → S.carrier) (k a : ℝ), (k = 1 ∨ k = -1) →
      (∀ i, 2 ≤ i → i ≤ 2 * g → Disjoint (range γ) (c i).range) →
      (∀ t, γ t ∈ (c 1).range → ∃ m : ℤ, t = a + m) →
      MapsTo (fun t => γ (a + k * t)) (Icc δ (1 - δ)) D := by
    intro γ k a hk hd hu t ht h
    obtain ⟨i, hi1, hi2, hmem⟩ := mem_chainSupport.1 h
    rcases hi1.eq_or_lt with rfl | hi'
    · obtain ⟨m, hm⟩ := hu _ hmem
      have hkm : k * t = m := by linarith
      rcases hk with rfl | rfl
      · have : (0 : ℤ) < m ∧ m < 1 :=
          ⟨by exact_mod_cast (show (0 : ℝ) < m by linarith [ht.1]),
            by exact_mod_cast (show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith [ht.2])⟩
        omega
      · have : (-1 : ℤ) < m ∧ m < 0 :=
          ⟨by exact_mod_cast (show ((-1 : ℤ) : ℝ) < m by push_cast; linarith [ht.2]),
            by exact_mod_cast (show (m : ℝ) < ((0 : ℤ) : ℝ) by push_cast; linarith [ht.1])⟩
        omega
    · exact disjoint_left.1 (hd i hi' hi2) ⟨_, rfl⟩ hmem
  have key := loopHomotopic_of_crossing (hc.isSimplyConnected_compl hg hS) he.contMDiff.continuous
    ((convex_Icc lo hi).prod (convex_Ioo (-η) η)) hKD
    (β := fun t => β (t₀ + ε * t)) (β' := fun t => β' (t₀' + ε' * t))
    (hβ.comp (by fun_prop)) (hperiod hβp hε t₀)
    (hβ'.comp (by fun_prop)) (hperiod hβp' hε' t₀') hδ (by linarith)
    (fun t ht => (hδK t ht).2.1.continuousWithinAt) (fun t ht => (hδK' t ht).2.1.continuousWithinAt)
    (fun t ht => (hδK t ht).1) (fun t ht => (hδK' t ht).1)
    (fun t ht => (hδK t ht).2.2) (fun t ht => (hδK' t ht).2.2) ⟨hp, hn⟩ ⟨hp', hn'⟩
    (hrest β ε t₀ hε hoff huniq) (hrest β' ε' t₀' hε' hoff' huniq')
  -- undo the shifts and the directions
  have hshift : ∀ {γ : ℝ → S.carrier}, Continuous γ → Periodic γ 1 → ∀ {k : ℝ},
      (k = 1 ∨ k = -1) → ∀ a, LoopHomotopic (fun t => γ (a + k * t)) fun t => γ (k * t) :=
    fun {γ} hγ hγp {k} hk a => ⟨fun p => γ ((1 - p.1) * a + k * p.2), hγ.comp (by fun_prop),
      fun t => by simp, fun t => by simp, fun w t => by
        have := hperiod hγp hk ((1 - w) * a) t
        simpa using this⟩
  have key2 := (((hshift hβ hβp hε t₀).symm.trans key).trans
    (hshift hβ' hβp' hε' t₀')).comp_mul hε
  refine ⟨ε' * ε, by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num, ?_⟩
  have hee : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa only [← mul_assoc, hee, one_mul] using key2

end Canon

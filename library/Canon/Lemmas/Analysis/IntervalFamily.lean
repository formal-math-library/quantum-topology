import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Families of intervals that are locally products

A family of intervals is locally a product with one of them.  Then near a point of this one, and on
each side of the section through the point, the intervals contain everything or nothing: the section
through an end consists of ends.

## Main results

* `exists_eventually_mem_iff`
-/

open Filter Set Topology

variable {E : Type*} {l : Filter E} {J : Set (E × ℝ)} {J₀ : Set ℝ} {θ : E × ℝ → ℝ} {σ : ℝ → E → ℝ}

/-- Above a section of a locally trivial family of intervals there is, near a point, everything or
nothing. -/
theorem exists_eventually_mem_iff_of_lt (h0 : 0 ∈ J₀)
    (hθ0 : Tendsto θ (l ×ˢ 𝓝 0 ⊓ 𝓟 J) (𝓝 0))
    (hθ : ∀ᶠ z in l ×ˢ 𝓝 0, z ∈ J → θ z ∈ J₀ ∧ σ (θ z) z.1 = z.2 ∧
      ContinuousWithinAt (fun t => θ (z.1, t)) {t | (z.1, t) ∈ J} z.2)
    (hσ : ∀ᶠ e in 𝓝 0, e ∈ J₀ → Tendsto (σ e) l (𝓝 e) ∧
      ∀ᶠ c in l, (c, σ e c) ∈ J ∧ θ (c, σ e c) = e)
    (hJ : ∃ O ∈ l ×ˢ 𝓝 0, ∀ c t₁ t₂, (c, t₁) ∈ J ∩ O → (c, t₂) ∈ J ∩ O → ∀ t ∈ Icc t₁ t₂,
      (c, t) ∈ J) :
    ∃ r : Prop, ∀ᶠ z in l ×ˢ 𝓝 0, σ 0 z.1 < z.2 → (z ∈ J ↔ r) := by
  obtain ⟨O, hO, hJ⟩ := hJ
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 (inter_mem hO hθ)
  obtain ⟨ε, hε, hv⟩ := Metric.mem_nhds_iff.1 hv
  rw [Real.ball_zero_eq_Ioo] at hv
  have hB {c t} (hc : c ∈ u) (ht : t ∈ Ioo (-ε) ε) := huv (mk_mem_prod hc (hv ht))
  obtain ⟨hs, hs'⟩ := hσ.self_of_nhds h0
  have hsm {e a b : ℝ} (he : Tendsto (σ e) l (𝓝 e)) (ha : a < e) (hb : e < b) :
      ∀ᶠ c in l, σ e c ∈ Ioo a b := he.eventually (Ioo_mem_nhds ha hb)
  have h0ε := hsm hs (neg_lt_zero.2 hε) hε
  by_cases hr : ∃ᶠ e in 𝓝[>] (0 : ℝ), e ∈ J₀
  · -- the interval goes on above the point
    obtain ⟨e, heJ, he, he0⟩ := (hr.and_eventually
      ((hσ.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hε))).exists
    obtain ⟨het, heJ⟩ := he heJ
    refine ⟨True, ?_⟩
    filter_upwards [((heJ.and hs').and ((hsm het (half_lt_self he0.1) he0.2).and
      (h0ε.and hu))).prod_mk (Iio_mem_nhds (half_pos he0.1))] with z ⟨⟨⟨h1, h2⟩, h3, h4, hc⟩, ht⟩ h
    have h3' : σ e z.1 ∈ Ioo (-ε) ε := ⟨by linarith [h3.1, he0.1], h3.2⟩
    exact iff_true_intro (hJ z.1 _ _ ⟨h2.1, (hB hc h4).1⟩ ⟨h1.1, (hB hc h3').1⟩ _
      ⟨h.le, (ht.trans h3.1).le⟩)
  · -- the interval ends at the point
    have hθ1 : ∀ᶠ z in l ×ˢ 𝓝 0, z ∈ J → 0 < θ z → θ z ∉ J₀ := eventually_inf_principal.1
      (hθ0.eventually (eventually_nhdsWithin_iff.1 (not_frequently.1 hr)))
    refine ⟨False, ?_⟩
    simp only [iff_false]
    by_cases hl : ∃ᶠ e in 𝓝[<] (0 : ℝ), e ∈ J₀
    · obtain ⟨e, heJ, he, he0⟩ := (hl.and_eventually
        ((hσ.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (neg_lt_zero.2 hε)))).exists
      obtain ⟨het, heJ⟩ := he heJ
      filter_upwards [hθ1, ((heJ.and hs').and ((hsm het he0.1 (by linarith [he0.2] : e < e / 2)).and
        ((hsm hs (div_neg_of_neg_of_pos he0.2 two_pos) hε).and hu))).prod_mk
          (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)] with z h1 ⟨⟨⟨h2, h3⟩, h4, h5, hc⟩, ht⟩ h hz
      have hz' := (hB hc ht).2 hz
      have hneg : θ z < 0 := (lt_trichotomy (θ z) 0).resolve_right <| by
        rintro (h0 | h0)
        · exact h.ne (h0 ▸ hz'.2.1)
        · exact h1 hz h0 hz'.1
      have hle : σ e z.1 ≤ σ 0 z.1 := (h4.2.trans h5.1).le
      have hcov : ∀ t ∈ Icc (σ e z.1) z.2, (z.1, t) ∈ J := hJ z.1 _ _
        ⟨h2.1, (hB hc ⟨h4.1, by linarith [h4.2, he0.2]⟩).1⟩ ⟨hz, (hB hc ht).1⟩
      have hcov' : ∀ t ∈ Icc (σ e z.1) z.2, σ (θ (z.1, t)) z.1 = t ∧
          ContinuousWithinAt (fun t => θ (z.1, t)) {t | (z.1, t) ∈ J} t := fun t h' =>
        ((hB hc ⟨h4.1.trans_le h'.1, h'.2.trans_lt ht.2⟩).2 (hcov t h')).2
      have hcont : ContinuousOn (fun t => θ (z.1, t)) (Icc (σ e z.1) z.2) :=
        fun t h' => (hcov' t h').2.mono hcov
      -- two points with the same value, below and above the section
      obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_Icc hle (hcont.mono (Icc_subset_Icc_right h.le))
        (show max e (θ z) ∈ Icc (θ _) (θ _) by
          rw [h2.2, h3.2]
          exact ⟨le_max_left _ _, max_le he0.2.le hneg.le⟩)
      obtain ⟨t₂, ht₂, e₂⟩ := intermediate_value_Icc' h.le (hcont.mono (Icc_subset_Icc_left hle))
        (show max e (θ z) ∈ Icc (θ _) (θ _) by
          rw [h3.2]
          exact ⟨le_max_right _ _, max_le he0.2.le hneg.le⟩)
      have h12 : t₁ = t₂ := by
        rw [← (hcov' t₁ ⟨ht₁.1, ht₁.2.trans h.le⟩).1, ← (hcov' t₂ ⟨hle.trans ht₂.1, ht₂.2⟩).1]
        exact congrArg (σ · z.1) (e₁.trans e₂.symm)
      have h1s : t₁ = σ 0 z.1 := le_antisymm ht₁.2 (h12 ▸ ht₂.1)
      rw [h1s] at e₁
      exact (max_lt he0.2 hneg).ne (e₁.symm.trans h3.2)
    · have hθ2 : ∀ᶠ z in l ×ˢ 𝓝 0, z ∈ J → θ z < 0 → θ z ∉ J₀ := eventually_inf_principal.1
        (hθ0.eventually (eventually_nhdsWithin_iff.1 (not_frequently.1 hl)))
      filter_upwards [hθ, hθ1, hθ2] with z h h1 h2 hlt hz
      rcases lt_trichotomy (θ z) 0 with h0 | h0 | h0
      · exact h2 hz h0 (h hz).1
      · exact hlt.ne (h0 ▸ (h hz).2.1)
      · exact h1 hz h0 (h hz).1

/-- **The edges of a locally trivial family of intervals are sections**: near a point, and on each
side of the section through the point, there is everything or nothing. -/
theorem exists_eventually_mem_iff (h0 : 0 ∈ J₀) (hθ0 : Tendsto θ (l ×ˢ 𝓝 0 ⊓ 𝓟 J) (𝓝 0))
    (hθ : ∀ᶠ z in l ×ˢ 𝓝 0, z ∈ J → θ z ∈ J₀ ∧ σ (θ z) z.1 = z.2 ∧
      ContinuousWithinAt (fun t => θ (z.1, t)) {t | (z.1, t) ∈ J} z.2)
    (hσ : ∀ᶠ e in 𝓝 0, e ∈ J₀ → Tendsto (σ e) l (𝓝 e) ∧
      ∀ᶠ c in l, (c, σ e c) ∈ J ∧ θ (c, σ e c) = e)
    (hJ : ∃ O ∈ l ×ˢ 𝓝 0, ∀ c t₁ t₂, (c, t₁) ∈ J ∩ O → (c, t₂) ∈ J ∩ O → ∀ t ∈ Icc t₁ t₂,
      (c, t) ∈ J) :
    ∃ r r' : Prop, ∀ᶠ z in l ×ˢ 𝓝 0,
      (σ 0 z.1 < z.2 → (z ∈ J ↔ r)) ∧ (z.2 < σ 0 z.1 → (z ∈ J ↔ r')) := by
  obtain ⟨r, hr⟩ := exists_eventually_mem_iff_of_lt h0 hθ0 hθ hσ hJ
  have n₀ : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  have n : Tendsto (fun z : E × ℝ => (z.1, -z.2)) (l ×ˢ 𝓝 0) (l ×ˢ 𝓝 0) :=
    tendsto_fst.prodMk (n₀.comp tendsto_snd)
  obtain ⟨O, hO, hJ⟩ := hJ
  have H := exists_eventually_mem_iff_of_lt (l := l) (J := {z | (z.1, -z.2) ∈ J})
    (J₀ := Neg.neg ⁻¹' J₀) (θ := fun z => -θ (z.1, -z.2)) (σ := fun e c => -σ (-e) c)
    (by simpa using h0) ?_ ?_ ?_ ⟨_, n hO, fun c t₁ t₂ h₁ h₂ t ht =>
      hJ c _ _ h₂ h₁ _ ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩⟩
  · obtain ⟨r', hr'⟩ := H
    exact ⟨r, r', hr.and (by simpa using n.eventually hr')⟩
  · have hp := tendsto_principal_principal.2 fun (z : E × ℝ) (h : (z.1, -z.2) ∈ J) => h
    have h := (hθ0.comp (n.inf hp)).neg
    rwa [neg_zero] at h
  · filter_upwards [n.eventually hθ] with z hz hzJ
    obtain ⟨h1, h2, h3⟩ := hz hzJ
    refine ⟨by simpa using h1, by simpa using congrArg Neg.neg h2, ?_⟩
    exact (ContinuousWithinAt.comp (f := Neg.neg) (x := z.2) (s := {t | (z.1, -t) ∈ J}) h3
      continuous_neg.continuousWithinAt fun _ h => h).neg
  · filter_upwards [n₀.eventually hσ] with e he heJ
    obtain ⟨h1, h2⟩ := he heJ
    refine ⟨by simpa using h1.neg, h2.mono fun c hc => ?_⟩
    simpa [neg_eq_iff_eq_neg] using hc

/-- **The edges of a locally trivial family of arcs are sections.**  The arcs are the fibres over
`S` of the map `p` on the set `R`, and `k` parametrises them by the height `t`. -/
theorem exists_eventually_mem_iff_of_arcs {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    {R : Set Y} {S O : Set B} {x : Y} {p : Y → B} {t : Y → ℝ} {k : B × ℝ → Y} {τ : Y → Y}
    {σ : Y → B → Y} (hx : x ∈ R) (hxS : p x ∈ S) (hxt : t x = 0)
    (ht : ∀ᶠ y in 𝓝 x, ContinuousAt t y)
    (hk : Tendsto k (𝓝[S] (p x) ×ˢ 𝓝 0) (𝓝 x))
    (hkc : ∀ᶠ z in 𝓝[S] (p x) ×ˢ 𝓝 0, ContinuousAt (fun t => k (z.1, t)) z.2)
    (hk1 : ∀ᶠ y in 𝓝[R] x, k (p y, t y) = y)
    (hk2 : ∀ᶠ z in 𝓝[S] (p x) ×ˢ 𝓝 0, k z ∈ R → p (k z) = z.1 ∧ t (k z) = z.2)
    (hO : O ∈ 𝓝[S] (p x)) (hτc : ContinuousOn τ {y ∈ R | p y ∈ O})
    (hτ : ∀ y ∈ R, p y ∈ O → τ y ∈ R ∧ p (τ y) = p x ∧ σ (τ y) (p y) = y)
    (hσ : ∀ e ∈ R, p e = p x → σ e (p x) = e ∧ ContinuousWithinAt (σ e) S (p x) ∧
      ∀ c ∈ O, σ e c ∈ R ∧ p (σ e c) = c ∧ τ (σ e c) = e)
    (hR : ∃ O ∈ 𝓝[S] (p x) ×ˢ 𝓝 0, ∀ c t₁ t₂, (c, t₁) ∈ k ⁻¹' R ∩ O → (c, t₂) ∈ k ⁻¹' R ∩ O →
      ∀ t ∈ Icc t₁ t₂, (c, t) ∈ k ⁻¹' R) :
    ∃ r r' : Prop, ∀ᶠ z in 𝓝[S] (p x) ×ˢ 𝓝 0,
      (t (σ x z.1) < z.2 → (k z ∈ R ↔ r)) ∧ (z.2 < t (σ x z.1) → (k z ∈ R ↔ r')) := by
  have hk0 : k (p x, 0) = x := hxt ▸ hk1.self_of_nhdsWithin hx
  have hOx : p x ∈ O := mem_of_mem_nhdsWithin hxS hO
  have hτx : τ x = x := by
    have := (hσ x hx rfl).2.2 _ hOx
    rw [(hσ x hx rfl).1] at this
    exact this.2.2
  have hkR : Tendsto k (𝓝[S] (p x) ×ˢ 𝓝 0 ⊓ 𝓟 (k ⁻¹' R)) (𝓝[{y ∈ R | p y ∈ O}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hk.mono_left inf_le_left, eventually_inf_principal.2 ?_⟩
    filter_upwards [hk2, Eventually.prod_inl hO _] with z hz hzO hzR
    exact ⟨hzR, (hz hzR).1.symm ▸ hzO⟩
  have hτR : Tendsto (fun z => τ (k z)) (𝓝[S] (p x) ×ˢ 𝓝 0 ⊓ 𝓟 (k ⁻¹' R)) (𝓝[R] x) := by
    have h := (hτc x ⟨hx, hOx⟩).tendsto.comp hkR
    rw [hτx] at h
    exact tendsto_nhdsWithin_iff.2 ⟨h, (tendsto_nhdsWithin_iff.1 hkR).2.mono fun z hz =>
      (hτ _ hz.1 hz.2).1⟩
  have hpx : Tendsto (fun e : ℝ => (p x, e)) (𝓝 0) (𝓝[S] (p x) ×ˢ 𝓝 0) :=
    (tendsto_const_pure.mono_right (pure_le_nhdsWithin hxS)).prodMk tendsto_id
  have H := exists_eventually_mem_iff (l := 𝓝[S] (p x)) (J := k ⁻¹' R)
    (J₀ := {e | k (p x, e) ∈ R}) (θ := fun z => t (τ (k z))) (σ := fun e c => t (σ (k (p x, e)) c))
    (by simpa [hk0] using hx) ?_ ?_ ?_ hR
  · simpa only [hk0, mem_preimage] using H
  · have h := ht.self_of_nhds.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hτR)
    rwa [hxt] at h
  · obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 (inter_mem hk2 (Eventually.prod_inl hO _))
    filter_upwards [eventually_inf_principal.1 (hτR.eventually (hk1.and (nhdsWithin_le_nhds ht))),
      hk2, Eventually.prod_inl hO _, hkc, Eventually.prod_mk hu (eventually_eventually_nhds.2 hv)]
      with z h1 h2 hzO hzc huv' hzR
    obtain ⟨h2, h3⟩ := h2 hzR
    obtain ⟨h4, h5, h6⟩ := hτ _ hzR (h2.symm ▸ hzO)
    have h7 : k (p x, t (τ (k z))) = τ (k z) := h5 ▸ (h1 hzR).1
    refine ⟨h7.symm ▸ h4, ?_, ?_⟩
    · rw [h7, ← h2, h6, h3]
    · refine ContinuousAt.comp_continuousWithinAt (f := fun t => τ (k (z.1, t))) (x := z.2)
        (h1 hzR).2 ((hτc _ ⟨hzR, h2.symm ▸ hzO⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hzc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds huv'.2] with t' h h'
      have h8 := huv (mk_mem_prod huv'.1 h')
      exact ⟨h, (h8.1 h).1.symm ▸ h8.2⟩
  · have hk11 := hpx.eventually (eventually_inf_principal.1 (hkR.eventually
      ((eventually_eventually_nhdsWithin.2 hk1).filter_mono (nhdsWithin_mono x fun _ h => h.1))))
    filter_upwards [hpx.eventually hk2, hk11, hpx.eventually (hk.eventually ht)]
      with e he he' hte heR
    obtain ⟨h1, h2⟩ := he heR
    obtain ⟨h3, h4, h5⟩ := hσ _ heR h1
    have h4 : Tendsto (σ (k (p x, e))) (𝓝[S] (p x)) (𝓝[R] (k (p x, e))) :=
      tendsto_nhdsWithin_iff.2 ⟨h4.tendsto.trans_eq (congrArg 𝓝 h3),
        mem_of_superset hO fun c hc => (h5 c hc).1⟩
    have h9 := hte.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin h4)
    rw [h2] at h9
    refine ⟨h9, ?_⟩
    filter_upwards [h4.eventually (he' heR), hO] with c hc hcO
    obtain ⟨h6, h7, h8⟩ := h5 c hcO
    rw [h7] at hc
    exact ⟨mem_preimage.2 (hc.symm ▸ h6), by rw [hc, h8, h2]⟩

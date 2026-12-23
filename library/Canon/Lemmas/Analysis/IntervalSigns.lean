import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signs of families of functions on intervals

If a continuous family of functions on intervals vanishes on a section, and above and below it
everywhere or nowhere, its sign depends only on the side of the section.

## Main results

* `eq_zero_of_hasDerivAt_ne_zero`
* `exists_sign_eq_of_section`
-/

open Filter Set Topology

/-- A function on an interval that vanishes at the ends, and whose derivative vanishes only where
the function does, is zero. -/
theorem eq_zero_of_hasDerivAt_ne_zero {h : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn h (Icc a b))
    (ha : h a = 0) (hb : h b = 0) (hd : ∀ t ∈ Ioo a b, h t ≠ 0 → ∃ d ≠ 0, HasDerivAt h d t) {t : ℝ}
    (ht : t ∈ Icc a b) : h t = 0 := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ (hc.pow 2)
  by_cases h0 : h s = 0
  · have h1 : h t ^ 2 ≤ h s ^ 2 := hmax ht
    rw [h0, zero_pow two_ne_zero] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  have hs' : s ∈ Ioo a b := ⟨hs.1.lt_of_ne fun h => h0 (h ▸ ha), hs.2.lt_of_ne fun h => h0 (h ▸ hb)⟩
  obtain ⟨d, hd0, hd⟩ := hd s hs' h0
  have h1 := (hmax.isLocalMax (Icc_mem_nhds hs'.1 hs'.2)).hasDerivAt_eq_zero (hd.pow 2)
  simp [h0, hd0] at h1

/-- A continuous function on an interval without zeros has one sign. -/
theorem sign_eq_of_ne_zero {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (h0 : ∀ t ∈ Icc a b, h t ≠ 0) : SignType.sign (h a) = SignType.sign (h b) := by
  rcases lt_or_gt_of_ne (h0 a (left_mem_Icc.2 hab)) with ha | ha <;>
    rcases lt_or_gt_of_ne (h0 b (right_mem_Icc.2 hab)) with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨t, ht, h1⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
    exact (h0 t ht h1).elim
  · obtain ⟨t, ht, h1⟩ := intermediate_value_Icc' hab hc ⟨hb.le, ha.le⟩
    exact (h0 t ht h1).elim
  · rw [sign_pos ha, sign_pos hb]

variable {E : Type*} {l : Filter E} {e₀ : E} {m : Set ℝ} {h : E × ℝ → ℝ} {σ : E → ℝ}

/-- A continuous family of functions on intervals that has no zeros above a section has one sign
there. -/
theorem exists_sign_eq_of_lt (he : pure e₀ ≤ l) (hm : m.OrdConnected) (hσ0 : σ e₀ = 0)
    (hσm : m = univ ∨ ∀ᶠ e in l, σ e = 0)
    (h0 : ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → σ z.1 < z.2 → h z ≠ 0)
    (hc : ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → ContinuousWithinAt (fun t => h (z.1, t)) m z.2)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ m → Tendsto (fun e => h (e, t)) l (𝓝 (h (e₀, t)))) :
    ∃ ε : SignType, ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → σ z.1 < z.2 → SignType.sign (h z) = ε := by
  by_cases hm0 : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ m
  · obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 (inter_mem h0 hc)
    obtain ⟨δ, hδ, hv⟩ := Metric.mem_nhds_iff.1 (inter_mem hv hl)
    rw [Real.ball_zero_eq_Ioo] at hv
    obtain ⟨t₁, ht₁m, ht₁⟩ := (hm0.and_eventually (Ioo_mem_nhdsGT hδ)).exists
    have ht₁' : t₁ ∈ Ioo (-δ) δ := ⟨by linarith [ht₁.1], ht₁.2⟩
    have hH : h (e₀, t₁) ≠ 0 := (huv (mk_mem_prod (he hu) (hv ht₁').1)).1 ht₁m (hσ0 ▸ ht₁.1)
    refine ⟨SignType.sign (h (e₀, t₁)), ?_⟩
    have h1 : ∀ᶠ e in l, SignType.sign (h (e, t₁)) = SignType.sign (h (e₀, t₁)) :=
      ((continuousAt_sign_of_ne_zero hH).tendsto.comp ((hv ht₁').2 ht₁m)).eventually_mem
        ((isOpen_discrete {_}).mem_nhds rfl)
    filter_upwards [(h1.and hu).prod_mk (Ioo_mem_nhds (neg_lt_zero.2 hδ) ht₁.1)]
      with z ⟨⟨h2, h3⟩, h4⟩ hzm hz
    rw [← h2]
    have h5 : ∀ t ∈ Icc z.2 t₁, t ∈ m ∧ _ := fun t ht =>
      ⟨hm.out hzm ht₁m ht, huv (mk_mem_prod h3 (hv ⟨h4.1.trans_le ht.1, ht.2.trans_lt ht₁.2⟩).1)⟩
    exact sign_eq_of_ne_zero (h := fun t => h (z.1, t)) h4.2.le
      (fun t ht => ((h5 t ht).2.2 (h5 t ht).1).mono fun s hs => (h5 s hs).1)
        fun t ht => (h5 t ht).2.1 (h5 t ht).1 (hz.trans_le ht.1)
  · rw [not_frequently, eventually_nhdsWithin_iff] at hm0
    have hσ := hσm.resolve_left fun hm => by
      obtain ⟨t, h1, h2⟩ := (((eventually_nhdsWithin_iff (s := Ioi (0 : ℝ))).2 hm0).and
        self_mem_nhdsWithin).exists
      exact h1 (hm ▸ mem_univ t)
    refine ⟨0, ?_⟩
    filter_upwards [hσ.prod_mk hm0] with z ⟨h1, h2⟩ hzm hz
    exact (h2 (h1 ▸ hz) hzm).elim

/-- **The sign of a family of functions on intervals** that vanish on a section, and above and below
it everywhere or nowhere, depends only on the side of the section. -/
theorem exists_sign_eq_of_section (he : pure e₀ ≤ l) (hm : m.OrdConnected) (hσ0 : σ e₀ = 0)
    (hσm : m = univ ∨ ∀ᶠ e in l, σ e = 0) {r r' : Prop}
    (h0 : ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → (σ z.1 < z.2 → (h z = 0 ↔ r)) ∧
      (z.2 < σ z.1 → (h z = 0 ↔ r')) ∧ (z.2 = σ z.1 → h z = 0))
    (hc : ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → ContinuousWithinAt (fun t => h (z.1, t)) m z.2)
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ m → Tendsto (fun e => h (e, t)) l (𝓝 (h (e₀, t)))) :
    ∃ p : SignType → SignType, ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m →
      SignType.sign (h z) = p (SignType.sign (z.2 - σ z.1)) := by
  have h1 : ∃ ε : SignType, ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → σ z.1 < z.2 → SignType.sign (h z) = ε := by
    by_cases hr : r
    · exact ⟨0, h0.mono fun z hz hzm hlt => sign_eq_zero_iff.2 (((hz hzm).1 hlt).2 hr)⟩
    · exact exists_sign_eq_of_lt he hm hσ0 hσm (h0.mono fun z hz hzm hlt h =>
        hr (((hz hzm).1 hlt).1 h)) hc hl
  have n₀ : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := continuous_neg.tendsto' 0 0 neg_zero
  have n : Tendsto (fun z : E × ℝ => (z.1, -z.2)) (l ×ˢ 𝓝 0) (l ×ˢ 𝓝 0) :=
    tendsto_fst.prodMk (n₀.comp tendsto_snd)
  have h2 : ∃ ε : SignType, ∀ᶠ z in l ×ˢ 𝓝 0, z.2 ∈ m → z.2 < σ z.1 → SignType.sign (h z) = ε := by
    by_cases hr : r'
    · exact ⟨0, h0.mono fun z hz hzm hlt => sign_eq_zero_iff.2 (((hz hzm).2.1 hlt).2 hr)⟩
    · obtain ⟨ε, hε⟩ := exists_sign_eq_of_lt (m := Neg.neg ⁻¹' m) (h := fun z => h (z.1, -z.2))
        (σ := fun e => -σ e) he (hm.preimage_anti fun _ _ => neg_le_neg) (by simp [hσ0])
        (hσm.imp (fun h => by rw [h, preimage_univ]) fun h => h.mono fun e he => by simp [he])
        ((n.eventually h0).mono fun z hz hzm hlt h => hr (((hz hzm).2.1 (neg_lt.1 hlt)).1 h))
        ((n.eventually hc).mono fun z hz hzm => ContinuousWithinAt.comp (f := Neg.neg) (x := z.2)
          (hz hzm) continuous_neg.continuousWithinAt fun _ h => h)
        ((n₀.eventually hl).mono fun t ht htm => ht htm)
      exact ⟨ε, (n.eventually hε).mono fun z hz hzm hlt => by simpa using hz (by simpa) (by simpa)⟩
  obtain ⟨ε, hε⟩ := h1
  obtain ⟨ε', hε'⟩ := h2
  refine ⟨fun a => if a = 1 then ε else if a = -1 then ε' else 0, ?_⟩
  filter_upwards [hε, hε', h0] with z h1 h2 h3 hzm
  rcases lt_trichotomy (σ z.1) z.2 with hlt | heq | hgt
  · rw [h1 hzm hlt, sign_pos (sub_pos.2 hlt), if_pos rfl]
  · rw [(h3 hzm).2.2 heq.symm, heq, sub_self, sign_zero, if_neg (by decide), if_neg (by decide)]
  · rw [h2 hzm hgt, sign_neg (sub_neg.2 hgt), if_neg (by decide), if_pos rfl]

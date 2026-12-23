import Canon.Other.Proofs.Lemmas.Topology.CollarUniqueness

/-!
# Straightening a bicollar over a compact part of its middle

An open embedding of `X × ℝ` in itself that is `ι × 0` on the middle and meets the middle there
alone becomes `ι` times a sign over any compact part of `X` after a homeomorphism with compact
support that fixes the middle. The space `X` need not be compact: the push across the middle is
damped by a function with compact support.

## Main results

* `Manifold3.SeifertIsotopy.exists_homeomorph_straighten_middle`
-/

noncomputable section

open Set Function Topology

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- One side of a bicollar is straightened over a compact part of the middle, fixing the other
side. -/
theorem exists_homeomorph_straighten_side {ι : X → X} (hι : IsOpenEmbedding ι)
    {w : X × ℝ → X × ℝ} (hw : IsOpenEmbedding w) (h0 : ∀ x, w (x, 0) = (ι x, 0))
    (hpos : ∀ x t, 0 < t → 0 < (w (x, t)).2) (hneg : ∀ x t, t < 0 → (w (x, t)).2 < 0)
    {χ : X → ℝ} (hχ : Continuous χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {C : Set X}
    (hC : IsCompact C) (hχC : ∀ x ∉ C, χ x = 0) :
    ∃ J : X × ℝ ≃ₜ X × ℝ, (∃ K : Set (X × ℝ), IsCompact K ∧ ∀ z ∉ K, J z = z) ∧
      (∀ z, z.2 ≤ 0 → J z = z) ∧
      ∀ x t, χ x = 1 → 0 ≤ t → t ≤ 1 / 3 → J (w (x, t)) = (ι x, t) := by
  let j : X × ℝ → X × ℝ := Prod.map ι id
  have hj : IsOpenEmbedding j := hι.prodMap IsOpenEmbedding.id
  let g : X × ℝ → X × ℝ := fun z => if z.2 ≤ 0 then j z else w z
  have hgn : ∀ z : X × ℝ, z.2 ≤ 0 → g z = j z := fun z hz => if_pos hz
  have hgp : ∀ z : X × ℝ, 0 < z.2 → g z = w z := fun z hz => if_neg hz.not_ge
  have hg0 : ∀ x, w (x, 0) = j (x, 0) := h0
  have hgc : Continuous g := Continuous.if_le hj.continuous hw.continuous continuous_snd
    continuous_const fun z hz => by rw [show z = (z.1, (0 : ℝ)) from Prod.ext rfl hz, hg0]
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap hgc (fun a b h => ?_) fun U hU => ?_
    · rcases le_or_gt a.2 0 with ha | ha <;> rcases le_or_gt b.2 0 with hb | hb
      · rw [hgn a ha, hgn b hb] at h
        exact hj.injective h
      · rw [hgn a ha, hgp b hb] at h
        exact absurd (hpos b.1 b.2 hb) (h ▸ ha.not_gt)
      · rw [hgp a ha, hgn b hb] at h
        exact absurd (hpos a.1 a.2 ha) (h ▸ hb.not_gt)
      · rw [hgp a ha, hgp b hb] at h
        exact hw.injective h
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.2 0 with hz2 | hz2 | hz2
    · refine Filter.mem_of_superset ((hj.isOpenMap _
        (hU.inter (isOpen_lt continuous_snd continuous_const))).mem_nhds
          (show g z ∈ j '' (U ∩ {q : X × ℝ | q.2 < 0}) from
            ⟨z, ⟨hz, hz2⟩, (hgn z hz2.le).symm⟩)) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, hgn r (le_of_lt hr.2)⟩
    · have hzw : w z = g z := by
        rw [hgn z hz2.le, show z = (z.1, (0 : ℝ)) from Prod.ext rfl hz2, hg0]
      refine Filter.mem_of_superset (((hj.isOpenMap _ hU).inter (hw.isOpenMap _ hU)).mem_nhds
        ⟨⟨z, hz, (hgn z hz2.le).symm⟩, ⟨z, hz, hzw⟩⟩) fun q ⟨⟨a, ha, hja⟩, r, hr, hrq⟩ => ?_
      rcases le_or_gt q.2 0 with hq | hq
      · refine ⟨a, ha, (hgn a ?_).trans hja⟩
        exact (show (j a).2 ≤ 0 from (congrArg Prod.snd hja).le.trans hq)
      · refine ⟨r, hr, (hgp r ?_).trans hrq⟩
        rcases lt_trichotomy r.2 0 with h | h | h
        · linarith [hrq ▸ hneg r.1 r.2 h]
        · rw [show r = (r.1, (0 : ℝ)) from Prod.ext rfl h, h0] at hrq
          simp [← hrq] at hq
        · exact h
    · refine Filter.mem_of_superset ((hw.isOpenMap _
        (hU.inter (isOpen_lt continuous_const continuous_snd))).mem_nhds
          (show g z ∈ w '' (U ∩ {q : X × ℝ | 0 < q.2}) from
            ⟨z, ⟨hz, hz2⟩, (hgp z hz2).symm⟩)) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr.1, hgp r hr.2⟩
  -- a push that carries `[0, 1/3]` below the middle where the cutoff is one
  let β : ℝ → ℝ := fun t => max 0 (1 - |t|)
  let p : ℝ → ℝ → ℝ := fun c t => t - c / 2 * β t
  have hlip : ∀ a b, β b - β a ≤ |b - a| := fun a b => by
    have h1 : |β b - β a| ≤ |(1 - |b|) - (1 - |a|)| :=
      (abs_max_sub_max_le_max _ _ _ _).trans (by simp [abs_nonneg])
    rw [show (1 - |b|) - (1 - |a|) = |a| - |b| by ring] at h1
    exact (le_abs_self _).trans (h1.trans ((abs_abs_sub_abs_le_abs_sub a b).trans
      (abs_sub_comm a b).le))
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono (p c) := fun c hc a b hab => by
    have h1 := hlip a b
    rw [abs_of_pos (sub_pos.2 hab)] at h1
    simp only [p]
    nlinarith [hc.1, hc.2, mul_le_mul_of_nonneg_left h1 hc.1]
  have hple : ∀ x t, p (χ x) t ≤ t := fun x t => by
    have : 0 ≤ χ x / 2 * β t := mul_nonneg (by linarith [(hχI x).1]) (le_max_left _ _)
    simp only [p]
    linarith
  have hsurj : ∀ c ∈ Icc (0 : ℝ) 1, Surjective (p c) := fun c hc y => by
    have hb : ∀ t, c / 2 * β t ≤ 1 := fun t => by
      have : β t ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg t])
      nlinarith [hc.1, hc.2, (le_max_left _ _ : (0 : ℝ) ≤ β t)]
    have hb' : ∀ t, 0 ≤ c / 2 * β t := fun t =>
      mul_nonneg (by linarith [hc.1]) (le_max_left _ _)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y ≤ y + 1 by linarith)
      (by fun_prop : Continuous (p c)).continuousOn
      (show y ∈ Icc (p c y) (p c (y + 1)) from
        ⟨by simp only [p]; linarith [hb' y], by simp only [p]; linarith [hb (y + 1)]⟩)
    exact ⟨t, ht⟩
  set K₀ : Set (X × ℝ) := C ×ˢ Icc (-1) 1 with hK₀
  have hK₀c : IsCompact K₀ := hC.prod isCompact_Icc
  have hfix : ∀ z ∉ K₀, (z.1, p (χ z.1) z.2) = z := fun z hz => by
    refine Prod.ext rfl ?_
    rcases not_and_or.1 hz with h | h
    · simp [p, hχC _ h]
    · have : β z.2 = 0 := max_eq_left (sub_nonpos.2 (le_of_not_ge fun h' => h (abs_le.1 h')))
      simp [p, this]
  obtain ⟨P, hP⟩ := Canon.exists_homeomorph_of_eqOn_compl
    (f := fun z : X × ℝ => (z.1, p (χ z.1) z.2)) (by fun_prop)
    ⟨fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      rw [h1] at h2
      exact Prod.ext h1 ((hmono _ (hχI _)).injective h2), fun z => by
      obtain ⟨t, ht⟩ := hsurj _ (hχI z.1) z.2
      exact ⟨(z.1, t), Prod.ext rfl ht⟩⟩ hK₀c (fun z hz => hfix z hz)
  have hPfix : ∀ z ∉ K₀, P z = z := fun z hz => (hP z).trans (hfix z hz)
  obtain ⟨Q, hQ, hQfix⟩ := Canon.exists_homeomorph_extend hg P hK₀c hPfix
  obtain ⟨Q', hQ', hQ'fix⟩ := Canon.exists_homeomorph_extend hj P hK₀c hPfix
  have hPle : ∀ z, (P z).2 ≤ z.2 := fun z => by rw [hP]; exact hple _ _
  refine ⟨Q.trans Q'.symm, ⟨g '' K₀ ∪ j '' K₀, (hK₀c.image hgc).union (hK₀c.image hj.continuous),
    fun z hz => ?_⟩, fun z hz => ?_, fun x t hx ht ht' => ?_⟩ <;>
    refine Q'.symm_apply_eq.2 ?_
  · show Q z = Q' z
    rw [hQfix z fun h => hz (Or.inl h), hQ'fix z fun h => hz (Or.inr h)]
  · show Q z = Q' z
    by_cases hr : z ∈ range j
    · obtain ⟨a, rfl⟩ := hr
      have ha : a.2 ≤ 0 := hz
      rw [hQ', show Q (j a) = g (P a) by rw [← hgn a ha, hQ], hgn _ ((hPle a).trans ha)]
    · rw [hQ'fix z fun h => hr (image_subset_range _ _ h), hQfix]
      rintro ⟨a, -, rfl⟩
      rcases le_or_gt a.2 0 with ha | ha
      · exact hr ⟨a, (hgn a ha).symm⟩
      · exact (hpos a.1 a.2 ha).not_ge (hgp a ha ▸ hz)
  · have hwg : g (x, t) = w (x, t) := by
      rcases ht.eq_or_lt with rfl | h
      · rw [hgn _ le_rfl, hg0]
      · exact hgp _ h
    have hle : (P (x, t)).2 ≤ 0 := by
      rw [hP]
      show p (χ x) t ≤ 0
      simp only [p, β, hx, abs_of_nonneg ht, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]
      linarith
    show Q (w (x, t)) = Q' (ι x, t)
    rw [← hwg, hQ, hgn _ hle, show (ι x, t) = j (x, t) from rfl, hQ']

/-- A bicollar with its middle in the middle becomes `ι` times a sign over a compact part of the
middle after a homeomorphism with compact support that fixes the middle. -/
theorem exists_homeomorph_straighten_middle [PreconnectedSpace X] [Nonempty X] {ι : X → X}
    (hι : IsOpenEmbedding ι) {w : X × ℝ → X × ℝ} (hw : IsOpenEmbedding w)
    (h0 : ∀ x, w (x, 0) = (ι x, 0)) (hmid : ∀ x t, (w (x, t)).2 = 0 → t = 0)
    {χ : X → ℝ} (hχ : Continuous χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {C : Set X}
    (hC : IsCompact C) (hχC : ∀ x ∉ C, χ x = 0) :
    ∃ J : X × ℝ ≃ₜ X × ℝ, (∃ K : Set (X × ℝ), IsCompact K ∧ ∀ z ∉ K, J z = z) ∧
      (∀ x, J (x, 0) = (x, 0)) ∧
      ∀ x t, χ x = 1 → |t| ≤ 1 / 3 → ∃ t', J (w (x, t)) = (ι x, t') := by
  let R : X × ℝ ≃ₜ X × ℝ := (Homeomorph.refl X).prodCongr (Homeomorph.neg ℝ)
  have hR : ∀ x t, R (x, t) = (x, -t) := fun _ _ => rfl
  have hR2 : ∀ z, (R z).2 = -z.2 := fun _ => rfl
  have hRR : ∀ z, R.symm z = R z := fun z => R.symm_apply_eq.2 (Prod.ext rfl (neg_neg z.2).symm)
  have hsgn : ∀ {s : Set ℝ}, IsPreconnected s → (0 : ℝ) ∉ s →
      (∀ x, ∀ t ∈ s, 0 < (w (x, t)).2) ∨ ∀ x, ∀ t ∈ s, (w (x, t)).2 < 0 := fun {s} hs h0s => by
    have hp := (isPreconnected_univ.prod hs).image (fun z => (w z).2)
      ((continuous_snd.comp hw.continuous).continuousOn : ContinuousOn _ ((univ : Set X) ×ˢ s))
    by_contra! h
    obtain ⟨⟨x, t, ht, hle⟩, y, r, hr, hge⟩ := h
    obtain ⟨z, hz, hz0⟩ := hp.Icc_subset (mem_image_of_mem _ (mk_mem_prod (mem_univ x) ht))
      (mem_image_of_mem _ (mk_mem_prod (mem_univ y) hr)) ⟨hle, hge⟩
    exact h0s (hmid z.1 z.2 hz0 ▸ hz.2)
  have hboth : ∀ σ : ℝ, ¬((∀ x, ∀ t ∈ Ioi (0 : ℝ), σ * (w (x, t)).2 < 0) ∧
      ∀ x, ∀ t ∈ Iio (0 : ℝ), σ * (w (x, t)).2 < 0) := fun σ ⟨hp, hn⟩ => by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ := isOpen_prod_iff.1 hw.isOpen_range (ι x) 0 ⟨_, h0 x⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB 0 h0B
    obtain ⟨⟨y, r⟩, hyr⟩ := hAB (show (ι x, if 0 ≤ σ then ε / 2 else -(ε / 2)) ∈ A ×ˢ B from
      ⟨hA, hball (by split_ifs <;> simp [abs_of_pos, hε])⟩)
    have h2 : 0 ≤ σ * (w (y, r)).2 := by rw [hyr]; dsimp only; split_ifs <;> nlinarith
    rcases lt_trichotomy r 0 with h | rfl | h
    · exact (hn y r h).not_ge h2
    · rw [h0] at hyr
      have h3 : (0 : ℝ) = _ := congrArg Prod.snd hyr
      dsimp only at h3
      split_ifs at h3 <;> linarith
    · exact (hp y r h).not_ge h2
  -- both sides of one map go to the sides of the same name
  have main : ∀ {v : X × ℝ → X × ℝ}, IsOpenEmbedding v → (∀ x, v (x, 0) = (ι x, 0)) →
      (∀ x t, 0 < t → 0 < (v (x, t)).2) → (∀ x t, t < 0 → (v (x, t)).2 < 0) →
      ∃ J : X × ℝ ≃ₜ X × ℝ, (∃ K : Set (X × ℝ), IsCompact K ∧ ∀ z ∉ K, J z = z) ∧
        (∀ x, J (x, 0) = (x, 0)) ∧
        ∀ x t, χ x = 1 → |t| ≤ 1 / 3 → J (v (x, t)) = (ι x, t) := by
    intro v hv hv0 hvp hvn
    obtain ⟨J₁, ⟨K₁, hK₁, hJ₁⟩, h₁n, h₁v⟩ :=
      exists_homeomorph_straighten_side hι hv hv0 hvp hvn hχ hχI hC hχC
    obtain ⟨J₂, ⟨K₂, hK₂, hJ₂⟩, h₂n, h₂v⟩ := exists_homeomorph_straighten_side hι
      (w := R ∘ v ∘ R) (R.isOpenEmbedding.comp (hv.comp R.isOpenEmbedding))
      (fun x => by simp [hR, hv0])
      (fun x t ht => neg_pos.2 (hvn x (-t) (neg_neg_iff_pos.2 ht)))
      (fun x t ht => neg_neg_iff_pos.2 (hvp x (-t) (neg_pos.2 ht))) hχ hχI hC hχC
    have h₂ : ∀ z, 0 ≤ z.2 → R.trans (J₂.trans R.symm) z = z := fun z hz =>
      R.symm_apply_eq.2 (h₂n (R z) (by rw [hR2]; linarith))
    refine ⟨J₁.trans (R.trans (J₂.trans R.symm)), ⟨K₁ ∪ R '' K₂,
      hK₁.union (hK₂.image R.continuous), fun z hz => ?_⟩, fun x => ?_, fun x t hx ht => ?_⟩
    · rw [Homeomorph.trans_apply, hJ₁ z fun h => hz (Or.inl h)]
      refine R.symm_apply_eq.2 (hJ₂ _ fun h => hz (Or.inr ⟨R z, h, ?_⟩))
      rw [← hRR, R.symm_apply_apply]
    · rw [Homeomorph.trans_apply, h₁n (x, 0) le_rfl]
      exact h₂ _ le_rfl
    · rw [Homeomorph.trans_apply]
      rcases le_or_gt 0 t with h | h
      · rw [h₁v x t hx h ((le_abs_self t).trans ht)]
        exact h₂ _ h
      · rw [h₁n _ (hvn x t h).le]
        refine R.symm_apply_eq.2 ?_
        have := h₂v x (-t) hx (neg_nonneg.2 h.le) ((neg_le_abs t).trans ht)
        rw [comp_apply, comp_apply, hR x (-t), neg_neg] at this
        show J₂ (R (v (x, t))) = R (ι x, t)
        rw [this, hR]
  rcases hsgn isPreconnected_Ioi (notMem_Ioi.2 le_rfl) with hp | hp <;>
    rcases hsgn isPreconnected_Iio (notMem_Iio.2 le_rfl) with hn | hn
  · exact absurd ⟨fun x t ht => by linarith [hp x t ht], fun x t ht => by linarith [hn x t ht]⟩
      (hboth (-1))
  · obtain ⟨J, hJ, hJ0, hJw⟩ := main hw h0 (fun x t => hp x t) (fun x t => hn x t)
    exact ⟨J, hJ, hJ0, fun x t hx ht => ⟨t, hJw x t hx ht⟩⟩
  · obtain ⟨J, hJ, hJ0, hJw⟩ := main (v := w ∘ R) (hw.comp R.isOpenEmbedding)
      (fun x => by simp [hR, h0]) (fun x t ht => hn x (-t) (neg_neg_iff_pos.2 ht))
      (fun x t ht => hp x (-t) (neg_pos.2 ht))
    refine ⟨J, hJ, hJ0, fun x t hx ht => ⟨-t, ?_⟩⟩
    have := hJw x (-t) hx (by rwa [abs_neg])
    simpa [hR] using this
  · exact absurd ⟨fun x t ht => by linarith [hp x t ht], fun x t ht => by linarith [hn x t ht]⟩
      (hboth 1)

end Manifold3.SeifertIsotopy

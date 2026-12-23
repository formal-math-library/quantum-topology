/-
Double bands that fill a given band.
-/
import Canon.Bridge.Proofs.Manifold3.DoubleBand.Exists

/-!
# Double bands that fill a given band

A double band that is linear in a given band over a closed part `A` of its piece, with a small
speed, can be made thinner away from a closed set `K` that the band preserves and faster over it,
so that where a cut-off function is one it runs through the whole band.

## Main results

* `Canon.exists_doubleBand_widened`
-/

open Set Filter Topology

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M}

/-- A double band may be taken to run through the whole of a given band where a cut-off function,
carried by a closed set that the band preserves, is one, and through part of it over that set. -/
theorem exists_doubleBand_widened [T2Space M] [CompactSpace M] (hS : IsClosed S)
    (hb : IsLocallyBicollared S) {b₀ : OpenPartialHomeomorph (S × ℝ) M} {U₀ A : Set S}
    (hb₀ : IsBand b₀ U₀) (hA : IsClosed A) (hAU : A ⊆ U₀) {K : Set M} (hK : IsClosed K)
    (hKA : ∀ u : S, (u : M) ∈ K → u ∈ interior A)
    (hKb : ∀ q ∈ b₀.source, b₀ q ∈ K ↔ (q.1 : M) ∈ K) (ρ : C(S, ℝ))
    (hρ : ∀ u, ρ u ∈ Icc (0 : ℝ) 1) (hρK : ∀ u : S, (u : M) ∉ K → ρ u = 0) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (D : DoubleBand S E),
      (∀ T : Set M, (∀ (b : OpenPartialHomeomorph (S × ℝ) M) (U : Set S), IsBand b U →
          ∀ q ∈ b.source, b q ∈ T ↔ (q.1 : M) ∈ T) →
        ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ T ↔ (D.proj e : M) ∈ T) ∧
      (∀ e, ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) ∈ K ↔ (D.proj e : M) ∈ K) ∧
      ∀ e, (D.proj e : M) ∈ K → ∃ ε w : ℝ, |ε| = 1 ∧ w ∈ Ioc (0 : ℝ) 1 ∧
        (ρ (D.proj e) = 1 → w = 1) ∧
          ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = b₀ (D.proj e, ε * (w * t)) := by
  classical
  obtain ⟨E, iE, cE, tE, D, hT, c, hc, hc1, hlin⟩ :=
    exists_doubleBand_extending hS hb hb₀ hA hAU
  have hmem₀ : ∀ u ∈ U₀, ∀ t : ℝ, |t| < 1 → (u, t) ∈ b₀.source := fun u hu t ht => by
    rw [hb₀.source_eq]
    exact ⟨hu, abs_lt.1 ht⟩
  -- a height below which the band stays off `K` away from `K`
  obtain ⟨η, hη, hη1, hout⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ e, (D.proj e : M) ∉ K → ∀ t ∈ Icc 0 η, D.map (e, t) ∉ K := by
    have hfar : IsCompact {e | D.proj e ∉ interior A} :=
      ((isOpen_interior.preimage D.proj.continuous).isClosed_compl).isCompact
    let g : ℝ × E → M := fun p => D.map (p.2, (projIcc (0 : ℝ) (1 / 2) (by norm_num) p.1 : ℝ))
    have hg : Continuous g := D.continuousOn_map.comp_continuous
      (f := fun p : ℝ × E => (p.2, (projIcc (0 : ℝ) (1 / 2) (by norm_num) p.1 : ℝ))) (by fun_prop)
      fun p => by
        have hp := (projIcc (0 : ℝ) (1 / 2) (by norm_num) p.1).2
        exact ⟨mem_univ _, hp.1, hp.2.trans_lt (by norm_num)⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ {e | D.proj e ∉ interior A}, g (t, e) ∉ K :=
      hfar.eventually_forall_of_forall_eventually fun e he =>
        hg.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (by
          simp only [g, projIcc_left, mem_compl_iff, D.map_zero]
          exact fun h => he (hKA _ h)))
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (δ / 2) (1 / 2), lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun e he t ht => ?_⟩
    have ht2 : t ≤ 1 / 2 := ht.2.trans (min_le_right _ _)
    by_cases hA' : D.proj e ∈ interior A
    · obtain ⟨ε, hε, hm⟩ := hlin e (interior_subset hA')
      rw [hm t ⟨ht.1, by linarith⟩, hKb _ (hmem₀ _ (hAU (interior_subset hA')) _ (by
        rw [abs_mul, hε, one_mul, abs_mul, abs_of_pos hc, abs_of_nonneg ht.1]
        nlinarith [ht.1]))]
      exact he
    · have := hsub (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)) e hA'
      simpa [g, projIcc_of_mem _ (⟨ht.1, ht2⟩ : t ∈ Icc (0 : ℝ) (1 / 2))] using this
  have hcη : 0 < c * η := mul_pos hc hη
  have hcη1 : c * η < 1 := by nlinarith
  -- the side of a sheet over `A`
  set sgn : E → ℝ := fun e => (b₀.symm (D.map (e, η))).2 / (c * η)
  have hsgn : ∀ e, D.proj e ∈ A →
      |sgn e| = 1 ∧ ∀ t ∈ Ico (0 : ℝ) 1, D.map (e, t) = b₀ (D.proj e, sgn e * (c * t)) := by
    intro e he
    obtain ⟨ε, hε, hm⟩ := hlin e he
    have h : sgn e = ε := by
      simp only [sgn]
      rw [hm η ⟨hη.le, hη1⟩, b₀.left_inv (hmem₀ _ (hAU he) _ (by
        rw [abs_mul, hε, one_mul, abs_of_pos hcη]; exact hcη1))]
      field_simp
    rw [h]
    exact ⟨hε, hm⟩
  -- the new speed
  set wid : S → ℝ := fun u => c * η + (1 - c * η) * ρ u
  have hwid : ∀ u, wid u ∈ Ioc (0 : ℝ) 1 := fun u => ⟨by nlinarith [(hρ u).1],
    by nlinarith [(hρ u).2]⟩
  have hwc : Continuous wid := by fun_prop
  set F : E × ℝ → M := fun p => b₀ (D.proj p.1, sgn p.1 * (wid (D.proj p.1) * p.2))
  set G : E × ℝ → M := fun p => D.map (p.1, η * p.2)
  set map : E × ℝ → M := fun p => if (D.proj p.1 : M) ∈ K then F p else G p
  have hηt : ∀ t ∈ Ico (0 : ℝ) 1, η * t ∈ Ico (0 : ℝ) 1 ∧ η * t ∈ Icc 0 η := fun t ht =>
    ⟨⟨mul_nonneg hη.le ht.1, by nlinarith [ht.1, ht.2]⟩, mul_nonneg hη.le ht.1,
      mul_le_of_le_one_right hη.le ht.2.le⟩
  have hFsrc : ∀ e, D.proj e ∈ A → ∀ t ∈ Ico (0 : ℝ) 1,
      (D.proj e, sgn e * (wid (D.proj e) * t)) ∈ b₀.source := fun e he t ht =>
    hmem₀ _ (hAU he) _ (by
      rw [abs_mul, (hsgn e he).1, one_mul, abs_mul, abs_of_pos (hwid _).1, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left ht.1 (hwid _).2).trans_lt ht.2)
  have heqF : ∀ e, D.proj e ∈ interior A → ∀ t ∈ Ico (0 : ℝ) 1, map (e, t) = F (e, t) := by
    intro e he t ht
    by_cases h : (D.proj e : M) ∈ K
    · exact if_pos h
    · have h1 := (hsgn e (interior_subset he)).2 (η * t) (hηt t ht).1
      simp only [map, if_neg h, G, F, wid, hρK _ h, h1, mul_zero, add_zero]
      ring_nf
  have heqG : ∀ e, (D.proj e : M) ∉ K → ∀ t, map (e, t) = G (e, t) := fun e he t => if_neg he
  have hK' : ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, map (e, t) ∈ K ↔ (D.proj e : M) ∈ K := by
    intro e t ht
    by_cases h : (D.proj e : M) ∈ K
    · simp only [map, if_pos h, F, h, iff_true]
      exact (hKb _ (hFsrc e (interior_subset (hKA _ h)) t ht)).2 h
    · simp only [map, if_neg h, G, h, iff_false]
      exact hout e h _ (hηt t ht).2
  set I : Set E := {e | D.proj e ∈ interior A}
  have hI : IsOpen I := isOpen_interior.preimage D.proj.continuous
  set J : Set E := {e | (D.proj e : M) ∉ K}
  have hJ : IsOpen J :=
    hK.isOpen_compl.preimage (continuous_subtype_val.comp D.proj.continuous)
  have hIJ : ∀ e, e ∈ I ∨ e ∈ J := fun e => (em ((D.proj e : M) ∈ K)).imp (hKA _) id
  have hgc : ContinuousOn sgn I := by
    intro e he
    obtain ⟨hs, hm⟩ := hsgn e (interior_subset (show D.proj e ∈ interior A from he))
    have hcat : ContinuousWithinAt (fun e => D.map (e, η)) I e :=
      (D.continuousOn_map.comp_continuous (f := fun e => (e, η)) (by fun_prop)
        fun e => ⟨mem_univ _, hη.le, hη1⟩).continuousWithinAt
    have htgt : D.map (e, η) ∈ b₀.target := by
      rw [hm η ⟨hη.le, hη1⟩]
      exact b₀.map_source (hmem₀ _ (hAU (interior_subset he)) _ (by
        rw [abs_mul, hs, one_mul, abs_of_pos hcη]; exact hcη1))
    have hsn : ContinuousAt (fun x => (b₀.symm x).2) (D.map (e, η)) :=
      continuous_snd.continuousAt.comp (b₀.continuousAt_symm htgt)
    exact (hsn.comp_continuousWithinAt (f := fun e => D.map (e, η)) hcat).div_const _
  have hFc : ContinuousOn F (I ×ˢ Ico (0 : ℝ) 1) := by
    refine b₀.continuousOn.comp ?_ fun p hp => hFsrc p.1 (interior_subset hp.1) p.2 hp.2
    exact (D.proj.continuous.comp continuous_fst).continuousOn.prodMk
      ((hgc.comp continuousOn_fst fun p hp => hp.1).mul (by fun_prop))
  have hGc : ContinuousOn G (univ ×ˢ Ico (0 : ℝ) 1) :=
    D.continuousOn_map.comp (by fun_prop) fun p hp => ⟨mem_univ _, (hηt p.2 hp.2).1⟩
  have hmapc : ContinuousOn map (univ ×ˢ Ico (0 : ℝ) 1) := by
    rintro ⟨e, t⟩ ⟨-, ht⟩
    rcases hIJ e with he | he
    · refine (continuousWithinAt_inter ((hI.preimage continuous_fst).mem_nhds he)).1 ?_
      refine ((hFc (e, t) ⟨he, ht⟩).mono fun p hp => (⟨hp.2, hp.1.2⟩ : p ∈ I ×ˢ _)).congr
        (fun p hp => heqF p.1 hp.2 p.2 hp.1.2) (heqF e he t ht)
    · refine (continuousWithinAt_inter ((hJ.preimage continuous_fst).mem_nhds he)).1 ?_
      exact ((hGc (e, t) ⟨mem_univ _, ht⟩).mono inter_subset_left).congr
        (fun p hp => heqG p.1 hp.2 p.2) (heqG e he t)
  have hmem_iff : ∀ e, ∀ t ∈ Ico (0 : ℝ) 1, map (e, t) ∈ S ↔ t = 0 := by
    intro e t ht
    rcases hIJ e with he | he
    · rw [heqF e he t ht, hb₀.apply_mem_iff _ (hFsrc e (interior_subset he) t ht)]
      have := (hwid (D.proj e)).1
      have : sgn e ≠ 0 := fun h => by simpa [h] using (hsgn e (interior_subset he)).1
      simp [this, (hwid (D.proj e)).1.ne']
    · rw [heqG e he t, D.mem_iff e _ (hηt t ht).1]
      simp [hη.ne']
  have hinj : InjOn map (univ ×ˢ Ioo (0 : ℝ) 1) := by
    rintro ⟨e, t⟩ ⟨-, ht⟩ ⟨e', t'⟩ ⟨-, ht'⟩ heq
    have ht0 := Ioo_subset_Ico_self ht
    have ht0' := Ioo_subset_Ico_self ht'
    have hiff : (D.proj e : M) ∈ K ↔ (D.proj e' : M) ∈ K := by
      rw [← hK' e t ht0, ← hK' e' t' ht0', heq]
    by_cases h : (D.proj e : M) ∈ K
    · have hA1 := interior_subset (hKA _ h)
      have hA2 := interior_subset (hKA _ (hiff.1 h))
      rw [heqF e (hKA _ h) t ht0, heqF e' (hKA _ (hiff.1 h)) t' ht0'] at heq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (b₀.injOn (hFsrc e hA1 t ht0) (hFsrc e' hA2 t' ht0') heq)
      simp only at h1 h2
      rw [← h1] at h2
      have hpos : 0 < wid (D.proj e) * t ∧ 0 < wid (D.proj e) * t' :=
        ⟨mul_pos (hwid _).1 ht.1, mul_pos (hwid _).1 ht'.1⟩
      have hs : sgn e = sgn e' := by
        rcases eq_or_eq_neg_of_abs_eq (hsgn e hA1).1 with h3 | h3 <;>
          rcases eq_or_eq_neg_of_abs_eq (hsgn e' hA2).1 with h4 | h4 <;>
          rw [h3, h4] at h2 ⊢ <;> linarith [hpos.1, hpos.2]
      rw [← hs] at h2
      have htt : t = t' := mul_left_cancel₀ (hwid (D.proj e)).1.ne'
        (mul_left_cancel₀ (fun h => by simpa [h] using (hsgn e hA1).1) h2)
      have hee : D.map (e, η) = D.map (e', η) := by
        rw [(hsgn e hA1).2 η ⟨hη.le, hη1⟩, (hsgn e' hA2).2 η ⟨hη.le, hη1⟩, h1, hs]
      exact Prod.ext (congrArg (fun p => p.1.1) (D.isOpenEmbedding_map.injective
        (a₁ := ⟨(e, η), mem_univ _, hη, hη1⟩) (a₂ := ⟨(e', η), mem_univ _, hη, hη1⟩) hee)) htt
    · rw [heqG e h t, heqG e' (fun h' => h (hiff.2 h')) t'] at heq
      have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, η * s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
        ⟨mul_pos hη hs.1, by nlinarith [hs.2, hs.1]⟩
      have h' := congrArg Subtype.val (D.isOpenEmbedding_map.injective
        (a₁ := ⟨(e, η * t), mem_univ _, hmem t ht⟩)
        (a₂ := ⟨(e', η * t'), mem_univ _, hmem t' ht'⟩) heq)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      exact Prod.ext h1 (mul_left_cancel₀ hη.ne' h2)
  have hopen : ∀ W : Set (E × ℝ), IsOpen W → IsOpen (map '' (W ∩ univ ×ˢ Ioo (0 : ℝ) 1)) := by
    intro W hW
    have hpm : ∀ ε : ℝ, |ε| = 1 → IsOpen
        (F '' (W ∩ (I ∩ {e | 0 < ε * sgn e}) ×ˢ Ioo (0 : ℝ) 1)) := by
      intro ε hε
      have hI' : IsOpen (I ∩ {e | 0 < ε * sgn e}) :=
        (continuousOn_const.mul hgc).isOpen_inter_preimage hI isOpen_Ioi
      let Ψ : S × ℝ ≃ₜ S × ℝ :=
        { toFun := fun q => (q.1, ε * (wid q.1 * q.2))
          invFun := fun q => (q.1, ε * q.2 / wid q.1)
          left_inv := fun q => Prod.ext rfl (by
            show ε * (ε * (wid q.1 * q.2)) / wid q.1 = q.2
            rw [← mul_assoc, ← abs_mul_abs_self ε, hε, one_mul, one_mul,
              mul_div_cancel_left₀ _ (hwid q.1).1.ne'])
          right_inv := fun q => Prod.ext rfl (by
            show ε * (wid q.1 * (ε * q.2 / wid q.1)) = q.2
            rw [mul_div_cancel₀ _ (hwid q.1).1.ne', ← mul_assoc, ← abs_mul_abs_self ε, hε, one_mul,
              one_mul])
          continuous_toFun := by fun_prop
          continuous_invFun := continuous_fst.prodMk ((continuous_const.mul continuous_snd).div
            (hwc.comp continuous_fst) fun q => (hwid q.1).1.ne') }
      have hP : IsOpenMap (Ψ ∘ Prod.map D.proj (id : ℝ → ℝ)) :=
        Ψ.isOpenMap.comp (D.isLocalHomeomorph_proj.isOpenMap.prodMap IsOpenMap.id)
      have hsg : ∀ e ∈ I, 0 < ε * sgn e → sgn e = ε := fun e he h => by
        rcases eq_or_eq_neg_of_abs_eq (hsgn e (interior_subset he)).1 with h1 | h1 <;>
          rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> rw [h1] at h ⊢ <;> linarith
      rw [image_congr (f := F) (g := b₀ ∘ Ψ ∘ Prod.map D.proj id) fun p hp => by
        simp [F, Ψ, hsg p.1 hp.2.1.1 hp.2.1.2], image_comp]
      refine b₀.isOpen_image_of_subset_source (hP _ (hW.inter (hI'.prod isOpen_Ioo))) ?_
      rintro _ ⟨p, hp, rfl⟩
      have := hFsrc p.1 (interior_subset hp.2.1.1) p.2 (Ioo_subset_Ico_self hp.2.2)
      rwa [hsg p.1 hp.2.1.1 hp.2.1.2] at this
    have hG : IsOpen (G '' (W ∩ J ×ˢ Ioo (0 : ℝ) 1)) := by
      let Ψ : E × ℝ ≃ₜ E × ℝ := (Homeomorph.refl E).prodCongr (Homeomorph.mulLeft₀ η hη.ne')
      have hGD : G '' (W ∩ J ×ˢ Ioo (0 : ℝ) 1) = (univ ×ˢ Ioo (0 : ℝ) 1).domRestrict D.map ''
          (Subtype.val ⁻¹' (Ψ '' (W ∩ J ×ˢ Ioo (0 : ℝ) 1))) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨⟨(p.1, η * p.2), mem_univ _, mul_pos hη hp.2.2.1,
            by nlinarith [hp.2.2.1, hp.2.2.2]⟩, ⟨p, hp, rfl⟩, rfl⟩
        · rintro ⟨q, ⟨p, hp, he⟩, rfl⟩
          exact ⟨p, hp, congrArg D.map he⟩
      rw [hGD]
      exact D.isOpenEmbedding_map.isOpenMap _
        ((Ψ.isOpenMap _ (hW.inter (hJ.prod isOpen_Ioo))).preimage continuous_subtype_val)
    convert ((hpm 1 (by simp)).union (hpm (-1) (by simp))).union hG using 1
    ext x
    constructor
    · rintro ⟨⟨e, t⟩, ⟨hW', -, ht⟩, rfl⟩
      rcases hIJ e with he | he
      · refine Or.inl ?_
        rcases eq_or_eq_neg_of_abs_eq (hsgn e (interior_subset he)).1 with h | h
        · exact Or.inl ⟨(e, t), ⟨hW', ⟨he, by simp [h]⟩, ht⟩,
            (heqF e he t (Ioo_subset_Ico_self ht)).symm⟩
        · exact Or.inr ⟨(e, t), ⟨hW', ⟨he, by simp [h]⟩, ht⟩,
            (heqF e he t (Ioo_subset_Ico_self ht)).symm⟩
      · exact Or.inr ⟨(e, t), ⟨hW', he, ht⟩, (heqG e he t).symm⟩
    · rintro ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨p, ⟨hp.1, mem_univ _, hp.2.2⟩, heqF p.1 hp.2.1.1 p.2 (Ioo_subset_Ico_self hp.2.2)⟩
      · exact ⟨p, ⟨hp.1, mem_univ _, hp.2.2⟩, heqF p.1 hp.2.1.1 p.2 (Ioo_subset_Ico_self hp.2.2)⟩
      · exact ⟨p, ⟨hp.1, mem_univ _, hp.2.2⟩, heqG p.1 hp.2.1 p.2⟩
  let D' : DoubleBand S E :=
    { D with
      map := map
      continuousOn_map := hmapc
      map_zero := fun e => by
        by_cases h : (D.proj e : M) ∈ K
        · simp only [map, if_pos h, F, mul_zero]
          exact hb₀.apply_zero _ (hAU (interior_subset (hKA _ h)))
        · simp [map, if_neg h, G, D.map_zero]
      mem_iff := hmem_iff
      isOpenEmbedding_map := .of_continuous_injective_isOpenMap
        (hmapc.mono (prod_mono Subset.rfl Ioo_subset_Ico_self)).domRestrict
        hinj.injective fun W hW => by
          obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
          rw [image_domRestrict]
          exact hopen W' hW'
      isOpen_image := ?_ }
  · refine ⟨E, iE, cE, tE, D', fun T hT' e t ht => ?_, hK', fun e he => ?_⟩
    · show map (e, t) ∈ T ↔ _
      rcases hIJ e with he | he
      · rw [heqF e he t ht]
        exact hT' b₀ U₀ hb₀ _ (hFsrc e (interior_subset he) t ht)
      · rw [heqG e he t]
        exact hT T hT' e _ (hηt t ht).1
    · refine ⟨sgn e, wid (D.proj e), (hsgn e (interior_subset (hKA _ he))).1, hwid _,
        fun hone => ?_, fun t ht => ?_⟩
      · simp [wid, show ρ (D.proj e) = 1 from hone]
      show map (e, t) = _
      simp [map, if_pos he, F, D']
  · intro b hb'
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x ⟨⟨e, t⟩, ⟨-, ht⟩, rfl⟩
    rcases ht.1.lt_or_eq with ht0 | ht0
    · exact mem_of_superset ((hopen (univ ×ˢ Iio b) (isOpen_univ.prod isOpen_Iio)).mem_nhds
        ⟨(e, t), ⟨⟨mem_univ _, ht.2⟩, mem_univ _, ht0, ht.2.trans_le hb'.2⟩, rfl⟩)
        (image_mono fun p hp => ⟨mem_univ _, hp.2.2.1.le, hp.1.2⟩)
    obtain rfl : 0 = t := ht0
    rcases hIJ e with he | he
    · let O : Set (S × ℝ) := {q | q.1 ∈ interior A ∧ |q.2| < wid q.1 * b}
      have hOo : IsOpen O :=
        (isOpen_interior.preimage continuous_fst).inter
          (isOpen_lt (show Continuous fun q : S × ℝ => |q.2| by fun_prop)
            ((hwc.comp continuous_fst).mul continuous_const))
      have hOs : O ⊆ b₀.source := fun q hq => hmem₀ _ (hAU (interior_subset hq.1)) _
        (hq.2.trans_le (mul_le_one₀ (hwid _).2 hb'.1.le hb'.2))
      refine mem_of_superset ((b₀.isOpen_image_of_subset_source hOo hOs).mem_nhds
        ⟨(D.proj e, 0), ⟨he, by simpa using mul_pos (hwid _).1 hb'.1⟩, ?_⟩) ?_
      · rw [heqF e he 0 ⟨le_rfl, one_pos⟩]
        simp [F]
      rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      obtain ⟨e₁, rfl⟩ := D.surjective_proj u
      have hu' : D.proj (D.flip e₁) ∈ interior A := by rwa [D.proj_flip]
      set s₁ := |s| / wid (D.proj e₁)
      have hs₁ : s₁ ∈ Ico 0 b := ⟨div_nonneg (abs_nonneg _) (hwid _).1.le,
        (div_lt_iff₀ (hwid _).1).2 (by rwa [mul_comm b])⟩
      have hs1 : s₁ ∈ Ico (0 : ℝ) 1 := ⟨hs₁.1, hs₁.2.trans_le hb'.2⟩
      have key : ∀ e' : E, D.proj e' = D.proj e₁ → sgn e' * |s| = s →
          b₀ (D.proj e₁, s) ∈ map '' (univ ×ˢ Ico (0 : ℝ) b) := fun e' he' hsg => by
        refine ⟨(e', s₁), ⟨mem_univ _, hs₁⟩, ?_⟩
        rw [heqF e' (by rwa [he']) s₁ hs1]
        simp only [F, he', s₁, mul_div_cancel₀ _ (hwid _).1.ne', hsg]
      have hopp : sgn (D.flip e₁) = -sgn e₁ := by
        obtain ⟨h1, h2⟩ := hsgn e₁ (interior_subset hu)
        obtain ⟨h3, h4⟩ := hsgn _ (interior_subset hu')
        rcases abs_eq_abs.1 (h3.trans h1.symm) with h | h
        · have hee : D.map (D.flip e₁, η) = D.map (e₁, η) := by
            rw [h4 η ⟨hη.le, hη1⟩, h2 η ⟨hη.le, hη1⟩, h, D.proj_flip]
          exact absurd (congrArg (fun p => p.1.1) (D.isOpenEmbedding_map.injective
            (a₁ := ⟨(D.flip e₁, η), mem_univ _, hη, hη1⟩) (a₂ := ⟨(e₁, η), mem_univ _, hη, hη1⟩)
            hee)) (D.flip_ne e₁)
        · exact h
      rcases eq_or_eq_neg_of_abs_eq (hsgn e₁ (interior_subset hu)).1 with h | h <;>
        rcases le_total 0 s with hs0 | hs0
      · exact key e₁ rfl (by rw [h, abs_of_nonneg hs0, one_mul])
      · exact key _ (D.proj_flip e₁) (by rw [hopp, h, abs_of_nonpos hs0]; ring)
      · exact key _ (D.proj_flip e₁) (by rw [hopp, h, abs_of_nonneg hs0]; ring)
      · exact key e₁ rfl (by rw [h, abs_of_nonpos hs0]; ring)
    · have hb2 : η * b ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hη hb'.1, by nlinarith [hb'.1, hb'.2]⟩
      refine mem_of_superset (((D.isOpen_image _ hb2).sdiff hK).mem_nhds
        ⟨⟨(e, 0), ⟨mem_univ _, le_rfl, hb2.1⟩, by simp [map, if_neg he, G]⟩,
          fun h => he ((hK' e 0 ⟨le_rfl, one_pos⟩).1 h)⟩) ?_
      rintro _ ⟨⟨⟨e', τ⟩, ⟨-, hτ⟩, rfl⟩, hnK⟩
      have he' : (D.proj e' : M) ∉ K := fun h => hnK <| by
        have hA' := interior_subset (hKA _ h)
        have hτ1 : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_le hb2.2⟩
        rw [(hsgn e' hA').2 τ hτ1, hKb _ (hmem₀ _ (hAU hA') _ (by
          rw [abs_mul, (hsgn e' hA').1, one_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hτ1.1]
          nlinarith [hτ1.1, hτ1.2]))]
        exact h
      refine ⟨(e', τ / η), ⟨mem_univ _, div_nonneg hτ.1 hη.le,
        (div_lt_iff₀ hη).2 (by linarith [hτ.2])⟩, ?_⟩
      rw [heqG e' he']
      simp [G, mul_div_cancel₀ _ hη.ne']

end Canon

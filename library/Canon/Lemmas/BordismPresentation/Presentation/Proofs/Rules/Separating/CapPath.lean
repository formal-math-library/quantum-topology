/-
A path from the point to the first curve off the rest of the chain.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandArc
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.CapSide

/-!
# The path to the first parallel

The part of the disc about the point off the cap is crossed only by one arc of the second curve of
the chain, from the cap to the rim, and so stays connected off it.  A band through the point with
the first curve and the second parallel as its parallels so has in it a path from the point to the
upper parallel off the later curves of the chain.

## Main results

* `BordismPresentation.Separating.exists_path_off_chain`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff

namespace BordismPresentation.Separating

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {n : ℕ}
  {d : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}

omit [ConnectedSpace T.carrier] in
/-- **The path.** -/
theorem exists_path_off_chain (hd : IsTransverseChain d (2 * (n + 1)))
    {y : SimpleClosedCurve (𝓡 2) T.carrier} (hy1 : (y.range ∩ (d 2).range).ncard = 1)
    (hyd : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → i ≠ 2 → Disjoint y.range (d i).range) {p : T.carrier}
    (hp : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → p ∉ (d i).range) (D : (d 1).CutAndCap)
    {f : EuclideanSpace ℝ (Fin 2) → D.surface.carrier} {x₀ y₀ : D.surface.carrier}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hfi : Injective f)
    (hfS : f '' sphere 0 1 = D.toFun '' y.range) (hxy : D.centres = {x₀, y₀})
    (hx₀ : x₀ ∈ f '' ball 0 1) (hy₀ : y₀ ∉ f '' closedBall 0 1)
    (hfp : D.toFun p ∈ f '' ball 0 1)
    (hfd : ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) → Disjoint (D.toFun '' (d i).range) (f '' closedBall 0 1))
    {e : ℝ × ℝ → T.carrier} (he : IsAnnularBand (𝓡 2) e) (he0 : e (0, 0) = p)
    (hup : (range fun t : ℝ => e (t, 1)) = (d 1).range)
    (hlow : (range fun t : ℝ => e (t, -1)) = y.range) :
    ∃ (r : ℝ) (v : Path ((0 : ℝ), (0 : ℝ)) (r, 1)), ∀ t, ∀ j, 2 ≤ j → j ≤ 2 * (n + 1) →
      e (v t) ∉ (d j).range := by
  have h12 := hd.isTransverse 1 le_rfl (by omega)
  have hyoff : y.range ⊆ (d 1).rangeᶜ :=
    subset_compl_iff_disjoint_right.2 (hyd 1 le_rfl (by omega) (by omega))
  have hpx : p ∉ (d 1).range := hp 1 le_rfl (by omega)
  have hball_rim : ∀ {z}, z ∈ f '' ball 0 1 → z ∉ f '' sphere 0 1 := by
    rintro _ ⟨w', hw', rfl⟩ ⟨w, hw, hwe⟩
    exact sphere_disjoint_ball.le_bot ⟨hw, hfi hwe ▸ hw'⟩
  -- the open disc as a plane
  set L := Complex.orthonormalBasisOneI.repr
  set ψ : ℂ → D.surface.carrier := f ∘ OpenPartialHomeomorph.univUnitBall ∘ L with hψdef
  have hψ : Topology.IsOpenEmbedding ψ :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hfi
      hf.isOpenMap).comp ((OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).comp
      L.toHomeomorph.isOpenEmbedding)
  have hψr : range ψ = f '' ball 0 1 := by
    rw [hψdef, range_comp, range_comp, L.surjective.range_eq]
    refine congrArg (image f) ?_
    exact OpenPartialHomeomorph.univUnitBall.image_source_eq_target
  -- the arcs of the second curve
  obtain ⟨s₁, hs₁, hs₁u⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
    (by rw [inter_comm]; exact hd.ncard_inter 1 le_rfl (by omega) :
      ((d 2).range ∩ (d 1).range).ncard = 1)
  have h2off : ∀ t ∈ Ioo s₁ (s₁ + 1), d 2 t ∉ (d 1).range := fun t ht h => by
    obtain ⟨m, rfl⟩ := hs₁u t h
    have h1 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1]
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  obtain ⟨s₀, hs₀I, hs₀, hs₀u⟩ := exists_crossing_mem_Ioo
    (by rw [inter_comm]; exact hy1 : ((d 2).range ∩ y.range).ncard = 1)
    (fun h => disjoint_left.1 (hyd 1 le_rfl (by omega) (by omega)) h hs₁)
  obtain ⟨a, a', haa, hane, hra, hla⟩ := D.exists_ends h12 hs₁
  have hla' : Tendsto (fun t => D.toFun (d 2 t)) (𝓝[<] (s₁ + 1)) (𝓝 a') := by
    have hsub : Tendsto (fun t : ℝ => t - 1) (𝓝[<] (s₁ + 1)) (𝓝[<] s₁) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_sub_right (1 : ℝ)).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
          simp only [mem_Iio] at ht ⊢; linarith⟩
    exact (hla.comp hsub).congr fun t => congrArg D.toFun ((d 2).periodic.sub_eq t)
  have hcont : ContinuousOn (fun t => D.toFun (d 2 t)) (Ioo s₁ (s₁ + 1)) :=
    D.contMDiffOn_toFun.continuousOn.comp (d 2).contMDiff_toFun.continuous.continuousOn
      fun t ht => h2off t ht
  have hrimt : ∀ t ∈ Ioo s₁ (s₁ + 1), t ≠ s₀ → D.toFun (d 2 t) ∉ f '' sphere 0 1 :=
    fun t ht hne h => by
      rw [hfS, D.leftInvOn.injOn.mem_image_iff hyoff (h2off t ht)] at h
      exact hne (hs₀u t ht h)
  have hoffc : ∀ z ∈ D.centres, z ∉ f '' sphere 0 1 := fun z hz h => by
    rw [hfS] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact D.mapsTo_toFun (hyoff hw) hz
  have hfirst : ∀ t ∈ Ioo s₁ s₀, (a ∈ f '' ball 0 1 ↔ D.toFun (d 2 t) ∈ f '' ball 0 1) :=
    fun t ht => limit_mem_iff_of_arc hf isPreconnected_Ioo
      (hcont.mono (Ioo_subset_Ioo le_rfl hs₀I.2.le))
      (fun t ht => hrimt t ⟨ht.1, ht.2.trans hs₀I.2⟩ ht.2.ne) (Ioo_mem_nhdsGT hs₀I.1) hra
      (hoffc a (haa ▸ .inl rfl)) ht
  have hsecond : ∀ t ∈ Ioo s₀ (s₁ + 1), (a' ∈ f '' ball 0 1 ↔ D.toFun (d 2 t) ∈ f '' ball 0 1) :=
    fun t ht => limit_mem_iff_of_arc hf isPreconnected_Ioo
      (hcont.mono (Ioo_subset_Ioo hs₀I.1.le le_rfl))
      (fun t ht => hrimt t ⟨hs₀I.1.trans ht.1, ht.2⟩ ht.1.ne') (Ioo_mem_nhdsLT hs₀I.2) hla'
      (hoffc a' (haa ▸ .inr rfl)) ht
  have hcross : Tendsto (fun t => D.toFun (d 2 t)) (𝓝 s₀) (𝓝 (D.toFun (d 2 s₀))) :=
    (hcont.continuousAt (Ioo_mem_nhds hs₀I.1 hs₀I.2)).tendsto
  have hy₀' : y₀ ∉ f '' ball 0 1 := fun h => hy₀ (image_mono ball_subset_closedBall h)
  obtain ⟨g, u, w, huw, hgc, hgi, hgI, hgin, hgu, hgw, hall⟩ : ∃ (g : ℝ → ℝ) (u w : ℝ), u < w ∧
      Continuous g ∧ Injective g ∧ MapsTo g (Ioo u w) (Ioo s₁ (s₁ + 1)) ∧
      (∀ t ∈ Ioo u w, D.toFun (d 2 (g t)) ∈ f '' ball 0 1) ∧
      Tendsto (fun t => D.toFun (d 2 (g t))) (𝓝[>] u) (𝓝 x₀) ∧
      Tendsto (fun t => D.toFun (d 2 (g t))) (𝓝[<] w) (𝓝 (D.toFun (d 2 s₀))) ∧
      ∀ t ∈ Ioo s₁ (s₁ + 1), D.toFun (d 2 t) ∈ f '' ball 0 1 → t ∈ g '' Ioo u w := by
    rcases pair_eq_pair_iff.1 (haa.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨id, s₁, s₀, hs₀I.1, continuous_id, injective_id,
        fun t ht => ⟨ht.1, ht.2.trans hs₀I.2⟩, fun t ht => (hfirst t ht).1 hx₀, hra,
        hcross.mono_left nhdsWithin_le_nhds, fun t ht hin => ?_⟩
      rcases lt_trichotomy t s₀ with h | rfl | h
      · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact absurd ⟨_, hs₀, rfl⟩ (hfS ▸ hball_rim hin)
      · exact absurd ((hsecond t ⟨h, ht.2⟩).2 hin) hy₀'
    · refine ⟨fun t => -t, -(s₁ + 1), -s₀, by linarith [hs₀I.2], continuous_neg, neg_injective,
        fun t ht => ⟨by linarith [hs₀I.1, ht.2], by linarith [ht.1]⟩,
        fun t ht => (hsecond (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 hx₀,
        hla'.comp tendsto_neg_nhdsGT_neg, ?_, fun t ht hin => ?_⟩
      · exact hcross.comp ((continuous_neg.tendsto' _ _ (neg_neg s₀)).mono_left nhdsWithin_le_nhds)
      rcases lt_trichotomy t s₀ with h | rfl | h
      · exact absurd ((hfirst t ⟨ht.1, h⟩).2 hin) hy₀'
      · exact absurd ⟨_, hs₀, rfl⟩ (hfS ▸ hball_rim hin)
      · exact ⟨-t, ⟨by linarith [ht.2], by linarith⟩, neg_neg t⟩
  -- the arc in the plane
  obtain ⟨px, hpx₀⟩ : x₀ ∈ range ψ := hψr ▸ hx₀
  set rc : ℝ → ℂ := fun t => Function.invFun ψ (D.toFun (d 2 (g t)))
  have hrc : ∀ t ∈ Ioo u w, ψ (rc t) = D.toFun (d 2 (g t)) := fun t ht =>
    Function.invFun_eq (hψr.symm ▸ hgin t ht : D.toFun (d 2 (g t)) ∈ range ψ)
  have hne0 : ∀ t ∈ Ioo u w, D.toFun (d 2 (g t)) ∉ D.centres := fun t ht =>
    D.mapsTo_toFun (h2off _ (hgI ht))
  have hV := isPreconnected_compl_ray huw
    (hψ.continuousOn_iff.2 ((hcont.comp hgc.continuousOn hgI).congr hrc) :
      ContinuousOn rc (Ioo u w))
    (fun t ht t' ht' h => by
      have h' : D.toFun (d 2 (g t)) = D.toFun (d 2 (g t')) := by rw [← hrc t ht, h, hrc t' ht']
      obtain ⟨m, hm⟩ := (d 2).injective_mod _ _
        (D.leftInvOn.injOn (h2off _ (hgI ht)) (h2off _ (hgI ht')) h')
      have h1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [(hgI ht).2, (hgI ht').1]
      have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hgI ht).1, (hgI ht').2]
      obtain rfl : m = 0 := by linarith [Int.cast_lt.1 h1, Int.cast_lt.1 h2]
      exact hgi (by simpa using hm.symm))
    (p := px) (by
      rintro ⟨t, ht, hte⟩
      exact hne0 t ht (by rw [← hrc t ht, hte, hpx₀, hxy]; exact .inl rfl))
    (hψ.isInducing.tendsto_nhds_iff.2 (hpx₀.symm ▸ hgu.congr' (by
      filter_upwards [Ioo_mem_nhdsGT huw] with t ht using (hrc t ht).symm)))
    (tendsto_def.2 fun O hO => by
      obtain ⟨K, hK, hKO⟩ := mem_cocompact.1 hO
      have hq : D.toFun (d 2 s₀) ∈ (ψ '' K)ᶜ := fun h =>
        hball_rim (hψr ▸ image_subset_range _ _ h) (hfS ▸ ⟨_, hs₀, rfl⟩)
      filter_upwards [hgw.eventually_mem
        ((hK.image hψ.continuous).isClosed.isOpen_compl.mem_nhds hq), Ioo_mem_nhdsLT huw]
        with t ht htI
      exact hKO fun h => ht ⟨_, h, hrc t htI⟩)
  -- the disc off the cap and the arc, on the surface
  set U := ((d 1).rangeᶜ ∩ D.toFun ⁻¹' (f '' ball 0 1)) ∩ (d 2).rangeᶜ
  have hUo : IsOpen U :=
    (D.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      (d 1).isCompact_range.isClosed.isOpen_compl (hf.isOpenMap _ isOpen_ball)).inter
      (d 2).isCompact_range.isClosed.isOpen_compl
  have hUy : ∀ z ∈ U, z ∉ y.range := fun z hz h => hball_rim hz.1.2 (hfS ▸ ⟨z, h, rfl⟩)
  have hUd : ∀ z ∈ U, ∀ j, 2 ≤ j → j ≤ 2 * (n + 1) → z ∉ (d j).range := fun z hz j hj hjn h => by
    rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | h3
    · exact hz.2 h
    · exact disjoint_left.1 (hfd j h3 hjn) ⟨z, h, rfl⟩ (image_mono ball_subset_closedBall hz.1.2)
  have hUeq : U = (D.invFun ∘ ψ) '' (insert px (rc '' Ioo u w))ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨hz1, hzb⟩, hz2⟩
      obtain ⟨q, hq⟩ : D.toFun z ∈ range ψ := hψr ▸ hzb
      refine ⟨q, ?_, by rw [comp_apply, hq]; exact D.leftInvOn hz1⟩
      rintro (rfl | ⟨t, ht, rfl⟩)
      · exact D.mapsTo_toFun hz1
          (show D.toFun z ∈ D.centres by rw [← hq, hpx₀, hxy]; exact .inl rfl)
      · rw [hrc t ht] at hq
        exact hz2 (D.leftInvOn.injOn (h2off _ (hgI ht)) hz1 hq ▸ ⟨_, rfl⟩)
    · rintro ⟨q, hq, rfl⟩
      have hqb : ψ q ∈ f '' ball 0 1 := hψr ▸ mem_range_self q
      have hqc : ψ q ∉ D.centres := fun h => by
        rw [hxy] at h
        rcases h with h | h
        · exact hq (.inl (hψ.injective (h.trans hpx₀.symm)))
        · exact hy₀' ((mem_singleton_iff.1 h) ▸ hqb)
      have hz1 := D.mapsTo_invFun hqc
      refine ⟨⟨hz1, by rw [mem_preimage, comp_apply, D.rightInvOn hqc]; exact hqb⟩, ?_⟩
      rintro ⟨t, ht⟩
      obtain ⟨t', ht', htt⟩ := (d 2).periodic.exists_mem_Ico one_pos t s₁
      have hts : d 2 t' = D.invFun (ψ q) := htt.symm.trans ht
      have htI : t' ∈ Ioo s₁ (s₁ + 1) := ⟨ht'.1.lt_of_ne fun h => hz1 (hts ▸ h ▸ hs₁), ht'.2⟩
      have hqe : D.toFun (d 2 t') = ψ q := by rw [hts, D.rightInvOn hqc]
      obtain ⟨t'', ht'', rfl⟩ := hall t' htI (hqe ▸ hqb)
      exact hq (.inr ⟨t'', ht'', hψ.injective ((hrc t'' ht'').trans hqe)⟩)
  have hUc : IsPreconnected U := by
    rw [hUeq]
    refine hV.image _ (D.contMDiffOn_invFun.continuousOn.comp hψ.continuous.continuousOn ?_)
    intro q hq (h : ψ q ∈ D.centres)
    rw [hxy] at h
    rcases h with h | h
    · exact hq (.inl (hψ.injective (h.trans hpx₀.symm)))
    · exact hy₀' ((mem_singleton_iff.1 h) ▸ hψr ▸ mem_range_self q)
  -- a short segment to the first curve
  obtain ⟨δ, σ, hσ, hδl, hδi, hδ0, hδb⟩ := D.exists_disc (hxy ▸ .inl rfl : x₀ ∈ D.centres)
  have hbi := D.isAnnularBand_band
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, d 1 t₁ ∉ (d 2).range := by
    obtain ⟨t₀, -, ht₀u⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one
      (hd.ncard_inter 1 le_rfl (by omega))
    refine ⟨t₀ + 1 / 2, fun h => ?_⟩
    obtain ⟨m, hm⟩ := ht₀u _ h
    have : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  have hseg : Continuous fun s : ℝ => D.band (t₁, σ * s) :=
    hbi.contMDiff.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hδs : Continuous fun s : ℝ => δ (turnPolar (t₁, s)) :=
    hδl.contMDiff.continuous.comp (by unfold turnPolar; fun_prop)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      δ (turnPolar (t₁, s)) ∈ f '' ball 0 1 ∧ D.band (t₁, σ * s) ∉ (d 2).range :=
    ((hδs.tendsto 0).eventually_mem ((hf.isOpenMap _ isOpen_ball).mem_nhds (by
      rwa [show turnPolar (t₁, (0 : ℝ)) = 0 from norm_eq_zero.1 (by simp [norm_turnPolar]),
        hδ0]))).and
      ((hseg.tendsto 0).eventually_mem ((d 2).isCompact_range.isClosed.isOpen_compl.mem_nhds (by
        rw [mul_zero, D.band_core]
        exact ht₁)))
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  have hU : ∀ s ∈ Ioc (0 : ℝ) (ε / 2), D.band (t₁, σ * s) ∈ U := fun s hs => by
    obtain ⟨h1, h2⟩ := hεU (show dist s 0 < ε by
      rw [Real.dist_0_eq_abs, abs_of_pos hs.1]; linarith [hs.2])
    exact ⟨⟨fun ⟨t, ht⟩ => mul_ne_zero hσ hs.1.ne'
      (hbi.injective_mod (t₁, σ * s) (t, 0) (ht.symm.trans (D.band_core t).symm)).1,
      by rw [mem_preimage, hδb t₁ s hs.1]; exact h1⟩, h2⟩
  have hpU : p ∈ U := ⟨⟨hpx, hfp⟩, hp 2 (by omega) (by omega)⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.carrier
  obtain ⟨P, hP⟩ := (hUo.isConnected_iff_isPathConnected.1 ⟨⟨p, hpU⟩, hUc⟩).joinedIn p hpU
    _ (hU (ε / 2) ⟨half_pos hε, le_rfl⟩)
  set γ : ℝ → T.carrier := fun τ =>
    if τ ≤ 1 / 2 then P.extend (2 * τ) else D.band (t₁, σ * (ε * (1 - τ))) with hγ
  have hγc : Continuous γ := by
    refine Continuous.if_le (P.continuous_extend.comp (by fun_prop))
      (hseg.comp (show Continuous fun τ : ℝ => ε * (1 - τ) by fun_prop)) continuous_id
      continuous_const fun τ hτ => ?_
    rw [hτ, show (2 : ℝ) * (1 / 2) = 1 by norm_num, P.extend_one]
    ring_nf
  have hγU : ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∈ U := fun τ hτ => by
    simp only [hγ]
    split_ifs with h
    · rw [Path.extend_apply _ ⟨by linarith [hτ.1], by linarith⟩]
      exact hP _
    · exact hU _ ⟨mul_pos hε (by linarith [hτ.2]), by nlinarith⟩
  have hγ1 : γ 1 = d 1 t₁ := by
    simp only [hγ]
    rw [if_neg (by norm_num), sub_self, mul_zero, mul_zero, D.band_core]
  obtain ⟨r, v, hv⟩ := exists_path_of_arc he (γ := γ) hγc.continuousOn
    ((hγc.tendsto' 0 (e (0, 0)) (by simp [hγ, he0])).mono_left nhdsWithin_le_nhds)
    (fun τ hτ h => by
      have hz := hγU τ (Ioo_subset_Ico_self hτ)
      rw [hup, hlow] at h
      exact h.elim hz.1.1 (hUy _ hz))
    (by rw [hγ1, hup]; exact ⟨t₁, rfl⟩)
  refine ⟨r, v, fun t j hj hjn => ?_⟩
  rcases hv t with h | ⟨τ, hτ, h⟩ <;> rw [h]
  · rw [he0]
    exact hp j (by omega) hjn
  · rcases hτ.2.eq_or_lt with rfl | h1
    · rw [hγ1]
      rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | h3
      · exact ht₁
      · exact fun h => disjoint_left.1 (hd.disjoint 1 j le_rfl (by omega) hjn) ⟨t₁, rfl⟩ h
    · exact hUd _ (hγU τ ⟨hτ.1.le, h1⟩) j hj hjn

end BordismPresentation.Separating

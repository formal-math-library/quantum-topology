/-
The disc of the second parallel holds the point and one end of the cut.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.DiscSide

/-!
# A curve beside the first of a chain of full length

Let `y` cross the second curve of a chain of full length once and miss the others, and let no
connected set off `y` and the first curve join a point `p` to the third curve.  On the surface cut
along the first curve and capped, `y` bounds a disc which holds `p` and exactly one of the new
points and misses the later curves of the chain.

## Main results

* `BordismPresentation.Separating.exists_disc_about_point`.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology Manifold ContDiff

namespace BordismPresentation.Separating

variable {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {n : ℕ}
  {d : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}

omit [ConnectedSpace T.carrier] in
/-- A parameter of a single crossing inside the period after a parameter off the other curve. -/
theorem exists_crossing_mem_Ioo {γ δ : SimpleClosedCurve (𝓡 2) T.carrier}
    (h : (γ.range ∩ δ.range).ncard = 1) {s : ℝ} (hs : γ s ∉ δ.range) :
    ∃ u ∈ Ioo s (s + 1), γ u ∈ δ.range ∧ ∀ t ∈ Ioo s (s + 1), γ t ∈ δ.range → t = u := by
  obtain ⟨u, hu, huniq⟩ := SimpleClosedCurve.exists_param_of_ncard_eq_one h
  obtain ⟨v, hv, huv⟩ := γ.periodic.exists_mem_Ico one_pos u s
  have hvδ : γ v ∈ δ.range := huv ▸ hu
  have hsv : s < v := hv.1.lt_of_ne fun he => hs (he ▸ hvδ)
  refine ⟨v, ⟨hsv, hv.2⟩, hvδ, fun t ht htδ => ?_⟩
  obtain ⟨m, hm⟩ := huniq t htδ
  obtain ⟨k, hk⟩ := huniq v hvδ
  have h1 : ((-1 : ℤ) : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith [ht.1, hv.2]
  have h2 : ((m - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hsv]
  have : m = k := by
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  rw [hm, hk, this]

/-- **The disc.** -/
theorem exists_disc_about_point (hT : homTwoCard T.carrier = 2 ^ (2 * (n + 1)))
    (hd : IsTransverseChain d (2 * (n + 1))) {y : SimpleClosedCurve (𝓡 2) T.carrier}
    (hyt : y.IsTransverse (d 2)) (hy1 : (y.range ∩ (d 2).range).ncard = 1)
    (hyd : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → i ≠ 2 → Disjoint y.range (d i).range) {p : T.carrier}
    (hp : ∀ i, 1 ≤ i → i ≤ 2 * (n + 1) → p ∉ (d i).range) (hpy : p ∉ y.range)
    (hout : 1 ≤ n →
      Disjoint (connectedComponentIn ((d 1).range ∪ y.range)ᶜ p) (d 3).range)
    (D : (d 1).CutAndCap) :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → D.surface.carrier) (x₀ y₀ : D.surface.carrier),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f ∧
      f '' sphere 0 1 = D.toFun '' y.range ∧ D.centres = {x₀, y₀} ∧ x₀ ≠ y₀ ∧
      x₀ ∈ f '' ball 0 1 ∧ y₀ ∉ f '' closedBall 0 1 ∧ D.toFun p ∈ f '' ball 0 1 ∧
      ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) → Disjoint (D.toFun '' (d i).range) (f '' closedBall 0 1) := by
  have h12 := hd.isTransverse 1 le_rfl (by omega)
  have hconn := T.isConnected_compl_of_isTransverse h12 (hd.ncard_inter 1 le_rfl (by omega))
  have := D.connectedSpace_surface hconn
  have hT₁ := D.homTwoCard_surface (n := n) hconn hT
  have hoff : ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) → (d i).range ⊆ (d 1).rangeᶜ := fun i h3 hi =>
    subset_compl_iff_disjoint_right.2 (hd.disjoint 1 i le_rfl (by omega) hi).symm
  have hyoff : y.range ⊆ (d 1).rangeᶜ :=
    subset_compl_iff_disjoint_right.2 (hyd 1 le_rfl (by omega) (by omega))
  obtain ⟨A, hA, hAr⟩ := D.exists_curve_toFun y hyoff
  have hcA : ∀ z ∈ D.centres, z ∉ A.range := fun z hz hzA => by
    rw [hAr] at hzA
    obtain ⟨w, hw, rfl⟩ := hzA
    exact D.mapsTo_toFun (hyoff hw) hz
  -- the later curves
  classical
  have hex : ∀ i, ∃ δ : SimpleClosedCurve (𝓡 2) D.surface.carrier, 1 ≤ i ∧ i ≤ 2 * n →
      (∀ t, δ t = D.toFun (d (i + 2) t)) ∧ δ.range = D.toFun '' (d (i + 2)).range := fun i => by
    by_cases hi : 1 ≤ i ∧ i ≤ 2 * n
    · exact (D.exists_curve_toFun _ (hoff (i + 2) (by omega) (by omega))).imp fun _ h _ => h
    · exact ⟨A, fun h => absurd h hi⟩
  choose d₁ hd₁ using hex
  have himg : ∀ {P Q : Set T.carrier}, P ⊆ (d 1).rangeᶜ → Q ⊆ (d 1).rangeᶜ → Disjoint P Q →
      Disjoint (D.toFun '' P) (D.toFun '' Q) := fun hP hQ h => disjoint_iff_inter_eq_empty.2 <| by
    rw [← D.leftInvOn.injOn.image_inter hP hQ, h.inter_eq, image_empty]
  have hchain : IsTransverseChain d₁ (2 * n) := by
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i j h1 h2 h3 => ?_⟩
    · exact SimpleClosedCurve.CutAndCap.isTransverse_toFun
        (hd.isTransverse (i + 2) (by omega) (by omega))
        (hoff _ (by omega) (by omega)) (hoff _ (by omega) (by omega))
        (hd₁ i ⟨h1, by omega⟩).1 (hd₁ (i + 1) ⟨by omega, h2⟩).1
    · rw [(hd₁ i ⟨h1, by omega⟩).2, (hd₁ (i + 1) ⟨by omega, h2⟩).2,
        SimpleClosedCurve.CutAndCap.ncard_inter_image_toFun (hoff _ (by omega) (by omega))
          (hoff _ (by omega) (by omega))]
      exact hd.ncard_inter (i + 2) (by omega) (by omega)
    · rw [(hd₁ i ⟨h1, by omega⟩).2, (hd₁ j ⟨by omega, h3⟩).2]
      exact himg (hoff _ (by omega) (by omega)) (hoff _ (by omega) (by omega))
        (hd.disjoint _ _ (by omega) (by omega) (by omega))
  have hAd : ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) → Disjoint A.range (D.toFun '' (d i).range) :=
    fun i h1 h2 => hAr ▸ himg hyoff (hoff i h1 h2) (hyd i (by omega) h2 (by omega))
  have hpx : p ∉ (d 1).range := hp 1 le_rfl (by omega)
  have hpA : D.toFun p ∉ A.range := by
    rw [hAr, D.leftInvOn.injOn.mem_image_iff hyoff hpx]
    exact hpy
  have hrim : ∀ {f : EuclideanSpace ℝ (Fin 2) → D.surface.carrier} {z},
      f '' sphere 0 1 = A.range → z ∉ A.range → z ∉ f '' ball 0 1 → z ∉ f '' closedBall 0 1 :=
    fun hfS hz hzb h => by
      rw [← ball_union_sphere, image_union, hfS] at h
      exact h.elim hzb hz
  -- a chart with the point inside
  obtain ⟨f, hf, hfi, hfS, hfp, hfd⟩ : ∃ f : EuclideanSpace ℝ (Fin 2) → D.surface.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f ∧ f '' sphere 0 1 = A.range ∧
      D.toFun p ∈ f '' ball 0 1 ∧
      ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) →
        Disjoint (D.toFun '' (d i).range) (f '' closedBall 0 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- the sphere
      obtain ⟨h⟩ := nonempty_homeomorph_sphere_of_hasEulerChar (S := D.surface)
        (by simpa using ClosedOrientedManifold.hasEulerChar_of_homTwoCard hT₁)
      have hplane : ∀ z, Nonempty (ℂ ≃ₜ ↥(({z} : Set D.surface.carrier)ᶜ)) := fun z => by
        set σ := h.toOpenPartialHomeomorph.trans (Sphere2.complexChart (h z)) with hσ
        have hsrc : σ.source = ({z} : Set D.surface.carrier)ᶜ := by
          ext x
          simp [hσ, Sphere2.complexChart_source, h.injective.eq_iff]
        have htgt : σ.target = univ := by
          ext x
          simp [hσ, Sphere2.complexChart_target]
        exact ⟨(((Homeomorph.setCongr hsrc).symm.trans σ.toHomeomorphSourceTarget).trans
          ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ ℂ))).symm⟩
      obtain ⟨Θ⟩ := hplane (D.disc₁ 0)
      obtain ⟨f, hf, hfi, hfS, -⟩ := exists_planeChart_subset A isOpen_compl_singleton Θ
        fun z hz h => hcA _ (.inl rfl) (h ▸ hz)
      by_cases hin : D.toFun p ∈ f '' ball 0 1
      · exact ⟨f, hf, hfi, hfS, hin, fun i h1 h2 => by omega⟩
      have h0 : f 0 ∈ f '' ball 0 1 := ⟨0, mem_ball_self one_pos, rfl⟩
      have h0A : f 0 ∉ A.range := fun h => by
        rw [← hfS] at h
        obtain ⟨w, hw, hwe⟩ := h
        exact sphere_disjoint_ball.le_bot ⟨hw, hfi hwe ▸ mem_ball_self one_pos⟩
      obtain ⟨Θ'⟩ := hplane (f 0)
      obtain ⟨f', hf', hfi', hfS', hsub⟩ := exists_planeChart_subset A isOpen_compl_singleton Θ'
        fun z hz h => h0A (h ▸ hz)
      refine ⟨f', hf', hfi', hfS', ?_, fun i h1 h2 => by omega⟩
      by_contra hin'
      -- the first disc is outside the second, and so would be the rest
      have hO := isPreconnected_compl_closedBall hf hfi hfS
      have hU : IsOpen (f' '' ball 0 1) := hf'.isOpenMap _ isOpen_ball
      have hK : IsOpen (f' '' closedBall 0 1)ᶜ :=
        ((isCompact_closedBall _ _).image hf'.contMDiff.continuous).isClosed.isOpen_compl
      have hUK : Disjoint (f' '' ball 0 1) (f' '' closedBall 0 1)ᶜ :=
        disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
      have hcov : A.rangeᶜ ⊆ f' '' ball 0 1 ∪ (f' '' closedBall 0 1)ᶜ := fun z hz =>
        (em (z ∈ f' '' ball 0 1)).imp_right fun h => hrim hfS' hz h
      have hoffA : ∀ {z}, z ∈ f '' ball 0 1 → z ∉ A.range := fun {z} hz h => by
        rw [← hfS] at h
        obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨w', hw', hwe⟩ := hz
        exact sphere_disjoint_ball.le_bot ⟨hw, hfi hwe ▸ hw'⟩
      have hball : f '' ball 0 1 ⊆ (f' '' closedBall 0 1)ᶜ :=
        (isPreconnected_ball.image f hf.contMDiff.continuous.continuousOn
          ).subset_right_of_subset_union hU hK hUK (fun z hz => hcov (hoffA hz))
          ⟨f 0, h0, fun h => hsub h rfl⟩
      have hrest : (f '' closedBall 0 1)ᶜ ⊆ (f' '' closedBall 0 1)ᶜ :=
        hO.subset_right_of_subset_union hU hK hUK
          (fun z hz => hcov fun h => hz (image_mono sphere_subset_closedBall (hfS ▸ h)))
          ⟨_, hrim hfS hpA hin, hrim hfS' hpA hin'⟩
      have h1 : f' 0 ∉ A.range := fun h => by
        rw [← hfS'] at h
        obtain ⟨w, hw, hwe⟩ := h
        exact sphere_disjoint_ball.le_bot ⟨hw, hfi' hwe ▸ mem_ball_self one_pos⟩
      have h2 : f' 0 ∈ f' '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      by_cases h3 : f' 0 ∈ f '' ball 0 1
      · exact hball h3 h2
      · exact hrest (hrim hfS h1 h3) h2
    · -- the complement of the chain is a plane
      obtain ⟨Θ⟩ := hchain.nonempty_homeomorph_complex hn hT₁
      obtain ⟨f, hf, hfi, hfS, hsub⟩ := exists_planeChart_subset A
        (IsTransverseChain.isCompact_support _).isClosed.isOpen_compl Θ fun z hz h => by
          obtain ⟨i, h1, h2, hi⟩ := mem_chainSupport.1 h
          exact disjoint_left.1 (hAd (i + 2) (by omega) (by omega)) hz
            ((hd₁ i ⟨h1, h2⟩).2 ▸ hi)
      have hfd : ∀ i, 3 ≤ i → i ≤ 2 * (n + 1) →
          Disjoint (D.toFun '' (d i).range) (f '' closedBall 0 1) := fun i h1 h2 =>
        disjoint_left.2 fun z hz hzf => hsub hzf (mem_chainSupport.2 ⟨i - 2, by omega, by omega, by
          rw [(hd₁ (i - 2) ⟨by omega, by omega⟩).2, Nat.sub_add_cancel (by omega)]
          exact hz⟩)
      refine ⟨f, hf, hfi, hfS, ?_, hfd⟩
      by_contra hin
      have hO : IsOpen (f '' closedBall 0 1)ᶜ :=
        ((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed.isOpen_compl
      have hW := isPreconnected_open_diff_finite hO (isPreconnected_compl_closedBall hf hfi hfS)
        ((finite_singleton (D.disc₂ 0)).insert (D.disc₁ 0))
      have hWc : (f '' closedBall 0 1)ᶜ \ D.centres ⊆ D.centresᶜ := fun z hz => hz.2
      have hpc : D.toFun p ∉ D.centres := D.mapsTo_toFun hpx
      have hWsub : D.invFun '' ((f '' closedBall 0 1)ᶜ \ D.centres) ⊆
          ((d 1).range ∪ y.range)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ (h | h)
        · exact D.mapsTo_invFun hz.2 h
        · exact hz.1 (image_mono sphere_subset_closedBall (hfS ▸ hAr ▸ ⟨_, h, D.rightInvOn hz.2⟩))
      have hpW : p ∈ D.invFun '' ((f '' closedBall 0 1)ᶜ \ D.centres) :=
        ⟨_, ⟨hrim hfS hpA hin, hpc⟩, D.leftInvOn hpx⟩
      have h3 : d 3 0 ∈ (d 3).range := ⟨0, rfl⟩
      have h3' := hoff 3 le_rfl (by omega) h3
      exact disjoint_left.1 (hout hn)
        ((hW.image _ (D.contMDiffOn_invFun.continuousOn.mono hWc)).subset_connectedComponentIn
          hpW hWsub ⟨_, ⟨fun h => disjoint_left.1 (hfd 3 le_rfl (by omega)) ⟨_, h3, rfl⟩ h,
            D.mapsTo_toFun h3'⟩, D.leftInvOn h3'⟩) h3
  -- the crossing with the second curve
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
  obtain ⟨b₀, hb₀, -, hb₀c, hb₀1, -⟩ := y.exists_band_off_two (γ := d 1) (γ' := d 1)
    (hyd 1 le_rfl (by omega) (by omega)) (hyd 1 le_rfl (by omega) (by omega))
  have hB₀ := SimpleClosedCurve.CutAndCap.isAnnularBand_toFun_comp (c := D) hb₀ hb₀1
  have hBc : range (fun x => (D.toFun ∘ b₀) (x, 0)) = f '' sphere 0 1 := by
    rw [hfS, show A.range = range fun t => A t from rfl]
    exact congrArg range (funext fun t => by rw [hA]; exact congrArg D.toFun (hb₀c t))
  have ht0 : (hb₀.parallel 0).IsTransverse (d 2) := by
    have hfun : (hb₀.parallel 0).toFun = y.toFun := funext hb₀c
    unfold SimpleClosedCurve.IsTransverse SimpleClosedCurve.velocity at hyt ⊢
    rw [hfun]
    exact hyt
  obtain ⟨k, hk, hk'⟩ := hb₀.exists_side_of_transverse ht0 (s := s₀)
    (hs₀.elim fun t ht => ⟨t, (hb₀c t).trans ht⟩)
  have hlift : ∀ (c : Bool) (t : ℝ), (d 2 t ∈ range b₀ ∧
      0 < coreSide c * bandHeight b₀ (d 2 t)) →
      ∃ q : ℝ × ℝ, D.toFun (d 2 t) = (D.toFun ∘ b₀) q ∧ 0 < coreSide c * q.2 := by
    rintro c t ⟨⟨q, hq⟩, h⟩
    rw [← hq, hb₀.bandHeight_apply] at h
    exact ⟨q, congrArg D.toFun hq.symm, h⟩
  have hoffc : ∀ z ∈ D.centres, z ∉ f '' sphere 0 1 := fun z hz => hfS ▸ hcA z hz
  have hsplit : a ∈ f '' ball 0 1 ↔ a' ∉ f '' ball 0 1 :=
    ends_mem_iff_of_crossing hf hfi hB₀ hBc hs₀I
      (D.contMDiffOn_toFun.continuousOn.comp (d 2).contMDiff_toFun.continuous.continuousOn
        fun t ht => h2off t ht)
      (fun t ht hne h => by
        rw [hfS, hAr, comp_apply, D.leftInvOn.injOn.mem_image_iff hyoff (h2off t ht)] at h
        exact hne (hs₀u t ht h))
      (hk.mono fun t => hlift k t) (hk'.mono fun t => hlift _ t) hra hla'
      (hoffc a (haa ▸ .inl rfl)) (hoffc a' (haa ▸ .inr rfl))
  by_cases ha : a ∈ f '' ball 0 1
  · exact ⟨f, a, a', hf, hfi, by rw [hfS, hAr], haa, hane, ha,
      hrim hfS (hcA a' (haa ▸ .inr rfl)) (hsplit.1 ha), hfp, hfd⟩
  · exact ⟨f, a', a, hf, hfi, by rw [hfS, hAr], haa.trans (pair_comm _ _), hane.symm,
      by_contra fun h => ha (hsplit.2 h), hrim hfS (hcA a (haa ▸ .inl rfl)) ha, hfp, hfd⟩

end BordismPresentation.Separating

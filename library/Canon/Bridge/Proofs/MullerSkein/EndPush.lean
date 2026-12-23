import Canon.Bridge.Proofs.MullerSkein.EndGerm

/-!
# A simple arc with its two ends twisted apart

The two ends of a simple arc between marked points are twisted in their boxes. Where both ends
lie at one point the lower one is twisted down and the upper one up, so the arc stays simple all
the time; the last arc leaves the boundary transversally, the lower end before the upper one.

## Main results

* `Canon.MarkedSurface.exists_pushed`: the family of arcs.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open BoundaryBox BoundaryBox.EndGerm

variable {S : MarkedSurface}

/-- A simple arc between marked points, with germs at its ends of which the end `lo` is the lower
one where they share a point, is the start of a smooth family of simple arcs with the same ends
whose last arc leaves transversally, the end `lo` first. -/
theorem exists_pushed (hS : S.BoundaryMarked) (B : ∀ p : S.marked, BoundaryBox S p.1)
    (hB : Pairwise fun p q : S.marked => Disjoint (B p).nbhd (B q).nbhd)
    {γ : ℝ → S.carrier} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true γ t ≠ 0)
    (hinj : InjOn γ (Ioo 0 1))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.boundary ↔ t = 0 ∨ t = 1)
    (hmk : ∀ b, γ (endParam b) ∈ S.marked)
    (g : ∀ b, (B ⟨_, hmk b⟩).EndGerm fun τ => γ (fromEndTime b τ)) (lo : Bool)
    (hord : γ 0 = γ 1 → ∀ᶠ r in 𝓝[>] 0, (g lo).G r < (g (!lo)).G r) :
    ∃ Γ : ℝ → ℝ → S.carrier,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => Γ x.1 x.2) (univ ×ˢ Icc 0 1) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (Γ u) t ≠ 0) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, Γ u t ∈ S.boundary ↔ t = 0 ∨ t = 1) ∧
      (∀ u, InjOn (Γ u) (Ioo 0 1)) ∧
      (∀ u b, Γ u (endParam b) = γ (endParam b)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Γ 0 t = γ t) ∧
      (∀ b, endVelocity S (Γ 1) b 0 ≠ 0) ∧
      (γ 0 = γ 1 → IsPositiveFrame (γ 0) (endVelocity S (Γ 1) lo) (endVelocity S (Γ 1) (!lo))) := by
  classical
  set pt : Bool → S.marked := fun b => ⟨γ (endParam b), hmk b⟩
  -- the curve away from the two windows
  set K : Set S.carrier := γ '' {t ∈ Icc (0 : ℝ) 1 | ∀ b, (g b).width ≤ fromEndTime b t} with hKdef
  have hKc : IsClosed K :=
    ((isCompact_Icc.of_isClosed_subset (by
      refine isClosed_Icc.inter ?_
      show IsClosed {t : ℝ | ∀ b, (g b).width ≤ fromEndTime b t}
      simp only [ofPred_forall]
      exact isClosed_iInter fun b => isClosed_le continuous_const
        (contDiff_fromEndTime b).continuous) fun t ht => ht.1).image_of_continuousOn
          (hγ.continuousOn.mono fun t ht => ht.1)).isClosed
  have hKp : ∀ b, γ (endParam b) ∉ K := by
    rintro b ⟨t, ⟨ht, hw⟩, e⟩
    have h : γ t ∈ S.boundary := e ▸ hS (hmk b)
    rcases (hbd t ht).1 h with rfl | rfl
    · exact absurd (hw false) (not_le.2 (g false).width_pos)
    · exact absurd (by simpa using hw true) (not_le.2 (g true).width_pos)
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧ (∀ b, ρ < ‖(B (pt b)).coord
      (γ (fromEndTime b (g b).width))‖) ∧
      (∀ b, ∀ x ∈ (B (pt b)).nbhd, ‖(B (pt b)).coord x‖ < ρ → x ∉ K) ∧
      (γ 0 = γ 1 → ∀ r ∈ Ioc 0 ρ, (g lo).G r < (g (!lo)).G r) := by
    refine ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and ?_
    refine (eventually_all.2 fun b => ?_).and ((eventually_all.2 fun b => ?_).and ?_)
    · exact (eventually_lt_nhds ((g b).norm_pos ⟨(g b).width_pos, le_rfl⟩)).filter_mono
        nhdsWithin_le_nhds
    · set C := B (pt b)
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C.coord '' C.nbhd :=
        ⟨(pt b).1, C.mem_nbhd, C.coord_self⟩
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
        ((C.contMDiffOn_point.continuousOn 0 h0).preimage_mem_nhdsWithin
          (hKc.isOpen_compl.mem_nhds (by rw [C.point_zero]; exact hKp b)))
      filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with ρ hρ x hx hxρ
      have := hsub ⟨mem_ball_zero_iff.2 (hxρ.trans hρ), mem_image_of_mem _ hx⟩
      rwa [mem_preimage, C.point_coord x hx] at this
    · by_cases h : γ 0 = γ 1
      · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hord h)
        filter_upwards [(eventually_le_nhds hu).filter_mono nhdsWithin_le_nhds] with ρ hρ _ r hr
        exact hsub ⟨hr.1, hr.2.trans hρ⟩
      · exact .of_forall fun ρ h' => absurd h' h
  obtain ⟨ρ, ⟨hρ1, hρw, hρK, hρG⟩, hρ⟩ := (hev.and eventually_mem_nhdsWithin).exists
  rw [mem_Ioi] at hρ
  set σ : Bool → ℝ := fun b => if b = lo then -(1 / 2) else 1 / 2
  have hσ : ∀ b, |σ b| < 1 := fun b => by simp only [σ]; split_ifs <;> norm_num
  have hδ : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun τ => γ (fromEndTime b τ)) (Icc 0 1) := fun b =>
    hγ.comp (contMDiff_iff_contDiff.2 (contDiff_fromEndTime b)).contMDiffOn
      fun τ hτ => fromEndTime_mem hτ
  have hvδ : ∀ b, ∀ τ ∈ Icc (0 : ℝ) 1,
      curveVelocityWithin S true (fun τ => γ (fromEndTime b τ)) τ ≠ 0 := fun b τ hτ => by
    cases b
    · exact hv τ hτ
    · show curveVelocityWithin S true (fun τ => γ (1 - τ)) τ ≠ 0
      rw [curveVelocityWithin_reverse hτ
        (hγ.mdifferentiableOn (by simp) _ (fromEndTime_mem (b := true) hτ)), neg_ne_zero]
      exact hv _ (fromEndTime_mem (b := true) hτ)
  have hbδ : ∀ b, ∀ τ ∈ Icc (0 : ℝ) (3 / 4), γ (fromEndTime b τ) ∈ S.boundary ↔ τ = 0 := by
    intro b τ hτ
    rw [hbd _ (fromEndTime_mem ⟨hτ.1, hτ.2.trans (by norm_num)⟩)]
    cases b <;> simp only [fromEndTime_false, fromEndTime_true] <;>
      exact ⟨fun h => by rcases h with h | h <;> linarith [hτ.1, hτ.2],
        fun h => by subst h; simp⟩
  set P : Bool → ℝ → ℝ → S.carrier := fun b u t =>
    (g b).push (σ b) ρ u (fromEndTime b t) with hP
  set Γ : ℝ → ℝ → S.carrier := fun u t => if t ≤ 1 / 2 then P false u t else P true u t with hΓ
  have hPout : ∀ b u t, (g b).width ≤ fromEndTime b t → P b u t = γ t := fun b u t h => by
    simp only [P, BoundaryBox.EndGerm.push, if_neg (not_lt.2 h), fromEndTime_fromEndTime]
  have hΓP : ∀ u t b, fromEndTime b t ≤ 3 / 4 → Γ u t = P b u t := by
    intro u t b h
    have := (g false).width_le
    have := (g true).width_le
    simp only [Γ]
    split_ifs with h' <;> cases b <;> simp only [fromEndTime_false, fromEndTime_true] at h
    · rfl
    · rw [hPout false u t (by simp only [fromEndTime_false]; linarith),
        hPout true u t (by simp only [fromEndTime_true]; linarith)]
    · rw [hPout false u t (by simp only [fromEndTime_false]; linarith),
        hPout true u t (by simp only [fromEndTime_true]; linarith)]
    · rfl
  have hcover : ∀ t : ℝ, ∃ b, fromEndTime b t < 3 / 4 := fun t => by
    rcases lt_or_ge t (3 / 4) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by simp only [fromEndTime_true]; linarith⟩
  have hPsm : ∀ b, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun x : ℝ × ℝ => P b x.1 x.2)
      (univ ×ˢ Icc 0 1) := fun b =>
    ((g b).contMDiffOn_push (hσ b) hρ (hρw b) hρ1 (hδ b)).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        ((contDiff_fromEndTime b).comp contDiff_snd))).contMDiffOn
      fun x hx => ⟨mem_univ _, fromEndTime_mem hx.2⟩
  have hPu : ∀ b u, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ((g b).push (σ b) ρ u) (Icc 0 1) := fun b u =>
    ((g b).contMDiffOn_push (hσ b) hρ (hρw b) hρ1 (hδ b)).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)).contMDiffOn
      fun x hx => ⟨mem_univ u, hx⟩
  -- velocities
  have hvel : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, fromEndTime b t < 3 / 4 →
      curveVelocityWithin S true (Γ u) t = curveVelocityWithin S true (P b u) t := by
    intro u t ht b h
    have he : Γ u =ᶠ[𝓝[Icc 0 1] t] P b u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt
        (contDiff_fromEndTime b).continuous continuous_const).mem_nhds h)] with x hx
      exact hΓP u x b (le_of_lt hx)
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Γ u) (Icc 0 1) t (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (P b u) (Icc 0 1) t (1 : ℝ)
    rw [he.mfderivWithin_eq (hΓP u t b h.le)]
    rfl
  have hend : ∀ b, endVelocity S (Γ 1) b =
      curveVelocityWithin S true ((g b).push (σ b) ρ 1) 0 := by
    intro b
    cases b
    · show (1 : ℝ) • curveVelocityWithin S true (Γ 1) (endParam false) = _
      rw [one_smul]
      exact hvel 1 0 (left_mem_Icc.2 zero_le_one) false (by norm_num)
    · have h := endVelocity_reverse (c := (g true).push (σ true) ρ 1) true
        ((hPu true 1).mdifferentiableOn (by simp) _ (by simp [endParam]))
      have e : endVelocity S (Γ 1) true =
          endVelocity S (fun u => (g true).push (σ true) ρ 1 (1 - u)) true := by
        show (-1 : ℝ) • curveVelocityWithin S true (Γ 1) (endParam true) =
          (-1 : ℝ) • curveVelocityWithin S true (fun u => (g true).push (σ true) ρ 1 (1 - u))
            (endParam true)
        congr 1
        exact hvel 1 1 (right_mem_Icc.2 zero_le_one) true (by simp)
      rw [e, h]
      exact one_smul ℝ _
  have hcoord : ∀ b, differential (𝓡∂ 2) (𝓡 2) (B (pt b)).coord (γ (endParam b))
      (endVelocity S (Γ 1) b) = (g b).scaled (σ b) 1 0 := fun b => by
    rw [hend b]
    exact (g b).coord_velocity_push (hσ b) hρ (hρw b) hρ1 (hδ b)
  have hQ : ∀ b, 0 < (g b).scaled (σ b) 1 0 0 ∧ (g b).scaled (σ b) 1 0 ∈ HalfPolar.domain ∧
      HalfPolar.slope ((g b).scaled (σ b) 1 0) =
        HalfPolar.slope ((g b).q 0) / 2 + σ b / 2 := fun b => by
    have hd := (g b).mem_domain 0 ⟨le_rfl, (g b).width_pos.le⟩
    refine ⟨HalfPolar.twist_apply_zero_pos hd (g b).q_nonneg (hσ b)
      ⟨by simp [Real.smoothTransition.one], by rw [Real.smoothTransition.one]; norm_num⟩,
      HalfPolar.twist_mem_domain hd, ?_⟩
    rw [BoundaryBox.EndGerm.scaled, HalfPolar.slope_twist hd, Real.smoothTransition.one]
    ring
  refine ⟨Γ, fun x hx => ?_, fun u t ht h0 => ?_, fun u t ht => ?_, fun u => ?_, fun u b => ?_,
    fun t ht => ?_, fun b h0 => ?_, fun hloop => ?_⟩
  · -- smoothness
    obtain ⟨b, hb⟩ := hcover x.2
    refine ((hPsm b) x hx).congr_of_eventuallyEq ?_ (hΓP x.1 x.2 b hb.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt ((contDiff_fromEndTime b).continuous.comp
      continuous_snd) continuous_const).mem_nhds hb)] with y hy
    exact hΓP y.1 y.2 b (le_of_lt hy)
  · -- velocity
    obtain ⟨b, hb⟩ := hcover t
    rw [hvel u t ht b hb] at h0
    have h := (g b).velocity_push_ne_zero (hσ b) hρ (hρw b) hρ1 (hδ b) (hvδ b) u
      (fromEndTime_mem (b := b) ht)
    cases b
    · exact h h0
    · have e := curveVelocityWithin_reverse (c := (g true).push (σ true) ρ u) ht
        ((hPu true u).mdifferentiableOn (by simp) _ (fromEndTime_mem (b := true) ht))
      exact h (neg_eq_zero.1 (e.symm.trans h0))
  · -- boundary
    obtain ⟨b, hb⟩ := hcover t
    rw [hΓP u t b hb.le]
    refine ((g b).push_mem_boundary_iff (hσ b) hρ hρ1 (hbδ b) u
      ⟨(fromEndTime_mem ht).1, hb.le⟩).trans ?_
    cases b <;> simp only [fromEndTime_false, fromEndTime_true] at hb ⊢ <;>
      exact ⟨fun h => by first | exact .inl h | exact .inr (by linarith),
        fun h => by rcases h with h | h <;> linarith⟩
  · -- injectivity
    have hzone : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∃ b, fromEndTime b t ∈ Ioo 0 (g b).width ∧ ‖(B (pt b)).coord (γ t)‖ < ρ ∧
          Γ u t ∈ (B (pt b)).nbhd ∧ (B (pt b)).coord (Γ u t) =
            HalfPolar.twist (σ b) (fun r => amount ρ (u, r)) ((B (pt b)).coord (γ t))) ∨
        (Γ u t = γ t ∧ ∀ b, γ t ∈ (B (pt b)).nbhd → ρ ≤ ‖(B (pt b)).coord (γ t)‖) := by
      intro t ht
      by_cases hw : ∃ b, fromEndTime b t < (g b).width
      · obtain ⟨b, hb⟩ := hw
        have hb0 : 0 < fromEndTime b t := by
          cases b <;> simp only [fromEndTime_false, fromEndTime_true] <;> linarith [ht.1, ht.2]
        have hmem : γ t ∈ (B (pt b)).nbhd := by
          simpa using (g b).mem _ ⟨hb0.le, hb.le⟩
        have hb34 : fromEndTime b t ≤ 3 / 4 := by linarith [(g b).width_le]
        rcases lt_or_ge ‖(B (pt b)).coord (γ t)‖ ρ with hr | hr
        · obtain ⟨h1, h2⟩ := (g b).coord_push (hσ b) hρ hρ1 u ⟨hb0.le, hb⟩
          simp only [fromEndTime_fromEndTime] at h2
          exact .inl ⟨b, ⟨hb0, hb⟩, hr, (hΓP u t b hb34) ▸ h1, (hΓP u t b hb34) ▸ h2⟩
        · refine .inr ⟨(hΓP u t b hb34).trans ?_, fun b' hb' => ?_⟩
          · rw [hP]
            simp only [(g b).push_of_le hρ u hb0 fun _ => by simpa using hr,
              fromEndTime_fromEndTime]
          · rcases eq_or_ne (pt b') (pt b) with e | e
            · rwa [e]
            · exact absurd hmem (Set.disjoint_left.1 (hB e) hb')
      · push Not at hw
        obtain ⟨b, hb⟩ := hcover t
        exact .inr ⟨(hΓP u t b hb.le).trans (hPout b u t (hw b)), fun b' hb' => not_lt.1 fun h =>
          hρK b' _ hb' h ⟨t, ⟨Ioo_subset_Icc_self ht, hw⟩, rfl⟩⟩
    intro t ht t' ht' e
    rcases hzone t ht with ⟨b, hb, hr, hn, hc⟩ | ⟨h1, h2⟩ <;>
      rcases hzone t' ht' with ⟨b', hb', hr', hn', hc'⟩ | ⟨h1', h2'⟩
    · rw [← e] at hn' hc'
      have hpt : pt b' = pt b := by_contra fun hne => Set.disjoint_left.1 (hB hne) hn' hn
      rw [hpt] at hc' hr'
      rw [hc] at hc'
      have hnorm : ‖(B (pt b)).coord (γ t)‖ = ‖(B (pt b)).coord (γ t')‖ := by
        simpa using congrArg norm hc'
      rcases eq_or_ne b b' with rfl | hbb
      · have := (g b).strictMono.injOn (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self hb')
          (by simpa using hnorm)
        simpa using congrArg (fromEndTime b) this
      have hloop : γ 0 = γ 1 := by
        have := congrArg Subtype.val hpt
        cases b <;> cases b' <;> simp [pt, endParam] at this hbb <;>
          first | exact this | exact this.symm
      -- the slopes differ
      have hd : (B (pt b)).coord (γ t) ∈ HalfPolar.domain := by
        simpa using (g b).coord_mem_domain ⟨hb.1, hb.2.le⟩
      have hd' : (B (pt b)).coord (γ t') ∈ HalfPolar.domain := by
        rw [← hpt]
        simpa using (g b').coord_mem_domain ⟨hb'.1, hb'.2.le⟩
      have hs : HalfPolar.slope ((B (pt b)).coord (γ t)) =
          (g b).G ‖(B (pt b)).coord (γ t)‖ := by
        simpa using (g b).slope_eq _ ⟨hb.1, hb.2.le⟩
      have hs' : HalfPolar.slope ((B (pt b)).coord (γ t')) =
          (g b').G ‖(B (pt b)).coord (γ t')‖ := by
        rw [← hpt]
        simpa using (g b').slope_eq _ ⟨hb'.1, hb'.2.le⟩
      have h := congrArg HalfPolar.slope hc'
      rw [HalfPolar.slope_twist hd, HalfPolar.slope_twist hd', hs, hs', ← hnorm] at h
      set r := ‖(B (pt b)).coord (γ t)‖
      have hlt := hρG hloop r ⟨norm_pos_iff.2 (HalfPolar.ne_zero hd), hr.le⟩
      have hA := amount_mem ρ (u, r)
      exfalso
      rcases eq_or_ne b lo with rfl | hbl
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp at hbb ⊢
        simp only [σ, if_pos, if_neg (show ¬(!b) = b by cases b <;> simp)] at h
        nlinarith [hA.1, hA.2]
      · obtain rfl : b = !lo := by cases b <;> cases lo <;> simp at hbl ⊢
        obtain rfl : b' = lo := by cases b' <;> cases lo <;> simp at hbb ⊢
        simp only [σ, if_pos, if_neg hbl] at h
        nlinarith [hA.1, hA.2]
    · refine absurd (h2' b (by rw [← h1', ← e]; exact hn)) (not_le.2 ?_)
      rw [← h1', ← e, hc, HalfPolar.norm_twist]
      exact hr
    · refine absurd (h2 b' (by rw [← h1, e]; exact hn')) (not_le.2 ?_)
      rw [← h1, e, hc', HalfPolar.norm_twist]
      exact hr'
    · exact hinj ht ht' (by rw [← h1, ← h1', e])
  · -- ends
    rw [hΓP u _ b (by cases b <;> norm_num [endParam])]
    simp only [P, ← fromEndTime_zero, fromEndTime_fromEndTime]
    exact (g b).push_zero (hσ b) hρ hρ1 u
  · -- time zero
    obtain ⟨b, hb⟩ := hcover t
    rw [hΓP 0 t b hb.le]
    simp only [P, (g b).push_time_zero (fromEndTime_mem (b := b) ht).1, fromEndTime_fromEndTime]
  · refine (hQ b).1.ne' ?_
    rw [← hcoord b]
    exact ((B (pt b)).differential_zero_iff (B (pt b)).mem_nbhd (hS (hmk b)) _).2 h0
  · have hpt : pt (!lo) = pt lo := Subtype.ext (by cases lo <;> simp [pt, endParam, hloop])
    have hp0 : γ 0 = γ (endParam lo) := by cases lo <;> simp [endParam, hloop]
    have h' : differential (𝓡∂ 2) (𝓡 2) (B (pt lo)).coord (γ (endParam lo))
        (endVelocity S (Γ 1) (!lo)) = (g (!lo)).scaled (σ (!lo)) 1 0 := by
      have key : ∀ p, p = pt (!lo) → differential (𝓡∂ 2) (𝓡 2) (B p).coord p.1
          (endVelocity S (Γ 1) (!lo)) = (g (!lo)).scaled (σ (!lo)) 1 0 := by
        rintro p rfl
        exact hcoord _
      exact key _ hpt.symm
    rw [hp0, (B (pt lo)).isPositiveFrame_iff _ (B (pt lo)).mem_nbhd]
    show 0 < differential (𝓡∂ 2) (𝓡 2) (B (pt lo)).coord (γ (endParam lo)) _ 0 * _ - _
    rw [hcoord lo, h', HalfPolar.det_pos_iff (hQ lo).2.1 (hQ lo).1 (hQ _).2.1 (hQ _).1,
      (hQ lo).2.2, (hQ _).2.2]
    have hlim := le_of_tendsto_of_tendsto (g lo).tendsto_G (g (!lo)).tendsto_G
      ((hord hloop).mono fun r hr => hr.le)
    simp only [σ, if_pos, if_neg (show ¬(!lo) = lo by cases lo <;> simp)]
    linarith

end Canon.MarkedSurface

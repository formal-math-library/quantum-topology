/-
The ribbons of boundary fields of two drawn networks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Germ

/-!
# Two drawn networks in the collar

The ribbons of boundary fields of two drawn networks come from the same fixed part up the same
lines, so they agree in the collar below the coupons.

## Main results

* `DefectTQFT.FRS.IsDrawnAlong.exists_sameAt_leg`: the networks agree in the collar.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D}

/-- The depth along a ribbon is continuous. -/
theorem Model.continuousOn_depth_strand (P : Model D) (K : Network X)
    (r : Fin K.graph.ribbons) :
    ContinuousOn (fun s => P.depth (K.strand r s).1) (Icc 0 1) :=
  P.continuous_depth.comp_continuousOn
    (continuous_fst.comp_continuousOn (K.strand_contMDiffOn r).continuousOn)

namespace IsDrawnAlong

variable {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

/-- The ribbon of a boundary field which is at a depth in `[1/2, c]` runs from the fixed part
beyond the depth `c`. -/
theorem leg_range (hK : IsDrawnAlong P G V E disc K) {q : X.carrier} (hq : q ∈ V ∪ E) {c : ℝ}
    (hc : c < 1)
    (hcoupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    {b : X.Bdry} {r : Fin K.graph.ribbons} (hb : K.IsBoundaryLeg b r)
    (hbq : X.bdryPt b ∈ (disc q).carrier) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hd : P.depth (K.strand r s).1 ∈ Icc (1 / 2) c) :
    P.depth (K.strand r 0).1 < 1 / 2 ∧ c < P.depth (K.strand r 1).1 := by
  obtain ⟨hmono, hproj⟩ := hK.leg_line b r hb
  have hend : ∀ e, P.depth (K.strand r (RibbonGraphB.level e)).1 < 1 / 2 ∨
      c < P.depth (K.strand r (RibbonGraphB.level e)).1 := fun e => by
    rcases hK.end_cases hq hcoupon (r, e) with h | h
    · rcases h with ⟨y, -, hy⟩ | h
      · exact Or.inr (hc.trans_le (hy ▸ P.one_le_depth_push y))
      · exact Or.inr h.1
    · by_contra! hn
      refine h (Or.inr ⟨hn.1, hn.2.trans_lt hc, ?_⟩)
      rw [hproj _ (by cases e <;> simp [RibbonGraphB.level])]
      exact hbq
  have h0 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
  have h1 := hmono.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
  refine ⟨(hend false).resolve_right fun h => ?_, (hend true).resolve_left fun h => ?_⟩
  · exact absurd (h.trans_le (h0.trans hd.2)) (lt_irrefl c)
  · exact absurd ((hd.1.trans h1).trans_lt h) (lt_irrefl _)

/-- The second network has a ribbon of a boundary field on the same line, of the same colour. -/
theorem exists_leg (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {b : X.Bdry} {r : Fin K.graph.ribbons}
    (hb : K.IsBoundaryLeg b r) (h0 : P.depth (K.strand r 0).1 < 1 / 2)
    (h1 : 1 / 2 ≤ P.depth (K.strand r 1).1) :
    ∃ b' r', ∃ t ∈ Icc (0 : ℝ) 1, K'.IsBoundaryLeg b' r' ∧ X.bdryPt b' = X.bdryPt b ∧
      K'.colouring.ribbon r' = K.colouring.ribbon r ∧ P.depth (K'.strand r' t).1 = 1 / 2 := by
  classical
  obtain ⟨hmono, hproj⟩ := hK.leg_line b r hb
  obtain ⟨s₁, hs₁, hds₁⟩ := intermediate_value_Icc zero_le_one
    (P.continuousOn_depth_strand K r) ⟨h0.le, h1⟩
  replace hds₁ : P.depth (K.strand r s₁).1 = 1 / 2 := hds₁
  have hs₁0 : 0 < s₁ := lt_of_le_of_ne hs₁.1 fun e => by rw [← e] at hds₁; linarith
  -- the ribbons which stay in the outer half stay apart from `1/2`
  obtain ⟨m, hm, hmle⟩ : ∃ m < (1 / 2 : ℝ), ∀ ρ : Fin K'.graph.ribbons,
      (∀ w ∈ Icc (0 : ℝ) 1, P.depth (K'.strand ρ w).1 < 1 / 2) →
        ∀ w ∈ Icc (0 : ℝ) 1, P.depth (K'.strand ρ w).1 ≤ m := by
    have hmax : ∀ ρ : Fin K'.graph.ribbons, ∃ m < (1 / 2 : ℝ),
        (∀ w ∈ Icc (0 : ℝ) 1, P.depth (K'.strand ρ w).1 < 1 / 2) →
          ∀ w ∈ Icc (0 : ℝ) 1, P.depth (K'.strand ρ w).1 ≤ m := fun ρ => by
      obtain ⟨w₀, hw₀, hmx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        (P.continuousOn_depth_strand K' ρ)
      by_cases hlow : ∀ w ∈ Icc (0 : ℝ) 1, P.depth (K'.strand ρ w).1 < 1 / 2
      · exact ⟨_, hlow w₀ hw₀, fun _ w hw => hmx hw⟩
      · exact ⟨0, by norm_num, fun h => absurd h hlow⟩
    choose m hm hmle using hmax
    rcases isEmpty_or_nonempty (Fin K'.graph.ribbons) with h | h
    · exact ⟨0, by norm_num, isEmptyElim⟩
    · obtain ⟨ρ₀, hρ₀⟩ := Finite.exists_max m
      exact ⟨m ρ₀, hm ρ₀, fun ρ h w hw => (hmle ρ h w hw).trans (hρ₀ ρ)⟩
  have hrs₁ : (K.strand r s₁).1 ∈ P.reach P.zonesᶜ := by
    refine P.mem_reach_compl_zones hds₁.ge fun h => ?_
    obtain ⟨b₀, hb₀⟩ := mem_iUnion.1 h
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b₀).openPart_subset_carrier hb₀)]
  have hint : (K.strand r s₁).1 ∈ (𝓡∂ 2).interior X.carrier := by
    rw [← ModelWithCorners.compl_boundary]
    intro h
    have := (P.isCollar.1.eq_zero_iff _).2 h
    linarith
  have hpos : 0 < D.height (K.strand r s₁).1 := by
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
    have := (D.isBoundaryDefining.eq_zero_iff _).1 e.symm
    rw [← ModelWithCorners.compl_interior] at this
    exact this hint
  have hcs := (K.strand_contMDiffOn r).continuousOn s₁ hs₁
  have hev : ∀ᶠ v in 𝓝[Icc 0 1] s₁, (K.strand r v).2 ^ 2 < D.height (K.strand r v).1 ∧
      m < P.depth (K.strand r v).1 := by
    refine Eventually.and ?_ ((P.continuousOn_depth_strand K r s₁ hs₁).preimage_mem_nhdsWithin
      (Ioi_mem_nhds (by rw [hds₁]; exact hm)))
    have hc2 : ContinuousWithinAt (fun v => D.height (K.strand r v).1 - (K.strand r v).2 ^ 2)
        (Icc 0 1) s₁ :=
      ((D.isBoundaryDefining.contMDiff.continuous.continuousAt).comp_continuousWithinAt
        hcs.fst).sub (hcs.snd.pow 2)
    have h2 : 0 < D.height (K.strand r s₁).1 - (K.strand r s₁).2 ^ 2 := by
      rw [hK.planar.slice r s₁ hs₁ hrs₁]
      simpa using hpos
    filter_upwards [hc2.preimage_mem_nhdsWithin (Ioi_mem_nhds h2)] with v hv
    exact sub_pos.1 hv
  have hev' : ∀ᶠ v in 𝓝[<] s₁, v ∈ Icc (0 : ℝ) 1 ∧ v < s₁ ∧
      (K.strand r v).2 ^ 2 < D.height (K.strand r v).1 ∧ m < P.depth (K.strand r v).1 := by
    have hle : 𝓝[<] s₁ ≤ 𝓝[Icc 0 1] s₁ :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hs₁0)
        fun v hv => ⟨hv.1.le, hv.2.le.trans hs₁.2⟩)
    filter_upwards [hle self_mem_nhdsWithin, self_mem_nhdsWithin, hle hev] with v h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2⟩
  obtain ⟨v, hv, hvs, hvh, hvm⟩ := hev'.exists
  have hvd : P.depth (K.strand r v).1 < 1 / 2 := hds₁ ▸ hmono hv hs₁ hvs
  have hz : (⟨K.strand r v, (1 : ℝ) • curveVelocity (K.strand r) v,
      (1 : ℝ) • K.framing r v + (0 : ℝ) • curveVelocity (K.strand r) v, K.colouring.ribbon r⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ K.strandFigure D.height :=
    ⟨r, v, hv, hvh, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨ρ, w, hw, -, a, -, b₀, -, c₀, e⟩ :=
    ((Set.ext_iff.1 (hK.agree.trans hK'.agree.symm).1 _).1
      ⟨hz, Or.inl (show P.depth (K.strand r v).1 < 1 / 2 from hvd)⟩).1
  obtain ⟨ep, erest⟩ := Sigma.mk.inj_iff.1 e
  have hcol : K'.colouring.ribbon ρ = K.colouring.ribbon r :=
    (congrArg (fun z => z.2.2) (eq_of_heq erest)).symm
  obtain ⟨w', hw', hdw'⟩ : ∃ w' ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ P.depth (K'.strand ρ w').1 := by
    by_contra! hlow
    have := hmle ρ hlow w hw
    rw [← ep] at this
    linarith
  obtain ⟨t, ht, hdt⟩ := intermediate_value_uIcc
    ((P.continuousOn_depth_strand K' ρ).mono (uIcc_subset_Icc hw hw'))
    (show (1 / 2 : ℝ) ∈ uIcc _ _ from
      mem_uIcc.2 (Or.inl ⟨(show P.depth (K'.strand ρ w).1 ≤ 1 / 2 by rw [← ep]; exact hvd.le),
        hdw'⟩))
  have ht' := uIcc_subset_Icc hw hw' ht
  replace hdt : P.depth (K'.strand ρ t).1 = 1 / 2 := hdt
  obtain ⟨b', hb', -⟩ := hK'.strand_leg ht' hdt.ge (by rw [hdt]; norm_num)
  refine ⟨b', ρ, t, ht', hb', ?_, hcol, hdt⟩
  rw [← (hK'.leg_line b' ρ hb').2 w hw, ← ep, hproj v hv]

/-- **Two drawn networks agree in the collar below the coupons.** -/
theorem exists_sameAt_leg (hK : IsDrawnAlong P G V E disc K)
    (hK' : IsDrawnAlong P G' V' E' disc' K') {q : X.carrier} (hq : q ∈ V ∪ E)
    (hq' : q ∈ V' ∪ E') (hd : disc' q = disc q) {c : ℝ} (hc : c < 1)
    (hcoupon : ∀ i, K.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    (hcoupon' : ∀ i, K'.plaque i '' RibbonGraphB.unitSquare ⊆ P.openReach c (disc q).openPart ∨
      Disjoint (K'.plaque i '' RibbonGraphB.unitSquare) (P.reach (disc q).carrier))
    {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hds : P.depth (K.strand r s).1 ∈ Ico (1 / 2) c)
    (hsq : P.proj (K.strand r s).1 ∈ markSet X → P.proj (K.strand r s).1 ∈ (disc q).carrier) :
    ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1,
      SameAt (K.strand r) (K.framing r) s (K'.strand ρ) (K'.framing ρ) w ∧
        K'.colouring.ribbon ρ = K.colouring.ribbon r := by
  obtain ⟨b, hb, hpb⟩ := hK.strand_leg hs hds.1 (hds.2.trans hc)
  obtain ⟨hmono, hproj⟩ := hK.leg_line b r hb
  have hbq : X.bdryPt b ∈ (disc q).carrier := hpb ▸ hsq (hpb ▸ Or.inr (mem_range_self b))
  obtain ⟨h0, h1⟩ := hK.leg_range hq hc hcoupon hb hbq hs (Ico_subset_Icc_self hds)
  have hch : (1 / 2 : ℝ) < c := hds.1.trans_lt hds.2
  obtain ⟨b', ρ, t, ht, hb', hbb', hcol, hdt⟩ := hK.exists_leg hK' hb h0 (hch.le.trans h1.le)
  obtain ⟨hmono', hproj'⟩ := hK'.leg_line b' ρ hb'
  obtain ⟨h0', h1'⟩ := hK'.leg_range hq' hc (by rw [hd]; exact hcoupon') hb'
    (by rw [hd, hbb']; exact hbq) ht ⟨hdt.ge, hdt.trans_le hch.le⟩
  -- the same point on the second line
  have hzone : ∀ v, P.depth (K.strand r v).1 ∈ Ico (1 / 2) c →
      (K.strand r v).1 ∈ P.reach P.zonesᶜ := fun v hdv => by
    refine P.mem_reach_compl_zones hdv.1 fun h => ?_
    obtain ⟨b₀, hb₀⟩ := mem_iUnion.1 h
    linarith [P.one_lt_depth_of_mem_zone ((P.zone b₀).openPart_subset_carrier hb₀), hdv.2]
  have hpoint : ∀ v ∈ Icc (0 : ℝ) 1, P.depth (K.strand r v).1 ∈ Ico (1 / 2) c →
      ∃ w ∈ Icc (0 : ℝ) 1, K.strand r v = K'.strand ρ w := fun v hv hdv => by
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc zero_le_one (P.continuousOn_depth_strand K' ρ)
      (show P.depth (K.strand r v).1 ∈ Icc _ _ from
        ⟨(h0'.trans_le hdv.1).le, (hdv.2.trans h1').le⟩)
    have hle : P.depth (K.strand r v).1 ≤ 1 := (hdv.2.trans hc).le
    have hfst : (K.strand r v).1 = (K'.strand ρ w).1 :=
      P.isCollar.2.2.2.2.injOn hle (e.le.trans hle)
        (Prod.ext ((hproj v hv).trans (hbb' ▸ (hproj' w hw).symm)) e.symm)
    exact ⟨w, hw, Prod.ext hfst ((hK.planar.slice r v hv (hzone v hdv)).trans
      (hK'.planar.slice ρ w hw (hfst ▸ hzone v hdv)).symm)⟩
  obtain ⟨u, hu, hp⟩ := hpoint s hs hds
  have hdu : P.depth (K'.strand ρ u).1 = P.depth (K.strand r s).1 := by rw [hp]
  have hsI : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs.1 fun e => by rw [← e] at hds; linarith [hds.1],
      lt_of_le_of_ne hs.2 fun e => by rw [e] at hds; linarith [hds.2]⟩
  have huI : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu.1 fun e => by rw [← e] at hdu; linarith [hds.1],
      lt_of_le_of_ne hu.2 fun e => by rw [e] at hdu; linarith [hds.2]⟩
  have hint : (K.strand r s).1 ∈ (𝓡∂ 2).interior X.carrier := by
    rw [← ModelWithCorners.compl_boundary]
    intro h
    linarith [(P.isCollar.1.eq_zero_iff _).2 h, hds.1]
  have hpos : 0 < D.height (K.strand r s).1 := by
    refine lt_of_le_of_ne (D.isBoundaryDefining.nonneg _) fun e => ?_
    have := (D.isBoundaryDefining.eq_zero_iff _).1 e.symm
    rw [← ModelWithCorners.compl_interior] at this
    exact this hint
  have hcs := (K.strand_contMDiffOn r).continuousOn.continuousAt (Icc_mem_nhds hsI.1 hsI.2)
  have hev : ∀ᶠ v in 𝓝 s, (K.strand r v).2 ^ 2 < D.height (K.strand r v).1 := by
    have hc2 : ContinuousAt (fun v => D.height (K.strand r v).1 - (K.strand r v).2 ^ 2) s :=
      ((D.isBoundaryDefining.contMDiff.continuous.continuousAt).comp hcs.fst).sub (hcs.snd.pow 2)
    have h2 : 0 < D.height (K.strand r s).1 - (K.strand r s).2 ^ 2 := by
      rw [hK.planar.slice r s hs (hzone s hds)]
      simpa using hpos
    filter_upwards [hc2.preimage_mem_nhds (Ioi_mem_nhds h2)] with v hv
    exact sub_pos.1 hv
  have hcover : ∀ᶠ v in 𝓝 s, ∃ ρ', ∃ w ∈ Icc (0 : ℝ) 1, K.strand r v = K'.strand ρ' w := by
    filter_upwards [((P.continuousOn_depth_strand K r).continuousAt
      (Icc_mem_nhds hsI.1 hsI.2)).preimage_mem_nhds (Iio_mem_nhds hds.2),
      Icc_mem_nhds hsI.1 hsI.2, hev] with v hv hvI hvh
    rcases lt_or_ge (P.depth (K.strand r v).1) (1 / 2) with hlow | hlow
    · -- below `1/2` both are the fixed part
      have hz : (⟨K.strand r v, (1 : ℝ) • curveVelocity (K.strand r) v,
          (1 : ℝ) • K.framing r v + (0 : ℝ) • curveVelocity (K.strand r) v,
          K.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ K.strandFigure D.height :=
        ⟨r, v, hvI, hvh, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨ρ', w, hw, -, a, -, b₀, -, c₀, e⟩ :=
        ((Set.ext_iff.1 (hK.agree.trans hK'.agree.symm).1 _).1 ⟨hz, Or.inl hlow⟩).1
      exact ⟨ρ', w, hw, congrArg Sigma.fst e⟩
    · exact ⟨ρ, hpoint v hvI ⟨hlow, hv⟩⟩
  obtain ⟨η, ψ, hη, hI, hψs, hψc, hψ, hdir⟩ := Network.exists_germ hsI huI hp hcover
  have hψm : StrictMonoOn ψ (Icc (s - η) (s + η)) := fun v hv v' hv' hlt => by
    have hd : ∀ v ∈ Icc (s - η) (s + η),
        P.depth (K'.strand ρ (ψ v)).1 = P.depth (K.strand r v).1 := fun v hv => by
      rw [(hψ v hv).2]
    refine (hmono'.lt_iff_lt (Ioo_subset_Icc_self (hψ v hv).1)
      (Ioo_subset_Icc_self (hψ v' hv').1)).1 ?_
    show P.depth (K'.strand ρ (ψ v)).1 < P.depth (K'.strand ρ (ψ v')).1
    rw [hd v hv, hd v' hv']
    exact hmono (Ioo_subset_Icc_self (hI hv)) (Ioo_subset_Icc_self (hI hv')) hlt
  have hr := hzone s hds
  refine ⟨ρ, u, hu, ⟨hp, ?_, ?_⟩, hcol⟩
  · rw [hK.planar.framing r s hs hr, hK'.planar.framing ρ u hu (hp ▸ hr)]
  · have := Network.exists_velocity_eq_smul hI hψc hψm
      (show s ∈ Ioo (s - η) (s + η) from ⟨by linarith, by linarith⟩) hψ
    rwa [hψs] at this

end IsDrawnAlong

end DefectTQFT.FRS

end

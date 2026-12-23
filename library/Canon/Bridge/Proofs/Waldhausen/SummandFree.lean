/-
The summand of a reducing cut is a free splitting.
-/
import Canon.Bridge.Proofs.Waldhausen.ParallelSplit
import Canon.Other.Proofs.Lemmas.Topology.BandMerge
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets

/-!
# Summands are free splittings

The other side of a summand is, up to a ball glued along a disc, the piece of the cut along the
parallel that lies in `h ≤ 0`.  So its group is that of the piece, which embeds in the free group
of that side of the splitting.

## Main results

* `WaldhausenSphere.ReducingCut.IsSummand.isFreeSplitting`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
  {h : N → ℝ} {R : ReducingCut h} {f : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [SimplyConnectedSpace N] in
/-- The piece with the sphere as its edge is simply connected inside. -/
theorem ParallelSplit.isSimplyConnected_pos_ball (hball : ∀ x : N, SpheresBoundBalls ({x}ᶜ : Set N))
    {D : R.ParallelDisc f} (S : ParallelSplit D) : IsSimplyConnected {x | 0 < S.ball x} := by
  obtain ⟨e⟩ := S.sphere
  have hS := S.isCompactSide_ball
  have hz : {x | S.ball x = 0}.Nonempty := ⟨_, (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2⟩
  obtain ⟨z, hz⟩ := hz
  obtain ⟨b, hb⟩ := closure_nonempty_iff.1 ⟨z, hS.zero_mem_closure_neg hz⟩
  have huniv : {x | x ∈ (univ : Set N) ∧ S.ball x = 0} = {x | S.ball x = 0} := by simp
  obtain ⟨Φ, -, -, hT, hrim, hclosed⟩ := hball b univ S.ball isOpen_univ hS.contMDiff.contMDiffOn
    (fun x _ hx => hS.regular x hx)
    (fun x hx hxb => (show S.ball b < 0 from hb).ne
      ((congrArg S.ball (mem_singleton_iff.1 hxb)).symm.trans hx.2))
    ⟨(Homeomorph.setCongr huniv).trans e⟩
  rw [huniv] at hrim
  set B := Φ.symm '' Metric.ball 0 1
  set C := Φ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hBo : IsOpen B := Φ.symm.isOpen_image_of_subset_source isOpen_ball
    (by rw [Φ.symm_source, hT]; exact subset_univ _)
  have hsrc : ∀ p, p ∈ Φ.symm.source := fun p => by rw [Φ.symm_source, hT]; exact mem_univ p
  have hCc : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn
    (Φ.symm.continuousOn.mono fun p _ => hsrc p)).isClosed
  have hBC : B = C ∩ {x | S.ball x = 0}ᶜ := by
    rw [hrim, ← Set.sdiff_eq]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (ball_subset_closedBall hp), fun ⟨q, hq, hqp⟩ =>
        (mem_sphere_zero_iff_norm.1 hq).not_lt
          ((Φ.symm.injOn (hsrc q) (hsrc p) hqp).symm ▸ mem_ball_zero_iff.1 hp)⟩
    · rintro ⟨⟨p, hp, rfl⟩, hns⟩
      refine mem_image_of_mem _ (mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hp).lt_of_ne fun h1 => hns ?_))
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h1)
  have hBpre : IsPreconnected B :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected.image _
      (Φ.symm.continuousOn.mono fun p _ => hsrc p)
  have hB0 : ∀ x ∈ B, S.ball x ≠ 0 := fun x hx => (hBC.le hx).2
  have hBne : B.Nonempty := ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩
  have hpos : IsOpen {x | 0 < S.ball x} := hS.isOpen_pos
  have hneg : IsOpen {x | S.ball x < 0} := isOpen_lt hS.contMDiff.continuous continuous_const
  have hBpos : B ⊆ {x | 0 < S.ball x} := by
    refine (hBpre.subset_or_subset hpos hneg (disjoint_left.2 fun x h1 h2 => lt_asymm (α := ℝ)
      h1 h2) fun x hx => (hB0 x hx).lt_or_gt.symm).resolve_right fun hBn => ?_
    have hsub : {x | S.ball x < 0} ⊆ B := by
      refine (S.isPreconnected_neg_ball.subset_left_of_subset_union hBo hCc.isOpen_compl
        (disjoint_left.2 fun x hx hxC => hxC (hBC.le hx).1) (fun x hx => ?_)
        ⟨_, hBn hBne.choose_spec, hBne.choose_spec⟩)
      exact (em (x ∈ C)).imp_left fun hC =>
        hBC.ge ⟨hC, fun h0 => (show S.ball x < 0 from hx).ne h0⟩
    exact (hclosed (image_mono ball_subset_closedBall (hsub hb))) rfl
  have hset : B = {x | 0 < S.ball x} := by
    refine Subset.antisymm hBpos ?_
    refine S.isPreconnected_pos_ball.subset_left_of_subset_union hBo hCc.isOpen_compl
      (disjoint_left.2 fun x hx hxC => hxC (hBC.le hx).1) (fun x hx => ?_)
      ⟨_, hBpos hBne.choose_spec, hBne.choose_spec⟩
    exact (em (x ∈ C)).imp_left fun hC =>
      hBC.ge ⟨hC, fun h0 => (show 0 < S.ball x from hx).ne' h0⟩
  have hemb : IsEmbedding fun p : EuclideanSpace ℝ (Fin 3) => Φ.symm p :=
    (Φ.symm.isOpenEmbedding (eq_univ_of_forall hsrc)).isEmbedding
  rw [← hset, hemb.isSimplyConnected_image]
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
    (nonempty_ball.2 one_pos)
  exact inferInstanceAs (SimplyConnectedSpace (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N] in
/-- Some point of the surface of a summand is off the cap. -/
theorem exists_zero_notMem_cap (hs : R.IsSummand f) :
    ∃ x, f x = 0 ∧ x ∉ R.cap R.far := by
  refine ⟨_, (R.eq_zero_of_rim hs (p := ((1 : ℂ), R.T)) norm_one R.lt.le le_rfl).1,
    fun ⟨w, hw, hwe⟩ => ?_⟩
  have := congrArg Prod.snd (R.chart.injOn (R.mem_source_of_eq_zero (by
    rw [abs_of_pos hw.1]
    linarith [hw.2.1, R.far_lt]) hw.2.2)
    (R.mem_source (by simp [R.T_pos.le]) (abs_of_pos R.T_pos).le) hwe)
  simp only at this
  linarith [hw.2.1, R.far_lt]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [SimplyConnectedSpace N] in
/-- The halves of the cut solid cylinder are path connected and lie in its middle box. -/
theorem cutHalf_spec (c : OpenPartialHomeomorph (ℂ × ℝ) N) {w σ : ℝ} (hw : 0 < w) (hσ : |σ| = 1)
    (hbox : Metric.ball 0 1 ×ˢ Ioo (-w) w ⊆ c.source) :
    cutHalf w σ ⊆ Metric.ball 0 1 ×ˢ Ioo (-w) w ∧ IsPathConnected (c '' cutHalf w σ) := by
  have hsub : cutHalf w σ ⊆ Metric.ball 0 1 ×ˢ Ioo (-w) w := fun p hp => by
    refine ⟨mem_ball_zero_iff.2 ?_, abs_lt.1 ?_⟩
    · nlinarith [hp.2.trans_le (handleModel_le w p), norm_nonneg p.1]
    · calc |p.2| = |σ * p.2| := by rw [abs_mul, hσ, one_mul]
        _ = σ * p.2 := abs_of_pos hp.1.1
        _ < w := hp.1.2
  have hne : (cutHalf w σ).Nonempty := by
    have hev : ∀ᶠ t in 𝓝[<] w, 0 < handleModel w ((0 : ℂ), t) :=
      ((((contDiff_handleModel w).continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto w).eventually_const_lt (by
          show (0 : ℝ) < handleModel w ((0 : ℂ), w)
          rw [handleModel_of_le hw (abs_of_pos hw).ge]
          simp)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0, htw⟩ := (hev.and (Ioo_mem_nhdsLT hw)).exists
    refine ⟨((0 : ℂ), σ * t), ?_, ?_⟩
    · show σ * (σ * t) ∈ Ioo 0 w
      rw [← mul_assoc, ← sq, ← sq_abs, hσ, one_pow, one_mul]
      exact ⟨ht0, htw⟩
    · refine ht.trans_le (handleModel_le_handleModel le_rfl ?_)
      simp [abs_mul, hσ]
  have := simplyConnectedSpace_cutHalf hσ hne
  exact ⟨hsub, (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image'
    (c.continuousOn.mono (hsub.trans hbox))⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [SimplyConnectedSpace N] in
/-- The middle box of a chart is simply connected. -/
theorem isSimplyConnected_image_box (c : OpenPartialHomeomorph (ℂ × ℝ) N) {w : ℝ} (hw : 0 < w)
    (hbox : Metric.ball 0 1 ×ˢ Ioo (-w) w ⊆ c.source) :
    IsSimplyConnected (c '' (Metric.ball 0 1 ×ˢ Ioo (-w) w)) := by
  set box : Set (ℂ × ℝ) := Metric.ball 0 1 ×ˢ Ioo (-w) w with hboxdef
  let g : box → N := fun p => c p
  have he : IsEmbedding g := by
    have h1 : IsEmbedding (c.source.domRestrict c) := c.isOpenEmbedding_restrict.isEmbedding
    exact h1.comp (IsEmbedding.inclusion hbox)
  have hr : c '' box = g '' univ := by
    rw [image_univ]
    exact Set.ext fun x => ⟨fun ⟨p, hp, hpx⟩ => ⟨⟨p, hp⟩, hpx⟩, fun ⟨p, hpx⟩ => ⟨p, p.2, hpx⟩⟩
  have : ContractibleSpace box :=
    ((convex_ball (0 : ℂ) 1).prod (convex_Ioo (-w) w)).contractibleSpace
      ⟨(0, 0), mem_ball_self one_pos, neg_lt_zero.2 hw, hw⟩
  rw [hr, he.isSimplyConnected_image]
  exact (Homeomorph.Set.univ box).toHomotopyEquiv.simplyConnectedSpace

/-- The other side of a summand is the piece in `h ≤ 0` and a simply connected open set, which
meet in a path connected set. -/
theorem ParallelSplit.exists_cover (hf : IsFreeSplitting h)
    (hball : ∀ x : N, SpheresBoundBalls ({x}ᶜ : Set N)) (hs : R.IsSummand f)
    {D : R.ParallelDisc f} (S : ParallelSplit D) :
    IsPreconnected {x | 0 < -f x} ∧ {x | 0 < S.rest x}.Nonempty ∧ ∃ B : Set N, IsOpen B ∧
      IsSimplyConnected B ∧ B ⊆ {x | 0 < -f x} ∧ {x | 0 < -f x} ⊆ {x | 0 < S.rest x} ∪ B ∧
      IsPathConnected ({x | 0 < S.rest x} ∩ B) := by
  set w := D.width
  have hw : 0 < w := D.isHandleCut.pos
  set V : Set N := {x | 0 < -f x}
  set A : Set N := {x | 0 < S.rest x}
  set B₀ : Set N := {x | 0 < S.ball x}
  set box : Set (ℂ × ℝ) := Metric.ball 0 1 ×ˢ Ioo (-w) w
  have hbox : box ⊆ D.chart.source := fun p hp => D.isHandleCut.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hp.1).le.trans (by linarith)),
      Ioo_subset_Icc_self hp.2⟩
  set Bx : Set N := D.chart '' box
  have hBxV : Bx ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (D.isMeridianChart.pos_iff p (hbox hp)).2 (mem_ball_zero_iff.1 hp.1)
  have hcutV : ∀ x, 0 < D.cut x → x ∈ V := fun x hx =>
    D.isHandleCut.pos_of_pos D.isMeridianChart hx
  have hAV : A ⊆ V := fun x hx => hcutV x ((S.pos_iff x).2 (.inr hx))
  have hB₀V : B₀ ⊆ V := fun x hx => hcutV x ((S.pos_iff x).2 (.inl hx))
  have hA : IsOpen A := S.isCompactSide_rest.isOpen_pos
  have hB₀ : IsOpen B₀ := S.isCompactSide_ball.isOpen_pos
  have hBx : IsOpen Bx := D.chart.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) hbox
  have hdisj : Disjoint A B₀ := disjoint_left.2 fun x h1 h2 =>
    (S.disjoint x (le_of_lt h2)).not_ge (le_of_lt h1)
  have hcov : V ⊆ A ∪ B₀ ∪ Bx := fun x hx => by
    by_cases hsl : x ∈ D.chart '' slab w
    swap
    · exact .inl (((S.pos_iff x).1 ((D.isHandleCut.pos_iff x hsl).2 hx)).symm)
    obtain ⟨p, hp, rfl⟩ := hsl
    have hp1 : ‖p.1‖ < 1 := (D.isMeridianChart.pos_iff p (D.isHandleCut.slab_subset hp)).1 hx
    rcases (abs_le.2 hp.2).lt_or_eq with ht | ht
    · exact .inr ⟨p, ⟨mem_ball_zero_iff.2 hp1, abs_lt.1 ht⟩, rfl⟩
    · refine .inl (((S.pos_iff _).1 ?_).symm)
      rw [D.isHandleCut.pos_iff_chart p (D.isHandleCut.slab_subset hp), handleModel_of_le hw ht.ge]
      nlinarith [norm_nonneg p.1]
  -- the two halves of the cut cylinder
  set H : ℝ → Set N := fun σ => D.chart '' cutHalf w σ
  have hhalf : ∀ σ : ℝ, |σ| = 1 → cutHalf w σ ⊆ box ∧ IsPathConnected (H σ) := fun σ hσ =>
    cutHalf_spec D.chart hw hσ hbox
  have hmeet : ∀ x ∈ Bx, 0 < D.cut x ↔ x ∈ H 1 ∪ H (-1) := by
    rintro _ ⟨p, hp, rfl⟩
    constructor
    · intro hx
      have hm := (D.isHandleCut.pos_iff_chart p (hbox hp)).1 hx
      rcases lt_trichotomy p.2 0 with h0 | h0 | h0
      · exact .inr ⟨p, ⟨⟨by linarith, by linarith [hp.2.1]⟩, hm⟩, rfl⟩
      · exact absurd hm (not_lt.2 (by
          rw [show p = (p.1, 0) from Prod.ext rfl h0]
          exact (handleModel_neg p.1).le))
      · exact .inl ⟨p, ⟨⟨by linarith, by linarith [hp.2.2]⟩, hm⟩, rfl⟩
    · rintro (⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩) <;> rw [← hqp]
      · exact (D.isHandleCut.pos_iff_chart q (hbox ((hhalf 1 (by simp)).1 hq))).2 hq.2
      · exact (D.isHandleCut.pos_iff_chart q (hbox ((hhalf (-1) (by simp)).1 hq))).2 hq.2
  have hHBx : ∀ σ : ℝ, |σ| = 1 → H σ ⊆ Bx := fun σ hσ => image_mono (hhalf σ hσ).1
  have hHpos : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ H σ, x ∈ A ∪ B₀ := fun σ hσ x hx =>
    ((S.pos_iff x).1 ((hmeet x (hHBx σ hσ hx)).2 (by
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
      exacts [.inl hx, .inr hx]))).symm
  -- the other side of the summand is connected
  have hVpre : IsPreconnected V := by
    rw [show V = (connectedComponentIn {y | 0 ≤ R.cut y} (R.chart (0, R.T)))ᶜ from
      Set.ext fun x => show 0 < -f x ↔ x ∉ R.side by
        rw [← hs.nonneg_eq, neg_pos]; exact not_le.symm]
    exact isPreconnected_compl_component (R.isCompactSide hf) R.centre_neg
      (R.isPreconnected_neg hf) _
  have hpos_ne : ∀ {g : N → ℝ}, IsCompactSide g → ∀ z, g z = 0 → {x | 0 < g x}.Nonempty :=
    fun {g} hg z hz => by
    have hg' : IsCompactSide fun x => -g x := ⟨hg.contMDiff.neg, fun x hx hd =>
      hg.regular x (neg_eq_zero.1 hx) (by
        rw [show (fun x => -g x) = -g from rfl, mfderiv_neg] at hd
        exact neg_eq_zero.1 hd), (isClosed_le continuous_const
          hg.contMDiff.continuous.neg).isCompact⟩
    simpa using closure_nonempty_iff.1 ⟨z, hg'.zero_mem_closure_neg (z := z) (by simp [hz])⟩
  obtain ⟨zr, hzr0, hzr⟩ := exists_zero_notMem_cap hs
  have hAne : A.Nonempty := hpos_ne S.isCompactSide_rest zr (S.rest_eq_zero zr hzr0 hzr)
  have hB₀ne : B₀.Nonempty := by
    obtain ⟨e⟩ := S.sphere
    exact hpos_ne S.isCompactSide_ball _ (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2
  obtain ⟨σ, hσ, hσA, hσB⟩ : ∃ σ : ℝ, |σ| = 1 ∧ H σ ⊆ A ∧ H (-σ) ⊆ B₀ := by
    have h1 := (hhalf 1 (by simp)).2.isConnected.isPreconnected.subset_or_subset hA hB₀ hdisj
      (hHpos 1 (by simp))
    have h2 := (hhalf (-1) (by simp)).2.isConnected.isPreconnected.subset_or_subset hA hB₀ hdisj
      (hHpos (-1) (by simp))
    have hboth : ∀ P Q : Set N, IsOpen P → IsOpen Q → P.Nonempty → Q.Nonempty → P ⊆ V → Q ⊆ V →
        V ⊆ P ∪ Bx ∪ Q → Disjoint P Q → H 1 ⊆ P → H (-1) ⊆ P →
        (∀ x ∈ Q, 0 < D.cut x) → False := fun P Q hP hQ hPne hQne hPV hQV hV hPQ h1 h2 hQc => by
      have hd : Disjoint (P ∪ Bx) Q := disjoint_left.2 fun x hx hxQ => hx.elim
        (fun h => disjoint_left.1 hPQ h hxQ) fun h => disjoint_left.1 hPQ
          (((hmeet x h).1 (hQc x hxQ)).elim (fun h => h1 h) fun h => h2 h) hxQ
      obtain ⟨q, hq⟩ := hQne
      obtain ⟨p, hp⟩ := hPne
      exact disjoint_left.1 hd (hVpre.subset_left_of_subset_union (hP.union hBx) hQ hd hV
        ⟨p, hPV hp, .inl hp⟩ (hQV hq)) hq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hboth A B₀ hA hB₀ hAne hB₀ne hAV hB₀V (hcov.trans_eq (by rw [union_right_comm]))
        hdisj h1 h2 fun x hx => (S.pos_iff x).2 (.inl hx)).elim
    · exact ⟨1, by simp, h1, h2⟩
    · exact ⟨-1, by simp, h2, by rwa [neg_neg]⟩
    · exact (hboth B₀ A hB₀ hA hB₀ne hAne hB₀V hAV (hcov.trans fun x hx => by
        rcases hx with (hx | hx) | hx
        exacts [.inr hx, .inl (.inl hx), .inl (.inr hx)])
        hdisj.symm h1 h2 fun x hx => (S.pos_iff x).2 (.inr hx)).elim
  have hσ' : |(-σ)| = 1 := by rw [abs_neg, hσ]
  have hpair : ∀ x, x ∈ H 1 ∪ H (-1) → x ∈ H σ ∪ H (-σ) := fun x hx => by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · exact hx
    · rw [neg_neg]; exact hx.symm
  have hBx0 : B₀ ∩ Bx = H (-σ) := Subset.antisymm (fun x hx =>
    (hpair x ((hmeet x hx.2).1 ((S.pos_iff x).2 (.inl hx.1)))).resolve_left fun h' =>
      disjoint_left.1 hdisj (hσA h') hx.1) fun x hx => ⟨hσB hx, hHBx _ hσ' hx⟩
  have hABx : A ∩ Bx = H σ := Subset.antisymm (fun x hx =>
    (hpair x ((hmeet x hx.2).1 ((S.pos_iff x).2 (.inr hx.1)))).resolve_right fun h' =>
      disjoint_left.1 hdisj hx.1 (hσB h')) fun x hx => ⟨hσA hx, hHBx _ hσ hx⟩
  have hBxs : IsSimplyConnected Bx := isSimplyConnected_image_box D.chart hw hbox
  set B := B₀ ∪ Bx
  have hBs : IsSimplyConnected B := isSimplyConnected_union hB₀ hBx
    (S.isSimplyConnected_pos_ball hball) hBxs (hBx0 ▸ (hhalf _ hσ').2)
  have hBV : B ⊆ V := union_subset hB₀V hBxV
  have hAB : A ∩ B = H σ := by
    rw [inter_union_distrib_left, hdisj.inter_eq, empty_union, hABx]
  exact ⟨hVpre, hAne, B, hB₀.union hBx, hBs, hBV, fun x hx => (hcov hx).elim
    (fun h => h.imp_right .inl) fun h => .inr (.inr h), hAB ▸ (hhalf σ hσ).2⟩

/-- The other side of a summand has free groups. -/
theorem IsSummand.isFreeGroup_neg (hf : IsFreeSplitting h)
    (hball : ∀ x : N, SpheresBoundBalls ({x}ᶜ : Set N)) (hs : R.IsSummand f)
    (D : R.ParallelDisc f) (y : {x // 0 < -f x}) :
    IsFreeGroup (FundamentalGroup {x // 0 < -f x} y) := by
  obtain ⟨S⟩ := (D.exists_parallelSplit hf hs).2
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨hVpre, hAne, B, hB, hBs, hBV, hcov, hAB⟩ := S.exists_cover hf hball hs
  set V : Set N := {x | 0 < -f x}
  set A : Set N := {x | 0 < S.rest x}
  have hA : IsOpen A := S.isCompactSide_rest.isOpen_pos
  have hAV : A ⊆ V := fun x hx =>
    D.isHandleCut.pos_of_pos D.isMeridianChart ((S.pos_iff x).2 (.inr hx))
  have hAc : IsPathConnected A :=
    hA.isConnected_iff_isPathConnected.1 ⟨hAne, S.isPreconnected_pos_rest⟩
  obtain ⟨x₀, hx₀⟩ := hAB.nonempty
  -- the piece has free groups and its groups inject
  let ι : C(A, V) := ⟨inclusion hAV, continuous_inclusion _⟩
  have hinj : Injective (FundamentalGroup.map ι ⟨x₀, hx₀.1⟩) := by
    have hsub : A ⊆ {x | 0 < D.cut x} := fun x hx => (S.pos_iff x).2 (.inr hx)
    have hcl : IsClopen (Subtype.val ⁻¹' A : Set {x | 0 < D.cut x}) := by
      refine ⟨isOpen_compl_iff.1 ?_, hA.preimage continuous_subtype_val⟩
      convert S.isCompactSide_ball.isOpen_pos.preimage
        (continuous_subtype_val (p := fun x => x ∈ {x | 0 < D.cut x})) using 1
      ext ⟨x, hx⟩
      exact ⟨fun hA' => ((S.pos_iff x).1 hx).resolve_right hA',
        fun hB' hA' => (S.disjoint x (le_of_lt (α := ℝ) hB')).not_ge (le_of_lt (α := ℝ) hA')⟩
    intro a b hab
    refine fundamentalGroup_map_injective_of_clopen hsub hcl _
      (D.isHandleCut.fundamentalGroup_map_injective D.isMeridianChart _ ?_)
    induction a using Path.Homotopic.Quotient.ind with | mk a =>
    induction b using Path.Homotopic.Quotient.ind with | mk b => exact hab
  have hfree : IsFreeGroup (FundamentalGroup A ⟨x₀, hx₀.1⟩) := by
    have hh : IsCompactSide fun x => -h x := hf.neg.isCompactSide
    have hAh : A ⊆ {x | 0 < -h x} := fun x hx => neg_pos.2 (S.neg_of_rest x hx)
    have hhV : {x | 0 < -h x} ⊆ V := fun x (hx : 0 < -h x) => show 0 < -f x from
      neg_pos.2 (not_le.1 fun h0 => (neg_pos.1 hx).not_ge (hs.nonneg_subset h0).2)
    have := isFreeGroup_pos_of_nonneg hh hf.neg.isFreeGroup_nonneg ⟨x₀, hAh (hx₀.1)⟩
    refine isFreeGroup_of_injective (FundamentalGroup.map
      (⟨inclusion hAh, continuous_inclusion _⟩ : C(A, {x | 0 < -h x})) _) fun a b hab => hinj ?_
    have key : ∀ c, FundamentalGroup.map ι ⟨x₀, hx₀.1⟩ c =
        FundamentalGroup.map (⟨inclusion hhV, continuous_inclusion _⟩ : C({x | 0 < -h x}, V)) _
          (FundamentalGroup.map (⟨inclusion hAh, continuous_inclusion _⟩ : C(A, {x | 0 < -h x}))
            ⟨x₀, hx₀.1⟩ c) := fun c => by
      induction c using Path.Homotopic.Quotient.ind with | mk c => rfl
    rw [key, key, hab]
  -- the two groups agree
  set z₀ : V := ι ⟨x₀, hx₀.1⟩
  set A' : Set V := Subtype.val ⁻¹' A
  set B' : Set V := Subtype.val ⁻¹' B
  have himg : ∀ T : Set N, T ⊆ V → Subtype.val '' (Subtype.val ⁻¹' T : Set V) = T := fun T hT => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hT]
  have hpc : ∀ T : Set N, T ⊆ V → IsPathConnected T →
      IsPathConnected (Subtype.val ⁻¹' T : Set V) := fun T hT hTc =>
    IsInducing.subtypeVal.isPathConnected_iff.2 ((himg T hT).symm ▸ hTc)
  have hsurj : Surjective (FundamentalGroup.map ι ⟨x₀, hx₀.1⟩) := fun g => by
    refine mem_subgroup_of_two_open (A := A') (B := B') (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val) (fun x => hcov x.2)
      (hpc A hAV hAc) (hpc B hBV hBs.isPathConnected)
      (by rw [← preimage_inter]; exact hpc _ (inter_subset_left.trans hAV) hAB)
      (x₀ := z₀) (show x₀ ∈ A ∩ B from hx₀)
      (FundamentalGroup.map ι ⟨x₀, hx₀.1⟩).range (fun p hp => ?_) g
    rcases hp with hp | hp
    · refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ({ toFun := fun t => ⟨p t, hp (mem_range_self t)⟩
           continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
           source' := Subtype.ext (by simp [z₀, ι])
           target' := Subtype.ext (by simp [z₀, ι]) } :
          Path (⟨x₀, hx₀.1⟩ : A) ⟨x₀, hx₀.1⟩)), ?_⟩
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
    · have hB's : IsSimplyConnected B' :=
        IsEmbedding.subtypeVal.isSimplyConnected_image.1 ((himg B hBV).symm ▸ hBs)
      obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hB's).2 z₀ p
        fun t => hp (mem_range_self t)
      have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = 1 :=
        Path.Homotopic.Quotient.eq.2 ⟨F⟩
      rw [he]
      exact one_mem _
  have hz₀ : IsFreeGroup (FundamentalGroup V z₀) :=
    IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  have hVpc : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1
    ((isOpen_lt continuous_const hs.isCompactSide.contMDiff.continuous.neg
      ).isConnected_iff_isPathConnected.1 ⟨⟨_, hAV hAne.choose_spec⟩, hVpre⟩)
  exact IsFreeGroup.ofMulEquiv
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath z₀ (y : V)))

/-- A summand of a free splitting along a reducing curve is a free splitting. -/
theorem IsSummand.isFreeSplitting (hf : IsFreeSplitting h)
    (hball : ∀ x : N, SpheresBoundBalls ({x}ᶜ : Set N)) (hs : R.IsSummand f)
    (D : R.ParallelDisc f) : IsFreeSplitting f := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := hs.isCompactSide
  have hreg : ∀ x, -f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -f y) x ≠ 0 := fun x hx hd =>
    hh.regular x (neg_eq_zero.1 hx) (by
      rw [show (fun y => -f y) = -f from rfl, mfderiv_neg] at hd
      exact neg_eq_zero.1 hd)
  have hh' : IsCompactSide fun y => -f y := ⟨hh.contMDiff.neg, hreg,
    (isClosed_le continuous_const hh.contMDiff.continuous.neg).isCompact⟩
  refine ⟨hh.contMDiff, hh.regular, hs.isConnected_zeros, ?_, ?_,
    isFreeGroup_of_pos hh (hs.isFreeGroup_pos hf), fun x => ?_⟩
  · have := hh.locallyPathConnectedSpace
    have : ConnectedSpace {x | 0 ≤ f x} := Subtype.connectedSpace (hs.nonneg_eq ▸
      (isConnected_connectedComponentIn_iff.2 R.top_pos.le :
        IsConnected (connectedComponentIn {x | 0 ≤ R.cut x} (R.chart (0, R.T)))))
    exact isPathConnected_iff_pathConnectedSpace.2 PathConnectedSpace.of_locallyPathConnectedSpace
  · have := hh'.locallyPathConnectedSpace
    have hpre : IsPreconnected {x | f x < 0} := by
      rw [show {x | f x < 0} = (connectedComponentIn {y | 0 ≤ R.cut y} (R.chart (0, R.T)))ᶜ from
        Set.ext fun x => show f x < 0 ↔ x ∉ R.side by rw [← hs.nonneg_eq]; exact not_le.symm]
      exact isPreconnected_compl_component (R.isCompactSide hf) R.centre_neg
        (R.isPreconnected_neg hf) _
    have hcl : {x | f x ≤ 0} = closure {x | f x < 0} := Subset.antisymm
      (fun x hx => (show f x ≤ 0 from hx).lt_or_eq.elim (fun h => subset_closure h)
        fun h => hh.zero_mem_closure_neg h)
      (closure_minimal (fun x hx => show f x ≤ 0 from le_of_lt hx)
        (isClosed_le hh.contMDiff.continuous continuous_const))
    obtain ⟨z, hz⟩ := hs.isConnected_zeros.nonempty
    have hc : IsConnected {x | 0 ≤ -f x} := by
      simp only [neg_nonneg]
      exact ⟨⟨z, (show f z = 0 from hz).le⟩, hcl ▸ hpre.closure⟩
    have : ConnectedSpace {x | 0 ≤ -f x} := Subtype.connectedSpace hc
    simpa using isPathConnected_iff_pathConnectedSpace.2
      (PathConnectedSpace.of_locallyPathConnectedSpace (X := {x | 0 ≤ -f x}))
  · let e : {y // f y ≤ 0} ≃ₜ {y // 0 ≤ -f y} := (Homeomorph.refl N).subtype fun y => by simp
    exact isFreeGroup_of_homotopyEquiv e.toHomotopyEquiv x
      (isFreeGroup_of_pos hh' (hs.isFreeGroup_neg hf hball D))

end WaldhausenSphere.ReducingCut

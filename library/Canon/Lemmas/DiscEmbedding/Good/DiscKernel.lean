import Canon.Lemmas.DiscEmbedding.Good.CompactKernel
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The kernel of removing one disc, on a compact set

A disc whose interior lies in an open set `W`, its rim outside, has one meridian, and a loop of
`W` off the disc which is null-homotopic in `W` is a product of conjugates of it.  This holds
already on a compact piece of the complement: the disc may later be replaced by anything which
misses this piece.  `W` need not be connected: a loop in another component stays null-homotopic.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_isCompact_mem_normalClosure_meridian`.
-/

open Set Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath RepresentsLoop)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M]

/-- **The kernel of removing one disc lives on a compact set.**  Let the open disc lie in the open
set `W`, its rim outside, let `μ` be a meridian loop, and let the loop `γ` of `W` off the disc be
null-homotopic in `W`.  Then some compact `K` off the disc has the property that in any set
containing it `γ` is null-homotopic or joined to the meridian, and every element representing `γ`
is in the normal closure of the class of `μ`. -/
theorem exists_isCompact_mem_normalClosure_meridian (hopen : IsOpen (J.interior M))
    {W : Set M} (hW : IsOpen W) (hWJ : W ⊆ J.interior M) {D : PlumbedDiscs J M Unit}
    (hD : ∀ x ∈ closedBall (0 : ℂ) 1, D.toFun () (x, 0) ∈ W ↔ ‖x‖ < 1) {x : ℂ} {ρ : ℝ}
    (hm : D.IsMeridian Wᶜ () x ρ) {b : ↥(W \ D.support)} (μ : Path b b)
    (hμ : D.IsMeridianLoop () x ρ μ) (γ : C(Circle, ↥(W \ D.support)))
    (hγ : ((ContinuousMap.inclusion (sdiff_subset : W \ D.support ⊆ W)).comp γ).Nullhomotopic) :
    ∃ K, IsCompact K ∧ K ⊆ W \ D.support ∧ (b : M) ∈ K ∧ (∀ t, (μ t : M) ∈ K) ∧
      ∀ (R : Set M), K ⊆ R → ∀ (bR : R) (μR : Path bR bR) (γR : C(Circle, R)),
        (∀ t, (μR t : M) = μ t) → (∀ z, (γR z : M) = γ z) →
        (γR.Nullhomotopic ∨ Joined bR (γR 1)) ∧ ∀ g : FundamentalGroup R bR, RepresentsLoop g γR →
          g ∈ Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk μR)} := by
  classical
  set V := connectedComponentIn W (b : M) with hV
  have hVW : V ⊆ W := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hW.connectedComponentIn
  have hbV : (b : M) ∈ V := mem_connectedComponentIn b.2.1
  have hVc : IsPathConnected V :=
    hVo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 b.2.1)
  -- the open disc lies in the component of the meridian
  have hball : ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius ∈ 𝓝ˢ (ball (0 : ℂ) 1 ×ˢ ({0} : Set ℂ)) :=
    (isOpen_ball.prod isOpen_ball).mem_nhdsSet.2 (prod_mono (ball_subset_ball one_le_two)
      (singleton_subset_iff.2 (mem_ball_self D.radius_pos)))
  have hfib : (fun z : ℂ => D.toFun () (x, z)) '' closedBall 0 ρ ⊆ V := by
    have hc : IsPreconnected ((fun z : ℂ => D.toFun () (x, z)) '' closedBall 0 ρ) :=
      (convex_closedBall (0 : ℂ) ρ).isPreconnected.image _
        ((D.contMDiffOn ()).continuousOn.comp (by fun_prop) fun z hz =>
          ⟨mem_ball_zero_iff.2 (hm.norm_lt.trans one_lt_two),
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hm.radius_mem.2)⟩)
    refine hc.subset_connectedComponentIn ?_ (image_subset_iff.2 fun z hz =>
      not_not.1 (hm.notMem z (mem_closedBall_zero_iff.1 hz)))
    refine ⟨(ρ : ℂ) * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      simp [abs_of_pos hm.radius_mem.1]
    · simpa using (hμ 0).symm
  have hopenDisc : ∀ y : ℂ, ‖y‖ < 1 → D.toFun () (y, 0) ∈ V := fun y hy => by
    have hc : IsPreconnected ((fun y : ℂ => D.toFun () (y, 0)) '' ball 0 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _
        ((D.contMDiffOn ()).continuousOn.comp (by fun_prop) fun z hz =>
          subset_of_mem_nhdsSet hball ⟨hz, rfl⟩)
    have hxV : D.toFun () (x, 0) ∈ V :=
      hfib ⟨0, mem_closedBall_self hm.radius_mem.1.le, rfl⟩
    rw [hV, connectedComponentIn_eq hxV]
    exact hc.subset_connectedComponentIn ⟨x, mem_ball_zero_iff.2 hm.norm_lt, rfl⟩
      (image_subset_iff.2 fun z hz => (hD z (ball_subset_closedBall hz)).2
        (mem_ball_zero_iff.1 hz)) ⟨y, mem_ball_zero_iff.2 hy, rfl⟩
  have hsupp : W ∩ D.support ⊆ V := by
    rintro z ⟨hzW, hz⟩
    obtain ⟨i, hz'⟩ := mem_iUnion.1 hz
    obtain ⟨y, hy1, rfl⟩ := hz'
    exact hopenDisc y ((hD y hy1).1 hzW)
  have hbase : IsCompact (insert (b : M) (range fun t => (μ t : M))) :=
    (isCompact_range (by fun_prop)).insert _
  have hbase' : insert (b : M) (range fun t => (μ t : M)) ⊆ W \ D.support :=
    insert_subset_iff.2 ⟨b.2, range_subset_iff.2 fun t => (μ t).2⟩
  obtain ⟨c₀, ⟨H⟩⟩ := hγ
  have hHc : IsPreconnected (range fun q => ((H q : W) : M)) :=
    isPreconnected_range (by fun_prop)
  have hHV : (γ 1 : M) ∈ V → ∀ q, ((H q : W) : M) ∈ V := fun h1 q => by
    rw [hV, connectedComponentIn_eq h1]
    exact hHc.subset_connectedComponentIn ⟨(0, 1), congrArg Subtype.val (H.map_zero_left 1)⟩
      (range_subset_iff.2 fun q => (H q).2) (mem_range_self q)
  by_cases h1 : (γ 1 : M) ∈ V
  · -- in the component of the meridian this is the theorem on plumbed discs
    have hVeq : J.interior M \ Vᶜ = V := by
      rw [Set.sdiff_compl, inter_eq_right]
      exact hVW.trans hWJ
    have hAtt : D.AttachedTo Vᶜ := fun i y hy => by
      constructor
      · intro hyV
        exact le_antisymm (mem_closedBall_zero_iff.1 hy)
          (not_lt.1 fun hlt => hyV (hopenDisc y hlt))
      · exact fun hyn hyV => (((hD y hy).1 (hVW hyV)).ne hyn)
    have hmV : D.IsMeridian Vᶜ () x ρ :=
      { hm with notMem := fun z hz hzV => hzV (hfib ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩) }
    have hsub : (J.interior M \ Vᶜ) \ D.support ⊆ W \ D.support := by
      rw [hVeq]
      exact sdiff_subset_sdiff_left hVW
    have hmem : ∀ {y : M}, y ∈ V → y ∉ D.support → y ∈ (J.interior M \ Vᶜ) \ D.support :=
      fun h h' => ⟨hVeq.symm ▸ h, h'⟩
    have hμV : ∀ t, (μ t : M) ∈ V := fun t => by
      rw [hμ t]
      exact hfib ⟨_, by simp [abs_of_pos hm.radius_mem.1, Complex.norm_exp], rfl⟩
    set S := (J.interior M \ Vᶜ) \ D.support with hS
    let bV : S := ⟨b, hmem hbV b.2.2⟩
    let μV : Path bV bV :=
      { toFun := fun t => ⟨μ t, hmem (hμV t) (μ t).2.2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [bV])
        target' := Subtype.ext (by simp [bV]) }
    let γV : C(Circle, S) :=
      ⟨fun z => ⟨γ z, hmem (by
        have := hHV h1 (0, z)
        rwa [H.apply_zero] at this) (γ z).2.2⟩, by fun_prop⟩
    have hc : IsPathConnected (J.interior M \ Vᶜ) := hVeq.symm ▸ hVc
    have : PathConnectedSpace S :=
      isPathConnected_iff_pathConnectedSpace.1
        (isPathConnected_diff_support hopen hVo.isClosed_compl hAtt hc)
    obtain ⟨-, hker⟩ := surjective_map_diff_support_and_ker hopen hVo.isClosed_compl hAtt hc bV
      (x := fun _ => x) (ρ := fun _ => ρ) (fun _ => hmV) (b := fun _ => bV) (fun _ => μV)
      (fun _ t => hμ t) fun _ => Path.refl bV
    obtain ⟨g₀, hg₀⟩ := FundamentalGroup.exists_representsLoop bV γV
    have hg₀ker : inclusionHom (sdiff_subset : S ⊆ J.interior M \ Vᶜ) bV g₀ = 1 := by
      refine ((hg₀.map _).eq_one_iff_nullhomotopic).2
        ⟨⟨(c₀ : M), hVeq.symm ▸ (show (c₀ : M) ∈ V by
          have := hHV h1 (1, 1)
          rwa [H.apply_one] at this)⟩, ⟨?_⟩⟩
      exact
        { toFun := fun q => ⟨((H q : W) : M), hVeq.symm ▸ hHV h1 q⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun z => Subtype.ext ((congrArg Subtype.val (H.map_zero_left z)).trans rfl)
          map_one_left := fun z => Subtype.ext ((congrArg Subtype.val (H.map_one_left z)).trans rfl) }
    have hg₀mem : g₀ ∈ Subgroup.normalClosure {fromPath (Path.Homotopic.Quotient.mk μV)} := by
      have hg' : g₀ ∈ (inclusionHom (sdiff_subset : S ⊆ J.interior M \ Vᶜ) bV).ker :=
        MonoidHom.mem_ker.2 hg₀ker
      unfold inclusionHom at hg'
      have h := hker.le hg'
      simpa [Set.range_unique, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl] using h
    -- bring it down to a compact set
    obtain ⟨q, hq⟩ := hg₀
    set T : Set M := insert (b : M) (range fun t => (μ t : M)) ∪
      ((range fun t => (q t : M)) ∪ range fun z => (γ z : M))
    have hTS : T ⊆ S := union_subset
      (insert_subset_iff.2 ⟨bV.2, range_subset_iff.2 fun t => (μV t).2⟩)
      (union_subset (range_subset_iff.2 fun t => (q t).2) (range_subset_iff.2 fun z => (γV z).2))
    let bT : T := ⟨b, Or.inl (Or.inl rfl)⟩
    let μT : Path bT bT :=
      { toFun := fun t => ⟨μ t, Or.inl (Or.inr (mem_range_self t))⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [bT])
        target' := Subtype.ext (by simp [bT]) }
    let γT : C(Circle, T) := ⟨fun z => ⟨γ z, Or.inr (Or.inr (mem_range_self z))⟩, by fun_prop⟩
    let qT : Path bT (γT 1) :=
      { toFun := fun t => ⟨q t, Or.inr (Or.inl (mem_range_self t))⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [bT, bV])
        target' := Subtype.ext (by simp [γT, γV]) }
    set a := (FundamentalGroup.fundamentalGroupMulEquivOfPath qT).symm
      (FundamentalGroup.circleClass γT)
    have ha : RepresentsLoop a γT := FundamentalGroup.representsLoop_symm_circleClass qT
    have himg : inclusionHom hTS bT (fromPath (Path.Homotopic.Quotient.mk μT)) =
        fromPath (Path.Homotopic.Quotient.mk μV) := rfl
    have haS : inclusionHom hTS bT a ∈ Subgroup.normalClosure
        (inclusionHom hTS bT '' {fromPath (Path.Homotopic.Quotient.mk μT)}) := by
      rw [image_singleton, himg]
      have hconj : IsConj g₀ (inclusionHom hTS bT a) :=
        RepresentsLoop.isConj (γ := γV) ⟨q, hq⟩ (ha.map (ContinuousMap.inclusion hTS))
      obtain ⟨c, hc'⟩ := isConj_iff.1 hconj
      rw [← hc']
      exact Subgroup.normalClosure_normal.conj_mem _ hg₀mem c
    obtain ⟨K, hK, hKS, hKR⟩ := exists_isCompact_mem_normalClosure hTS bT haS
    refine ⟨T ∪ K, (IsCompact.union (hbase.union ((isCompact_range (by fun_prop)).union
      (isCompact_range (by fun_prop)))) hK), union_subset (hTS.trans hsub) (hKS.trans hsub),
      Or.inl (Or.inl (Or.inl rfl)), fun t => Or.inl (Or.inl (Or.inr (mem_range_self t))),
      fun R hR bR μR γR hμR hγR => ?_⟩
    have hTR : T ⊆ R := subset_union_left.trans hR
    obtain rfl : bR = inclusion hTR bT := Subtype.ext (by
      have := hμR 0
      simpa [bT] using this)
    have hμeq : μR = μT.map (ContinuousMap.inclusion hTR).continuous :=
      Path.ext (funext fun t => Subtype.ext (hμR t))
    have hγeq : γR = (ContinuousMap.inclusion hTR).comp γT :=
      ContinuousMap.ext fun z => Subtype.ext (hγR z)
    subst hμeq hγeq
    refine ⟨Or.inr ⟨qT.map (ContinuousMap.inclusion hTR).continuous⟩, fun g hg => ?_⟩
    obtain ⟨c, hc'⟩ := isConj_iff.1 ((ha.map (ContinuousMap.inclusion hTR)).isConj hg)
    rw [← hc']
    refine Subgroup.normalClosure_normal.conj_mem _ ?_ c
    have h := hKR R hTR (subset_union_right.trans hR)
    rw [image_singleton] at h
    exact h
  · -- in another component the null homotopy misses the disc
    have hHd : ∀ q, ((H q : W) : M) ∈ W \ D.support := fun q => ⟨(H q).2, fun hq => h1 (by
      have hqV := hsupp ⟨(H q).2, hq⟩
      rw [hV, connectedComponentIn_eq hqV]
      exact hHc.subset_connectedComponentIn (mem_range_self q)
        (range_subset_iff.2 fun q => (H q).2) ⟨(0, 1), congrArg Subtype.val (H.map_zero_left 1)⟩)⟩
    refine ⟨insert (b : M) (range fun t => (μ t : M)) ∪ range fun q => ((H q : W) : M),
      hbase.union (isCompact_range (by fun_prop)),
      union_subset hbase' (range_subset_iff.2 hHd), Or.inl (Or.inl rfl),
      fun t => Or.inl (Or.inr (mem_range_self t)),
      fun R hR bR μR γR _ hγR => ?_⟩
    have hnull : γR.Nullhomotopic :=
      ⟨⟨(c₀ : M), hR (Or.inr ⟨(1, 1), congrArg Subtype.val (H.map_one_left (1 : Circle))⟩)⟩, ⟨
        { toFun := fun q => ⟨((H q : W) : M), hR (Or.inr (mem_range_self q))⟩
          continuous_toFun := by fun_prop
          map_zero_left := fun z => Subtype.ext
            (((congrArg Subtype.val (H.map_zero_left z)).trans rfl).trans (hγR z).symm)
          map_one_left := fun z => Subtype.ext
            ((congrArg Subtype.val (H.map_one_left z)).trans rfl) }⟩⟩
    refine ⟨Or.inl hnull, fun g hg => ?_⟩
    rw [hg.eq_one_iff_nullhomotopic.2 hnull]
    exact one_mem _

end DiscEmbedding.PlumbedDiscs

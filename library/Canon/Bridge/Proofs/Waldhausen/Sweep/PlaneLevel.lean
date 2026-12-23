import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Manifold3.Sweep.SpansIn
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An innermost essential curve of a plane section

An embedded plane meets the zeros of a function in disjoint circles.  If one of them spans no
disc in the zeros, one does and spans a disc in a closed side: of the circles that span none take
one with the least cell, and replace the cells of the outermost circles inside it by discs in the
zeros.  The rest of its cell is connected and free of zeros, so it lies in one side.

## Main results

* `WaldhausenSphere.Sweep.exists_loop_spansIn_side`
-/

open Set Metric Filter Topology Function Canon Manifold3.Sweep

namespace WaldhausenSphere.Sweep

/-- The cell of a Jordan curve is a disc with the curve as rim and the inside as open disc. -/
theorem exists_discMap_cell {J : Set ℂ} (hJ : Jordan.IsJordanCurve J) :
    ∃ H : ℂ → ℂ, IsDiscMap H ∧ H '' closedBall 0 1 = Jordan.cell J ∧ H '' sphere 0 1 = J ∧
      H '' ball 0 1 = Jordan.inside J := by
  obtain ⟨γ, hγ, hinj, hγr⟩ := hJ
  obtain ⟨H, hHc, hHinj, hHimg, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    (γ' := γ) continuous_subtype_val Circle.coe_injective hγ hinj
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell, hγr] at hHimg
  rw [hcell] at hHc hHinj
  have hsph : H '' sphere 0 1 = J := by
    rw [← hγr, ← Jordan.range_coe_circle, ← range_comp]
    exact congrArg range (funext hHγ)
  refine ⟨H, ⟨hHc, hHinj⟩, hHimg, hsph, ?_⟩
  rw [← closedBall_sdiff_sphere, hHinj.image_sdiff,
    inter_eq_right.2 sphere_subset_closedBall, hHimg, hsph, Jordan.cell, union_sdiff_right,
    (Jordan.disjoint_inside J).sdiff_eq_left]

/-- Disjoint cells inside a Jordan curve do not separate its inside. -/
theorem isPreconnected_inside_sdiff_cells {J : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    {ℳ : Set (Set ℂ)} (hfin : ℳ.Finite) (hM : ∀ M ∈ ℳ, Jordan.IsJordanCurve M)
    (hsub : ∀ M ∈ ℳ, Jordan.cell M ⊆ Jordan.inside J) (hd : ℳ.PairwiseDisjoint Jordan.cell) :
    IsPreconnected (Jordan.inside J \ ⋃ M ∈ ℳ, Jordan.cell M) := by
  obtain ⟨H, hH, -, -, hHball⟩ := exists_discMap_cell hJ
  set φ : ℂ → ℂ := fun w => H (OpenPartialHomeomorph.univBall (0 : ℂ) 1 w)
  have hmem : ∀ w, OpenPartialHomeomorph.univBall (0 : ℂ) 1 w ∈ ball (0 : ℂ) 1 := fun w => by
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) 1).map_source (by simp)
  have hφc : Continuous φ := hH.continuousOn.comp_continuous
    ((OpenPartialHomeomorph.univBall (0 : ℂ) 1).continuousOn.comp_continuous continuous_id
      fun w => by simp) fun w => ball_subset_closedBall (hmem w)
  have hφi : Injective φ := fun a b e => (OpenPartialHomeomorph.univBall (0 : ℂ) 1).injOn
    (by simp) (by simp) (hH.injOn (ball_subset_closedBall (hmem a))
      (ball_subset_closedBall (hmem b)) e)
  have hφr : range φ = Jordan.inside J := by
    rw [← hHball, ← OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos,
      ← (OpenPartialHomeomorph.univBall (0 : ℂ) 1).image_source_eq_target,
      OpenPartialHomeomorph.univBall_source, image_univ, ← range_comp]
    rfl
  have hφo : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hφc hφi fun U hU =>
    isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_plane hU hφc.continuousOn
      hφi.injOn
  set e := hφo.toOpenPartialHomeomorph φ
  choose! K hK hKcell _ _ using fun M (h : M ∈ ℳ) => exists_discMap_cell (hM M h)
  have hKJ : ∀ M ∈ ℳ, ∀ z ∈ closedBall (0 : ℂ) 1, K M z ∈ e.target := fun M hM z hz => by
    simpa [e, hφr] using hsub M hM ((hKcell M hM).le (mem_image_of_mem _ hz))
  have hg : ∀ M ∈ ℳ, IsDiscMap (e.symm ∘ K M) := fun M hM =>
    ⟨e.continuousOn_symm.comp (hK M hM).continuousOn (hKJ M hM),
      e.symm.injOn.comp (hK M hM).injOn (hKJ M hM)⟩
  have hpre : ∀ M ∈ ℳ, (e.symm ∘ K M) '' closedBall 0 1 = φ ⁻¹' Jordan.cell M := by
    intro M hM
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show φ (e.symm (K M z)) ∈ Jordan.cell M
      rw [show φ (e.symm (K M z)) = K M z from e.right_inv (hKJ M hM z hz), ← hKcell M hM]
      exact mem_image_of_mem _ hz
    · intro hw
      obtain ⟨z, hz, hzw⟩ := (hKcell M hM).ge hw
      refine ⟨z, hz, ?_⟩
      rw [comp_apply, hzw]
      exact e.left_inv (by simp [e])
  have hU : IsPreconnected (⋃ M ∈ hfin.toFinset, (e.symm ∘ K M) '' closedBall 0 1)ᶜ :=
    isPreconnected_of_forall_pair fun a ha b hb =>
      ⟨connectedComponentIn _ b, connectedComponentIn_subset _ _,
        mem_connectedComponentIn_compl_discs _ (fun M hM => hg M (hfin.mem_toFinset.1 hM))
          (fun M hM M' hM' hne => by
            simp only [Finset.mem_coe, Finite.mem_toFinset] at hM hM'
            simp only [onFun, hpre M hM, hpre M' hM']
            exact (hd hM hM' hne).preimage φ) ha hb,
        mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩
  have heq : (⋃ M ∈ hfin.toFinset, (e.symm ∘ K M) '' closedBall 0 1)ᶜ =
      (φ ⁻¹' ⋃ M ∈ ℳ, Jordan.cell M)ᶜ := by
    simp only [Finite.mem_toFinset, preimage_iUnion]
    congr 1
    exact iUnion₂_congr hpre
  rw [heq, ← preimage_compl] at hU
  rw [← hφr, Set.sdiff_eq, inter_comm, ← image_preimage_eq_inter_range]
  exact hU.image _ hφc.continuousOn

variable {E : Type*} [TopologicalSpace E] [T2Space E] {G : E → ℝ} {P : ℂ → E}

omit [T2Space E] in
/-- The map given on finitely many disjoint closed sets and on a closed set, in agreement on the
intersections, is continuous. -/
theorem continuousOn_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {A : ι → Set ℂ}
    (hA : ∀ i ∈ s, IsClosed (A i)) {F : ℂ → E} (hF : ∀ i ∈ s, ContinuousOn F (A i)) :
    ContinuousOn F (⋃ i ∈ s, A i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert i s _ hfin ih =>
    rw [biUnion_insert]
    exact (hF i (mem_insert i s)).union_of_isClosed
      (ih (fun j hj => hA j (mem_insert_of_mem i hj)) fun j hj => hF j (mem_insert_of_mem i hj))
      (hA i (mem_insert i s)) (hfin.isClosed_biUnion fun j hj => hA j (mem_insert_of_mem i hj))

/-- If a plane meets the zeros in circles and one of them spans no disc in the zeros, one such
circle spans a disc in a closed side. -/
theorem exists_loop_spansIn_side (hG : Continuous G) (hP : IsEmbedding P)
    (hK : IsCompact {w | G (P w) = 0}) (harc : HasArcs {w | G (P w) = 0})
    {γ : C(Circle, ℂ)} (hγ : Injective γ) (hγK : range γ ⊆ {w | G (P w) = 0})
    (hess : ∀ u : ℂ → ℂ, ContinuousOn u (sphere 0 1) → InjOn u (sphere 0 1) →
      u '' sphere 0 1 = range γ → ¬SpansIn (P ∘ u) {x | G x = 0}) :
    ∃ u : ℂ → ℂ, ContinuousOn u (sphere 0 1) ∧ InjOn u (sphere 0 1) ∧
      u '' sphere 0 1 ⊆ {w | G (P w) = 0} ∧ ¬SpansIn (P ∘ u) {x | G x = 0} ∧
      (SpansIn (P ∘ u) {x | G x ≤ 0} ∨ SpansIn (P ∘ u) {x | 0 ≤ G x}) := by
  classical
  set K := {w | G (P w) = 0}
  set 𝒦 := connectedComponentIn K '' K
  have hfin : 𝒦.Finite := finite_image_connectedComponentIn hK harc
  have hJ : ∀ J ∈ 𝒦, Jordan.IsJordanCurve J := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hcr⟩ := exists_circle_range_eq hK harc hx
    exact ⟨c, c.continuous, hc, hcr⟩
  have hd : 𝒦.PairwiseDisjoint id := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    refine disjoint_left.2 fun z hzx hzy => hne ?_
    rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]
  have hsub : ∀ J ∈ 𝒦, J ⊆ K := by
    rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset _ _
  choose! H hH hHc hHs hHb using fun J (h : J ∈ 𝒦) => exists_discMap_cell (hJ J h)
  -- the curves that span no disc in the zeros
  set ℰ := {J ∈ 𝒦 | ¬SpansIn (P ∘ H J) {x | G x = 0}}
  have hℰ : ℰ.Nonempty := by
    obtain ⟨x, hx⟩ : (range γ).Nonempty := range_nonempty _
    have hJ' : connectedComponentIn K x ∈ 𝒦 := mem_image_of_mem _ (hγK hx)
    refine ⟨_, hJ', fun h => ?_⟩
    obtain ⟨v, hv, hvi, hvr⟩ := exists_loop_of_circle γ hγ
    refine hess v hv hvi hvr (h.of_image_subset ?_ ?_ (hP.continuous.comp_continuousOn hv) ?_)
    · exact hP.continuous.comp_continuousOn
        ((hH _ hJ').continuousOn.mono sphere_subset_closedBall)
    · exact hP.injective.comp_injOn ((hH _ hJ').injOn.mono sphere_subset_closedBall)
    · rw [image_comp, image_comp, hHs _ hJ', hvr]
      exact image_mono ((isPreconnected_range γ.continuous).subset_connectedComponentIn hx hγK)
  obtain ⟨J, hJℰ, hmin⟩ := Set.Finite.exists_minimalFor' (fun J => Jordan.cell J) ℰ
    ((hfin.subset (sep_subset _ _)).image _) hℰ
  obtain ⟨hJ𝒦, hJn⟩ := hJℰ
  refine ⟨H J, (hH J hJ𝒦).continuousOn.mono sphere_subset_closedBall,
    (hH J hJ𝒦).injOn.mono sphere_subset_closedBall, (hHs J hJ𝒦).le.trans (hsub J hJ𝒦), hJn, ?_⟩
  -- the curves inside it
  set ℐ := {L ∈ 𝒦 | L ⊆ Jordan.inside J}
  have hcellin : ∀ L ∈ ℐ, Jordan.cell L ⊆ Jordan.inside J := fun L hL => by
    obtain ⟨x, hx⟩ := (hJ L hL.1).nonempty
    exact (hJ J hJ𝒦).cell_subset_inside_of_mem (hJ L hL.1) (hd hL.1 hJ𝒦 fun e =>
      (Jordan.disjoint_inside J).le_bot ⟨hL.2 hx, e ▸ hx⟩) hx (Or.inl (hL.2 hx))
  have hnull : ∀ L ∈ ℐ, SpansIn (P ∘ H L) {x | G x = 0} := fun L hL => by
    by_contra h
    have := hmin ⟨hL.1, h⟩ ((hcellin L hL).trans (Jordan.inside_subset_cell J))
    obtain ⟨x, hx⟩ := (hJ J hJ𝒦).nonempty
    exact (Jordan.disjoint_inside J).le_bot
      ⟨hcellin L hL (this (Jordan.subset_cell J hx)), hx⟩
  set ℳ := {L ∈ ℐ | ∀ L' ∈ ℐ, L ⊆ Jordan.cell L' → L' = L}
  have hℳfin : ℳ.Finite := hfin.subset fun L hL => hL.1.1
  have hcover : ∀ L ∈ ℐ, ∃ M ∈ ℳ, L ⊆ Jordan.cell M := by
    intro L hL
    obtain ⟨M, ⟨hM, hLM⟩, hmax⟩ := Set.Finite.exists_maximalFor' (fun J => Jordan.cell J)
      {M ∈ ℐ | L ⊆ Jordan.cell M} ((hfin.subset fun M hM => hM.1.1).image _)
      ⟨L, hL, Jordan.subset_cell L⟩
    refine ⟨M, ⟨hM, fun L' hL' hML' => ?_⟩, hLM⟩
    by_contra hne
    obtain ⟨x, hx⟩ := (hJ M hM.1).nonempty
    have hMin : Jordan.cell M ⊆ Jordan.inside L' := (hJ L' hL'.1).cell_subset_inside_of_mem
      (hJ M hM.1) (hd hM.1 hL'.1 (Ne.symm hne)) hx (hML' hx)
    have := hmax ⟨hL', hLM.trans (hMin.trans (Jordan.inside_subset_cell L'))⟩
      (hMin.trans (Jordan.inside_subset_cell L'))
    obtain ⟨y, hy⟩ := (hJ L' hL'.1).nonempty
    exact (Jordan.disjoint_inside L').le_bot ⟨hMin (this (Jordan.subset_cell L' hy)), hy⟩
  have hoff : ∀ M ∈ ℳ, ∀ M' ∈ ℳ, M ≠ M' → Disjoint M (Jordan.cell M') := fun M hM M' hM' hne =>
    disjoint_left.2 fun x hx hx' => by
      have := (hJ M' hM'.1.1).cell_subset_inside_of_mem (hJ M hM.1.1) (hd hM.1.1 hM'.1.1 hne)
        hx hx'
      exact hne (hM.2 M' hM'.1 ((Jordan.subset_cell M).trans
        (this.trans (Jordan.inside_subset_cell M')))).symm
  have hdis : ℳ.PairwiseDisjoint Jordan.cell := fun M hM M' hM' hne => by
    rw [onFun]
    have hpre : IsPreconnected (Jordan.cell M) := by
      rw [← hHc M hM.1.1]
      exact (hH M hM.1.1).isPreconnected_image
    have hmiss : Disjoint (Jordan.cell M) M' := (hoff M' hM' M hM (Ne.symm hne)).symm
    obtain ⟨x, hx⟩ := (hJ M hM.1.1).nonempty
    have hxout : x ∈ Jordan.outside M' := (Jordan.mem_inside_or_mem_outside
      fun h => disjoint_left.1 (hd hM.1.1 hM'.1.1 hne) hx h).resolve_left fun h =>
        disjoint_left.1 (hoff M hM M' hM' hne) hx (Or.inl h)
    exact ((Jordan.disjoint_cell_outside M').mono_right
      (Jordan.subset_outside_of_isPreconnected hpre hmiss (Jordan.subset_cell M hx) hxout)).symm
  set cells := ⋃ M ∈ ℳ, Jordan.cell M
  have hR : IsPreconnected (Jordan.inside J \ cells) := isPreconnected_inside_sdiff_cells
    (hJ J hJ𝒦) hℳfin (fun M hM => hJ M hM.1.1) (fun M hM => hcellin M hM.1) hdis
  have hR0 : ∀ w ∈ Jordan.inside J \ cells, G (P w) ≠ 0 := by
    rintro w ⟨hw, hwc⟩ h0
    have hL : connectedComponentIn K w ∈ ℐ := by
      refine ⟨mem_image_of_mem _ h0, ?_⟩
      refine Jordan.subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
        (hd (mem_image_of_mem _ h0) hJ𝒦 fun e => ?_) (mem_connectedComponentIn h0) hw
      exact (Jordan.disjoint_inside J).le_bot ⟨hw, e ▸ mem_connectedComponentIn h0⟩
    obtain ⟨M, hM, hLM⟩ := hcover _ hL
    exact hwc (mem_biUnion hM (hLM (mem_connectedComponentIn h0)))
  -- the discs in the zeros
  have : Nonempty E := ⟨P 0⟩
  choose! Fd hFd hFdY hFdeq using fun L (h : L ∈ ℐ) => hnull L h
  set F : ℂ → E := fun w => if h : ∃ M ∈ ℳ, w ∈ Jordan.cell M then
    Fd h.choose (invFunOn (H h.choose) (closedBall 0 1) w) else P w
  have hFcell : ∀ M ∈ ℳ, ∀ w ∈ Jordan.cell M,
      F w = Fd M (invFunOn (H M) (closedBall 0 1) w) := fun M hM w hw => by
    have hex : ∃ M ∈ ℳ, w ∈ Jordan.cell M := ⟨M, hM, hw⟩
    have heq : hex.choose = M := by
      by_contra hne
      exact disjoint_left.1 (hdis hex.choose_spec.1 hM hne) hex.choose_spec.2 hw
    simp only [F, dif_pos hex, heq]
  have hrim : ∀ M ∈ ℳ, ∀ w ∈ M, F w = P w := fun M hM w hw => by
    rw [hFcell M hM w (Jordan.subset_cell M hw)]
    obtain ⟨z, hz, rfl⟩ := (hHs M hM.1.1).ge hw
    rw [(hH M hM.1.1).injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz), hFdeq M hM.1 hz]
    rfl
  set A := Jordan.cell J \ ⋃ M ∈ ℳ, Jordan.inside M
  have hA : IsClosed A := (hJ J hJ𝒦).isCompact_cell.isClosed.sdiff (isOpen_biUnion fun M hM =>
    Jordan.isOpen_inside (hJ M hM.1.1).isCompact.isClosed)
  have hAF : EqOn F P A := fun w hw => by
    by_cases hex : ∃ M ∈ ℳ, w ∈ Jordan.cell M
    · obtain ⟨M, hM, hwM⟩ := hex
      exact hrim M hM w (hwM.resolve_left fun h => hw.2 (mem_biUnion hM h))
    · simp only [F, dif_neg hex]
  have hcov : Jordan.cell J ⊆ cells ∪ A := fun w hw => by
    by_cases h : w ∈ cells
    · exact Or.inl h
    · exact Or.inr ⟨hw, fun h' => h (iUnion₂_mono (fun M _ => Jordan.inside_subset_cell M) h')⟩
  have hcellclosed : ∀ M ∈ ℳ, IsClosed (Jordan.cell M) := fun M hM =>
    (hJ M hM.1.1).isCompact_cell.isClosed
  have hFc : ContinuousOn F (Jordan.cell J) := by
    refine ((continuousOn_biUnion hℳfin hcellclosed fun M hM => ?_).union_of_isClosed
      (hP.continuous.continuousOn.congr hAF) (hℳfin.isClosed_biUnion hcellclosed) hA).mono hcov
    refine ((hFd M hM.1).comp ?_ fun w hw => ?_).congr (hFcell M hM)
    · exact hHc M hM.1.1 ▸ Jordan.continuousOn_invFunOn (isCompact_closedBall _ _)
        (hH M hM.1.1).continuousOn (hH M hM.1.1).injOn
    · exact invFunOn_mem ((hHc M hM.1.1).ge hw)
  have hrest : ∀ S : Set E, {x | G x = 0} ⊆ S → (∀ w ∈ Jordan.inside J \ cells, P w ∈ S) →
      SpansIn (P ∘ H J) S := by
    intro S hS0 hS
    refine ⟨F ∘ H J, hFc.comp (hH J hJ𝒦).continuousOn (mapsTo_iff_image_subset.2 (hHc J hJ𝒦).le),
      fun z hz => ?_, fun z hz => ?_⟩
    · have hw : H J z ∈ Jordan.cell J := (hHc J hJ𝒦).le (mem_image_of_mem _ hz)
      by_cases hc : H J z ∈ cells
      · obtain ⟨M, hM, hwM⟩ := mem_iUnion₂.1 hc
        rw [comp_apply, hFcell M hM _ hwM]
        exact hS0 (hFdY M hM.1 (invFunOn_mem ((hHc M hM.1.1).ge hwM)))
      · rw [comp_apply, hAF ((hcov hw).resolve_left hc)]
        rcases hw with h | h
        · exact hS _ ⟨h, hc⟩
        · exact hS0 (hsub J hJ𝒦 h)
    · refine hAF ⟨(hHc J hJ𝒦).le (mem_image_of_mem _ (sphere_subset_closedBall hz)), fun h => ?_⟩
      obtain ⟨M, hM, hwM⟩ := mem_iUnion₂.1 h
      exact (Jordan.disjoint_inside J).le_bot
        ⟨hcellin M hM.1 (Or.inl hwM), (hHs J hJ𝒦).le (mem_image_of_mem _ hz)⟩
  by_cases hpos : ∃ w ∈ Jordan.inside J \ cells, 0 < G (P w)
  · obtain ⟨w₀, hw₀, hpos⟩ := hpos
    refine Or.inr (hrest _ (fun x (hx : G x = 0) => show 0 ≤ G x from hx.ge) fun w hw => ?_)
    by_contra hlt
    obtain ⟨v, hv, hv0⟩ := hR.intermediate_value hw hw₀ (hG.comp hP.continuous).continuousOn
      (show (0 : ℝ) ∈ Icc (G (P w)) (G (P w₀)) from ⟨(not_le.1 hlt).le, hpos.le⟩)
    exact hR0 v hv hv0
  · push Not at hpos
    exact Or.inl (hrest _ (fun x (hx : G x = 0) => show G x ≤ 0 from hx.le) hpos)

end WaldhausenSphere.Sweep

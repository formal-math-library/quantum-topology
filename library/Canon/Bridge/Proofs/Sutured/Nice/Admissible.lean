/-
A diagram with a nice picture is admissible.
-/
import Canon.Bridge.Proofs.Sutured.Nice.DartSquares
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.Sutured.Decomposition.NicePicture
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.PeriodicWeight

/-!
# A nice picture gives admissibility

A periodic domain without negative multiplicities, put zero outside the surface, is constant on
the regions of the fine pair and balanced at its crossings.  The fine pair is nice, so the domain
does not jump along the first family, and then it vanishes, as every part of the surface off
either family has a marked point.

## Main results

* `Sutured.Nice.subset_image_component`, `Sutured.Nice.regionOf_inclusion`: the regions away
  from the boundary are the same in both surfaces.
* `Sutured.Nice.isAdmissible_of_nicePicture`: the theorem.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The component of a point of no outer region has compact closure. -/
theorem isCompact_closure_component {p : D.Surface}
    (hp : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
    (hout : p ∉ D.outerRegions) :
    IsCompact (closure (connectedComponentIn
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p)) := by
  set K := connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p
  have hbd : Disjoint (closure (D.inclusion '' K)) ((𝓡∂ 3).boundary M) :=
    disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => hout ⟨hp, h⟩)
  have hlev : closure (D.inclusion '' K) ⊆ range D.inclusion := by
    have h0 : closure (D.inclusion '' K) ⊆ {q | D.height q = 0} :=
      closure_minimal (by
        rintro _ ⟨z, -, rfl⟩
        exact (D.range_inclusion.subset (mem_range_self z)).2)
        (isClosed_eq D.isGradientLike.2.1.continuous continuous_const)
    intro q hq
    rw [D.range_inclusion]
    refine ⟨?_, h0 hq⟩
    by_contra hqi
    rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff, not_not] at hqi
    exact Set.disjoint_left.1 hbd hq hqi
  refine (D.isEmbedding.isCompact_iff).2 ?_
  rw [D.isEmbedding.isInducing.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset hlev]
  exact isClosed_closure.isCompact

/-- A connected set off the circles in a surface into which that of the diagram is embedded
openly stays in the component of a point of no outer region, and so does its closure. -/
theorem subset_image_component {X : Type*} [TopologicalSpace X] [T2Space X] {ι : D.Surface → X}
    (hι : Topology.IsOpenEmbedding ι) {R : Set X} (hR : IsPreconnected R)
    (hoff : ∀ z, ι z ∈ R → z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
    {p : D.Surface} (hpR : ι p ∈ R) (hout : p ∉ D.outerRegions) :
    R ⊆ ι '' connectedComponentIn
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p ∧
      closure R ⊆ range ι := by
  set O := (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
  set K := connectedComponentIn O p
  have hOo : IsOpen O := ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed).union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed)).isOpen_compl
  have := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : IsClosed (ι '' closure K) :=
    ((isCompact_closure_component D (hoff p hpR) hout).image hι.continuous).isClosed
  have hsub : R ⊆ ι '' K := by
    refine hR.subset_left_of_subset_union (v := (ι '' closure K)ᶜ)
      (hι.isOpenMap _ hOo.connectedComponentIn) hcl.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono subset_closure)) (fun q hq => ?_)
      ⟨_, hpR, p, mem_connectedComponentIn (hoff p hpR), rfl⟩
    by_cases hqc : q ∈ ι '' closure K
    · obtain ⟨z, hz, rfl⟩ := hqc
      have hzO : z ∈ O := hoff z hq
      refine Or.inl ⟨z, ?_, rfl⟩
      obtain ⟨w, hw, hwK⟩ := mem_closure_iff.1 hz _ hOo.connectedComponentIn
        (mem_connectedComponentIn hzO)
      show z ∈ connectedComponentIn O p
      rw [connectedComponentIn_eq hwK, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzO
    · exact Or.inr hqc
  exact ⟨hsub, (closure_minimal (hsub.trans (image_mono subset_closure)) hcl).trans
    (image_subset_range _ _)⟩

variable {D} {C : SurfaceCut D.Surface} (N : D.NicePicture C)

/-- The points of the coarse families in the surface. -/
theorem preimage_union (c : Bool) : N.inclusion ⁻¹' N.coarse.union c =
    Manifold3.circleSet (if c then D.upper else D.lower) := by
  ext p
  cases c <;> simp [FloerAnalysis.Cells.CurvePair.union, FloerAnalysis.curveUnion,
    Manifold3.circleSet, N.coarse_false, N.coarse_true, N.injective.eq_iff]

/-- The points off the circles of the diagram. -/
theorem preimage_off : N.inclusion ⁻¹' N.coarse.off =
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ := by
  ext p
  have hf := Set.ext_iff.1 (preimage_union N false) p
  have ht := Set.ext_iff.1 (preimage_union N true) p
  simp only [mem_preimage, Bool.false_eq_true, if_false, if_true] at hf ht
  simp [N.coarse.mem_off_iff, Bool.forall_bool, hf, ht]

/-- The inclusion is an open embedding. -/
theorem isOpenEmbedding_inclusion : Topology.IsOpenEmbedding N.inclusion :=
  .of_continuous_injective_isOpenMap N.isLocalDiffeomorph.isLocalHomeomorph.continuous N.injective
    N.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- Away from the boundary the regions are the same in both surfaces. -/
theorem regionOf_inclusion {p : D.Surface}
    (hp : p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
    (hout : p ∉ D.outerRegions) : N.coarse.regionOf (N.inclusion p) = N.inclusion ''
      connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p := by
  have he := isOpenEmbedding_inclusion N
  have hO := preimage_off N
  have hpoff : N.inclusion p ∈ N.coarse.off := (Set.ext_iff.1 hO p).2 hp
  refine Subset.antisymm (subset_image_component D he isPreconnected_connectedComponentIn
    (fun z hz => (Set.ext_iff.1 hO z).1 (connectedComponentIn_subset N.coarse.off _ hz))
    (mem_connectedComponentIn hpoff) hout).1 ?_
  refine (isPreconnected_connectedComponentIn.image _
    he.continuous.continuousOn).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn hp, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (Set.ext_iff.1 hO z).2 (connectedComponentIn_subset _ p hz)

include N in
/-- A diagram with a nice picture is admissible. -/
theorem isAdmissible_of_nicePicture : D.IsAdmissible := by
  classical
  intro φ hφ hpos
  set P := N.fine
  set R := N.refinement
  have he := isOpenEmbedding_inclusion N
  have hoff := preimage_off N
  set O := (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
  set f : N.Closed → ℤ := fun q =>
    if h : ∃ p, p ∉ D.outerRegions ∧ N.inclusion p = q then φ h.choose else 0
  have hfi : ∀ p, p ∈ O → f (N.inclusion p) = φ p := fun p hp => by
    by_cases ho : p ∈ D.outerRegions
    · simp only [f]
      rw [dif_neg, hφ.2.1 p ho]
      rintro ⟨z, hz, hzp⟩
      exact hz (N.injective hzp ▸ ho)
    · have h : ∃ z, z ∉ D.outerRegions ∧ N.inclusion z = N.inclusion p := ⟨p, ho, rfl⟩
      simp only [f]
      rw [dif_pos h, N.injective h.choose_spec.2]
  have hf_exists : ∀ q, f q ≠ 0 → ∃ p, p ∉ D.outerRegions ∧ N.inclusion p = q := fun q hq => by
    by_contra h
    exact hq (dif_neg h)
  have hconst : N.coarse.IsRegionConstant f := by
    intro q hq r hr
    have hrq : N.coarse.regionOf q = N.coarse.regionOf r := connectedComponentIn_eq hr
    have key : ∀ a, a ∈ N.coarse.off → f a ≠ 0 → ∀ b ∈ N.coarse.regionOf a, f b = f a := by
      intro a ha hfa b hb
      obtain ⟨p, hp, rfl⟩ := hf_exists a hfa
      have hpO : p ∈ O := hoff ▸ ha
      rw [regionOf_inclusion N hpO hp] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      have hzO : z ∈ O := connectedComponentIn_subset _ _ hz
      rw [hfi z hzO, hfi p hpO]
      exact hφ.1 p ⟨mem_univ _, hpO⟩ z (by rwa [← compl_eq_univ_sdiff])
    by_cases hfq : f q = 0
    · by_contra hne
      refine hne (key r (connectedComponentIn_subset _ _ hr) (fun h => hne (h.trans hfq.symm)) q
        (hrq ▸ mem_connectedComponentIn hq)).symm
    · exact key q hq hfq r hr
  have hrc := R.isRegionConstant hconst
  set g := P.dartValue f
  have hnonneg : ∀ q, q ∈ N.coarse.off → 0 ≤ f q := fun q hq => by
    by_contra hneg
    obtain ⟨p, -, rfl⟩ := hf_exists q (by omega)
    have hpO : p ∈ O := hoff ▸ hq
    exact hneg (hfi p hpO ▸ hpos p ⟨mem_univ _, hpO⟩)
  have hfW : ∀ w ∈ N.marked, f w = 0 := fun w hw => by
    by_contra h
    obtain ⟨p, hp, rfl⟩ := hf_exists w h
    exact hp (N.mem_outerRegions p hw)
  have hgW : ∀ e, P.IsMarked N.marked e → g e = 0 := fun e he => by
    obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 he
    exact (hrc _ (P.cornerPoint_mem_off e) q hq).symm.trans (hfW q hqW)
  have hbal : ∀ p j, g (p, j) + g (p, j + 2) = g (p, j + 1) + g (p, j + 3) := by
    intro p
    suffices h : g (p, 0) + g (p, 2) = g (p, 1) + g (p, 3) by
      intro j
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp only [zero_add, show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
          show (1 : ZMod 4) + 3 = 0 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
          show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
          show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl,
          show (3 : ZMod 4) + 3 = 2 from rfl] <;> linarith
    by_cases hp : (p : N.Closed) ∈ N.coarse.crossings
    · set p₀ : N.coarse.Crossing := ⟨p, hp⟩
      show P.dartValue f (p, 0) + P.dartValue f (p, 2) = P.dartValue f (p, 1) + P.dartValue f (p, 3)
      rw [show p = ⟨(p₀ : N.Closed), R.crossings_subset p₀.2⟩ from rfl, R.dartValue_eq hconst,
        R.dartValue_eq hconst, R.dartValue_eq hconst, R.dartValue_eq hconst]
      set F := N.coarse.frame p₀
      have hpU : (p : N.Closed) ∈ range N.inclusion := by
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp.1
        exact ⟨D.lower i t, (N.coarse_false i t).symm.trans ht⟩
      obtain ⟨ρ, hρ, hρ1, χ, -, hχt, hχs, hχ⟩ := F.isPositive.exists_unit
        (r := 1) (by simp [F.target_eq])
        (he.isOpen_range.mem_nhds (F.symm_zero.symm ▸ hpU)) one_pos
      obtain ⟨z, hz⟩ := hpU
      have : Nonempty D.Surface := ⟨z⟩
      set Ψ := (he.toOpenPartialHomeomorph N.inclusion).trans χ
      have hΨs : ∀ x, x ∈ Ψ.source ↔ N.inclusion x ∈ χ.source := fun x => by simp [Ψ]
      have hΨt : Ψ.target = ball 0 1 := by
        ext w
        simp only [Ψ, OpenPartialHomeomorph.trans_target, he.toOpenPartialHomeomorph_target,
          mem_inter_iff, mem_preimage, hχt, and_iff_left_iff_imp]
        exact fun hw => hχs (χ.map_target (hχt ▸ hw))
      have hΨinv : ∀ w ∈ ball (0 : ℂ) 1, N.inclusion (Ψ.symm w) = F.chart.symm ((ρ : ℂ) * w) :=
        fun w hw => by
          rw [← (hχ w hw).2]
          exact (he.toOpenPartialHomeomorph N.inclusion).right_inv
            (by simpa using hχs (χ.map_target (hχt ▸ hw)))
      have hρw : ∀ w ∈ ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw =>
        F.target_eq ▸ (hχ w hw).1
      have hax : ∀ x ∈ Ψ.source, (x ∈ Manifold3.circleSet D.lower ↔ (Ψ x).im = 0) ∧
          (x ∈ Manifold3.circleSet D.upper ↔ (Ψ x).re = 0) := fun x hx => by
        have hw : Ψ x ∈ ball (0 : ℂ) 1 := hΨt ▸ Ψ.map_source hx
        have hf := Set.ext_iff.1 (preimage_union N false) x
        have ht := Set.ext_iff.1 (preimage_union N true) x
        simp only [mem_preimage, Bool.false_eq_true, if_false, if_true] at hf ht
        have hm := F.mem_union_iff _ (hρw _ hw)
        rw [← hΨinv _ hw, Ψ.left_inv hx, hf, ht] at hm
        simpa [hρ.ne'] using hm
      have hcz : N.inclusion (Ψ.symm 0) = N.inclusion z := by
        rw [hΨinv 0 (mem_ball_self one_pos), mul_zero, F.symm_zero, hz]
      have hsrc : z ∈ Ψ.source :=
        N.injective hcz ▸ Ψ.map_target (hΨt ▸ mem_ball_self one_pos)
      have hzab : z ∈ Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper := by
        have hf := Set.ext_iff.1 (preimage_union N false) z
        have ht := Set.ext_iff.1 (preimage_union N true) z
        simp only [mem_preimage, Bool.false_eq_true, if_false, if_true, hz] at hf ht
        exact ⟨hf.1 hp.1, ht.1 hp.2⟩
      have h0 : Ψ z = 0 := by
        rw [← N.injective hcz, Ψ.right_inv (hΨt ▸ mem_ball_self one_pos)]
      have hsum := FloerAnalysis.DomainBoundary.alternatingSum_eq_zero hφ hzab
        (FloerAnalysis.CornerChart.isCrossingChart_onUniv hΨt hsrc h0 hax)
      have hval : ∀ j : ZMod 4, φ (FloerAnalysis.quadrantPoint
          (FloerAnalysis.CornerChart.onUniv Ψ) j) = N.coarse.dartValue f (p₀, j) := by
        intro j
        set m := (1 + Complex.I) / 2 * Complex.I ^ j.val
        have hm : m ∈ HeegaardFloer.sector j := FloerAnalysis.CornerChart.middle_mem_sector j
        have hm' := (FloerAnalysis.Cells.mem_sector_iff_dir).1 hm
        have hρm : (ρ : ℂ) * m ∈ HeegaardFloer.sector j := by
          refine (FloerAnalysis.Cells.mem_sector_iff_dir).2 ⟨hρw m hm'.1, ?_, ?_⟩
          · rw [mul_left_comm, Complex.re_ofReal_mul]; exact mul_pos hρ hm'.2.1
          · rw [mul_left_comm, Complex.im_ofReal_mul]; exact mul_pos hρ hm'.2.2
        show φ (Ψ.symm m) = _
        have hin : N.inclusion (Ψ.symm m) ∈ N.coarse.cornerRegion (p₀, j) :=
          N.coarse.quarter_subset_cornerRegion (p₀, j) ⟨_, hρm, (hΨinv m hm'.1).symm⟩
        rw [← hfi _ ((Set.ext_iff.1 hoff _).1 (connectedComponentIn_subset N.coarse.off _ hin))]
        exact hconst _ (N.coarse.cornerPoint_mem_off _) _ hin
      simp only [FloerAnalysis.CornerChart.alternatingSum, hval] at hsum
      linarith
    · obtain ⟨j, hj, h1, h2⟩ := R.exists_isExtra hp
      have e1 : g (p, j - 1) = g (p, j) := R.dartValue_sub_one hconst h1
      have e2 : g (p, j + 2 - 1) = g (p, j + 2) := R.dartValue_sub_one hconst h2
      rcases hj with rfl | rfl <;>
        simp only [zero_add, show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl,
          show (1 : ZMod 4) - 1 = 0 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
          show (3 : ZMod 4) - 1 = 2 from rfl] at e1 e2 <;> omega
  -- the map of the fine pair
  set Q := dartSquares P.dartMap (P.IsMarked N.marked) (P.isMarked_next_iff N.marked)
  have hface : ∀ e, g (P.dartMap.next e) = g e := hrc.isFaceConstant
  have hface' : ∀ e, g (P.dartMap.next.symm e) = g e := fun e => by
    simpa using (hface (P.dartMap.next.symm e)).symm
  have hgA : ∀ e : P.Dart, g (Q.sA e) = g e := fun e => by
    simp only [Q, dartSquares]; cases P.dartMap.colour e
    exacts [hface e, hface' e]
  have hgB : ∀ e : P.Dart, g (Q.sB e) = g e := fun e => by
    simp only [Q, dartSquares]; cases P.dartMap.colour e
    exacts [hface' e, hface e]
  have hrots : ∀ e : P.Dart, P.dartMap.rot.symm e = (e.1, e.2 - 1) := fun e => by
    rw [Equiv.symm_apply_eq, FloerAnalysis.Cells.CurvePair.dartMap_rot, sub_add_cancel]
  have hpred : ∀ j : ZMod 4, FloerAnalysis.Cells.endFamily (j - 1) =
      (!FloerAnalysis.Cells.endFamily j) ∧ j - 1 - 1 = j + 2 ∧ j + 3 = j - 1 ∧ j + 1 + 1 = j + 2 :=
    by decide
  have hvertex : ∀ d : P.Dart, g d - g (Q.fA d) = g (Q.fB d) - g (Q.fA (Q.fB d)) := by
    rintro ⟨p, j⟩
    obtain ⟨h1, h2, h3, h4⟩ := hpred j
    have := hbal p j
    simp only [Q, dartSquares]
    cases hcc : FloerAnalysis.Cells.endFamily j <;>
      simp [FloerAnalysis.Cells.CurvePair.family, hcc, hrots, h1,
        FloerAnalysis.Cells.endFamily_add_one, h2, h3, h4] at this ⊢ <;> linarith
  have hnice : ∀ d, ¬ P.IsMarked N.marked d → Q.sA (Q.sB d) = Q.sB (Q.sA d) := fun d hd => by
    have h4 : P.dartMap.next (P.dartMap.next (P.dartMap.next (P.dartMap.next d))) = d := by
      rcases N.isNice.square_or_bigon hd with h | h
      · exact h.1
      · rw [h, h]
    have h2 : P.dartMap.next (P.dartMap.next d) =
        P.dartMap.next.symm (P.dartMap.next.symm d) := by
      rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, h4]
    have hcs : ∀ x, P.family (P.dartMap.next.symm x) = !P.family x := colour_next_symm P.dartMap
    have hcn : ∀ x, P.family (P.dartMap.next x) = !P.family x := P.dartMap.colour_next
    simp only [Q, dartSquares]
    cases hcd : P.family d <;> simp [hcd, hcs, hcn, h2]
  have hreach : ∀ T : Set P.Dart, T.Nonempty →
      (∀ d ∈ T, Q.sA d ∈ T ∧ Q.sB d ∈ T ∧ Q.fB d ∈ T) →
        ∃ d ∈ T, P.IsMarked N.marked d := by
    intro T hT hcl
    by_contra! hno
    have hn : ∀ e, e ∈ T → P.dartMap.next e ∈ T ∧ P.dartMap.next.symm e ∈ T := fun e he => by
      obtain ⟨hA, hB, -⟩ := hcl e he
      simp only [Q, dartSquares] at hA hB
      cases hc : P.dartMap.colour e <;> simp only [hc, cond_true, cond_false] at hA hB
      exacts [⟨hA, hB⟩, ⟨hB, hA⟩]
    have hnx : ∀ e, P.dartMap.next e ∈ T ↔ e ∈ T :=
      fun e => ⟨fun h => by simpa using (hn _ h).2, fun h => (hn e h).1⟩
    have h0 := N.isNice.eq_zero_of_no_jump N.marked_subset_off (c := true)
      (N.exists_marked (!true)) (g := fun e => if e ∈ T then (1 : ℤ) else 0)
      (fun e => if_congr (hnx e) rfl rfl) (fun a ha => if_neg fun h => hno a h ha) (fun a ha => ?_)
    · obtain ⟨d, hd⟩ := hT
      simpa [hd] using congrFun h0 d
    · have hiff : P.flipDart a ∈ T ↔ a ∈ T := by
        have hback : P.dartMap.next (P.flipDart a) = P.dartMap.rot.symm a := by
          rw [hrots, P.dartMap_next, P.flipDart_flipDart]
        rw [← hnx (P.flipDart a), hback]
        have hfB : ∀ d, Q.fB (Q.fB d) = d := Q.fB_fB
        have hQ : Q.fB a = P.dartMap.rot.symm a := by
          show (bif P.dartMap.colour a then _ else _) = _
          rw [FloerAnalysis.Cells.CurvePair.dartMap_colour, ha]
          rfl
        rw [← hQ]
        exact ⟨fun h => hfB a ▸ (hcl _ h).2.2, fun h => (hcl a h).2.2⟩
      exact if_congr hiff rfl rfl
  have hle : ∀ d, g d ≤ g (Q.fA d) :=
    Canon.Floer.Heegaard.periodicWeight_le_flip Q.sA Q.sB Q.fA Q.fB g (P.IsMarked N.marked)
      Q.sB_sB Q.sA_fA Q.sB_fB hgA hgB hvertex
      (fun d => hnonneg _ (R.off_subset (P.cornerPoint_mem_off d))) hgW hnice hreach
  have hg0 : g = 0 := by
    refine N.isNice.eq_zero_of_no_jump N.marked_subset_off (c := false) (N.exists_marked (!false))
      hrc.isFaceConstant hgW fun a ha => ?_
    have hQ : Q.fA a = P.dartMap.rot.symm a := by
      show (bif P.dartMap.colour a then _ else _) = _
      rw [FloerAnalysis.Cells.CurvePair.dartMap_colour, ha]
      rfl
    have h1 := le_antisymm (hle a) ((hle (Q.fA a)).trans_eq (congrArg g (Q.fA_fA a)))
    rw [hQ, hrots] at h1
    rw [← hface (P.flipDart a), P.dartMap_next, P.flipDart_flipDart]
    exact h1.symm
  intro y hy
  by_cases hout : y ∈ D.outerRegions
  · exact hφ.2.1 y hout
  have hyO : y ∈ O := hy.2
  have hyoff : N.inclusion y ∈ N.coarse.off := by rw [← hoff] at hyO; exact hyO
  obtain ⟨r, hr, hrP⟩ := P.dense_off.inter_open_nonempty _ (N.coarse.isOpen_regionOf _)
    ⟨_, mem_connectedComponentIn hyoff⟩
  rw [← hfi y hyO, ← hconst _ hyoff r hr]
  by_cases hW : Disjoint (P.regionOf r) N.marked
  · obtain ⟨e, he⟩ := N.isNice.exists_corner hrP hW
    exact (hrc _ (P.cornerPoint_mem_off e) r
      (show r ∈ P.cornerRegion e from he.symm ▸ mem_connectedComponentIn hrP)).trans
        (congrFun hg0 e)
  · obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 hW
    rw [← hrc r hrP q hq, hfW q hqW]

end Sutured.Nice

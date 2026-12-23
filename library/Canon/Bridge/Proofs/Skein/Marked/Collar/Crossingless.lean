/-
A crossingless link with more ends on a boundary circle than points on the parallel circle
vanishes in the reduced skein algebra.
-/
import Canon.Bridge.Proofs.Skein.Marked.Collar.ArcLift
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.TrivialLoops
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# An innermost returning arc is parallel to the boundary

Of the arcs of a diagram without trivial loops in a collar take one with fewest ends under it.
Then its half disc meets nothing else of the diagram, so the arc is parallel to the boundary.

## Main results

* `Skein.MarkedBridge.IsArcLift.mem_arc`: nothing else lies over an innermost half disc.
* `Skein.MarkedBridge.hasBoundaryParallelArc_of_crossingless`
* `Skein.MarkedBridge.toReduced_mk_eq_zero_of_crossingless`
-/

noncomputable section

open Set Metric Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {π : ℝ × ℝ → S.carrier} {T : Tangle S.punctured}
  {i : Fin T.numArcs} {L : ℝ → ℂ} {F : ℂ → ℂ}

namespace IsArcLift

/-- The shadow of an embedded diagram meets an arc only in that arc. -/
lemma arcShadow_ne (hd : T.IsEmbeddedDiagram) {j : Fin T.numArcs} (hj : j ≠ i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.arcShadow j t ∉ T.arcShadow i '' Icc 0 1 := by
  rintro ⟨s, hs, e⟩
  exact hj (hd.2.2.2.2 i j s hs t ht (Subtype.ext e)).1.symm

/-- An arc over the disc under a lift is itself an arc in the collar with fewer ends under it. -/
lemma exists_smaller (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hd : T.IsEmbeddedDiagram) (hF : IsChordDisc L F) {j : Fin T.numArcs} (hj : j ≠ i) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h₀ : T.arcShadow j t₀ ∈ collarStrip π '' (F '' closedBall 0 1)) :
    ∃ L', IsArcLift π T j L' ∧ (endsUnder π T L').ncard < (endsUnder π T L).ncard := by
  have hin := h.mem_of_mem_disc hπ hF isPreconnected_Icc (T.continuousOn_arcShadow j)
    (fun t ht => arcShadow_ne hd hj ht) ht₀ h₀
  set D := F '' closedBall 0 1
  have hsub : F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re ⊆ D := fun z hz =>
    hF.mem_image_closedBall_iff.2
      (hz.imp_right fun hz => .inr (image_mono Ioo_subset_Icc_self hz))
  have hDc : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn hF.continuousOn
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hPc : ContinuousOn (collarStrip π) D :=
    hπ.continuousOn_collarStrip.mono fun _ hz => h.im_mem_disc' hF hz
  let e : D → S.carrier := fun z => collarStrip π z
  have hec : Continuous e := hPc.comp_continuous continuous_subtype_val Subtype.coe_prop
  have hei : Function.Injective e := fun z w hzw =>
    Subtype.ext (h.injOn_collarStrip hπ hF z.2 w.2 hzw)
  let E := (hec.isClosedEmbedding hei).isEmbedding.toHomeomorph
  let δ : Icc (0 : ℝ) 1 → range e := fun t => ⟨T.arcShadow j t, by
    obtain ⟨z, hz, hze⟩ := hin t t.2
    exact ⟨⟨z, hsub hz⟩, hze⟩⟩
  have hδ : Continuous δ :=
    ((T.continuousOn_arcShadow j).comp_continuous continuous_subtype_val
      Subtype.coe_prop).subtype_mk _
  let M : ℝ → ℂ := fun t => (E.symm (δ (projIcc 0 1 zero_le_one t)) : ℂ)
  have hM : Continuous M := continuous_subtype_val.comp
    (E.symm.continuous.comp (hδ.comp continuous_projIcc))
  have hMA : ∀ t ∈ Icc (0 : ℝ) 1, collarStrip π (M t) = T.arcShadow j t := fun t ht => by
    simp only [M, projIcc_of_mem zero_le_one ht]
    exact congrArg Subtype.val (E.apply_symm_apply (δ ⟨t, ht⟩))
  have hMD : ∀ t, M t ∈ D := fun t => (E.symm (δ (projIcc 0 1 zero_le_one t))).2
  have hMopen : ∀ t ∈ Icc (0 : ℝ) 1,
      M t ∈ F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re := fun t ht => by
    obtain ⟨z, hz, hze⟩ := hin t ht
    rwa [← h.injOn_collarStrip hπ hF (hsub hz) (hMD t) (hze.trans (hMA t ht).symm)]
  obtain ⟨L', hL', heq⟩ := exists_isArcLift_of_lift hπ hd hM.continuousOn
    fun t ht => ⟨h.im_mem_disc hF (hMD t), hMA t ht⟩
  have hflip : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hL'open : ∀ t ∈ Icc (0 : ℝ) 1,
      L' t ∈ F '' ball 0 1 ∪ Complex.ofReal '' Ioo (L 0).re (L 1).re := fun t ht => by
    rcases heq with rfl | rfl
    exacts [hMopen t ht, hMopen _ (hflip t ht)]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (L' t).im = 0 → (L' t).re ∈ Ioo (L 0).re (L 1).re := by
    intro t ht h0
    rcases hL'open t ht with hz | ⟨x, hx, hxe⟩
    · exact absurd h0 (hF.im_pos (fun t ht => (h.mem_strip t ht).1) hz).ne'
    · simpa [← hxe] using hx
  have ha := hseg 0 (left_mem_Icc.2 zero_le_one) hL'.im_zero
  have hb := hseg 1 (right_mem_Icc.2 zero_le_one) hL'.im_one
  have hsubU : endsUnder π T L' ⊆ endsUnder π T L := fun p hp =>
    image_mono (image_mono (Ioo_subset_Ioo ha.1.le hb.2.le)) hp
  refine ⟨L', hL', ncard_lt_ncard ((ssubset_iff_of_subset hsubU).2 ?_) (toFinite _)⟩
  obtain ⟨s, hs, hse⟩ := hL'.image.subset
    (⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ :
      collarStrip π (L' 0) ∈ (fun t => collarStrip π (L' t)) '' Icc 0 1)
  obtain ⟨b, rfl⟩ : ∃ b, endTime b = s := T.mem_endTimes_of_boundary j hs
    (isBoundaryPoint_iff_mem_boundary.2 (show T.arcShadow j s ∈ S.boundary from hse ▸
      (hπ.collarStrip_mem_boundary_iff (hL'.im_mem (left_mem_Icc.2 zero_le_one))).2 hL'.im_zero))
  have hpos : ((T.endPoint (j, b)).proj.1 : S.carrier) = collarStrip π (L' 0) := hse
  have hreal : L' 0 = (((L' 0).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hL'.im_zero])
  refine ⟨(j, b), ⟨_, mem_image_of_mem _ ha, by rw [hpos, ← hreal]⟩, ?_⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, hxe⟩
  have hxD : (x : ℂ) ∈ D := hsub (.inr ⟨x, ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩, rfl⟩)
  have := h.injOn_collarStrip hπ hF hxD (hsub (hL'open 0 (left_mem_Icc.2 zero_le_one)))
    (hxe.trans hpos)
  exact hx.1.ne' (by rw [← this]; simp)

/-- A loop over the disc under a lift is trivial. -/
lemma isTrivialLoop_of_mem (h : IsArcLift π T i L) (hπ : IsBoundaryStrip S π)
    (hb : S.BoundaryMarked) (hd : T.IsEmbeddedDiagram) (hF : IsChordDisc L F)
    {l : Fin T.numLoops} {t₀ : ℝ}
    (h₀ : ((T.loop l t₀).proj.1 : S.carrier) ∈ collarStrip π '' (F '' closedBall 0 1)) :
    T.IsTrivialLoop l := by
  set g : ℝ → S.carrier := fun t => ((T.loop l t).proj.1 : S.carrier)
  have hgc : Continuous g :=
    continuous_subtype_val.comp (contMDiff_shadow.comp (T.isTangleBand.loops.smooth l)).continuous
  have hnb : ∀ t, g t ∉ S.boundary := fun t ht =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.loop_interior l t)
      (isBoundaryPoint_iff_mem_boundary.2 ht)
  have hin : ∀ t, g t ∈ collarStrip π '' (F '' ball 0 1) := fun t => by
    obtain ⟨z, hz, hze⟩ := h.mem_of_mem_disc hπ hF isPreconnected_univ hgc.continuousOn
      (fun t _ => by
        rintro ⟨s, hs, e⟩
        exact hd.2.2.2.1 l i t s hs (Subtype.ext e.symm))
      (mem_univ t₀) h₀ t (mem_univ t)
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact ⟨z, hz, hze⟩
    · exact absurd ((hπ.collarStrip_mem_boundary_iff (by simp)).2 (Complex.ofReal_im x))
        (hze ▸ hnb t)
  set Ω := F '' ball 0 1
  set D := F '' closedBall 0 1
  have hΩD : Ω ⊆ D := image_mono ball_subset_closedBall
  have hDc : IsCompact D := (isCompact_closedBall _ _).image_of_continuousOn hF.continuousOn
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hPc : ContinuousOn (collarStrip π) D :=
    hπ.continuousOn_collarStrip.mono fun _ hz => h.im_mem_disc' hF hz
  let e : D → S.carrier := fun z => collarStrip π z
  have hec : Continuous e := hPc.comp_continuous continuous_subtype_val Subtype.coe_prop
  have hei : Function.Injective e := fun z w hzw =>
    Subtype.ext (h.injOn_collarStrip hπ hF z.2 w.2 hzw)
  let E := (hec.isClosedEmbedding hei).isEmbedding.toHomeomorph
  let δ : ℝ → range e := fun t => ⟨g t, by
    obtain ⟨z, hz, hze⟩ := hin t
    exact ⟨⟨z, hΩD hz⟩, hze⟩⟩
  let M : ℝ → ℂ := fun t => (E.symm (δ t) : ℂ)
  have hM : Continuous M :=
    continuous_subtype_val.comp (E.symm.continuous.comp (hgc.subtype_mk _))
  have hMA : ∀ t, collarStrip π (M t) = g t := fun t =>
    congrArg Subtype.val (E.apply_symm_apply (δ t))
  have hMΩ : ∀ t, M t ∈ Ω := fun t => by
    obtain ⟨z, hz, hze⟩ := hin t
    rwa [← h.injOn_collarStrip hπ hF (hΩD hz) (show M t ∈ D from (E.symm (δ t)).2)
      (hze.trans (hMA t).symm)]
  have hgper : Function.Periodic g 1 := fun t => by
    show ((T.loop l (t + 1)).proj.1 : S.carrier) = _
    rw [T.isTangleBand.loops.periodic l t]
  have hMper : M 0 = M (0 + 1) :=
    h.injOn_collarStrip hπ hF (hΩD (hMΩ _)) (hΩD (hMΩ _))
      ((hMA 0).trans ((hgper 0).symm.trans (hMA _).symm))
  -- the lifted loop is a Jordan curve inside the disc
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let γ : Circle → ℂ := fun z => AddCircle.liftIco (1 : ℝ) 0 M
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)
  have hγc : Continuous γ := (AddCircle.liftIco_zero_continuous (by simpa using hMper)
    hM.continuousOn).comp (Homeomorph.continuous _)
  have hγeq : ∀ z : Circle, ∃ t ∈ Ico (0 : ℝ) 1, γ z = M t ∧
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z = (t : AddCircle (1 : ℝ)) := by
    intro z
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ Ico (0 : ℝ) 1,
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z = (x : AddCircle (1 : ℝ)) :=
      ⟨_, by simpa using (AddCircle.equivIco (1 : ℝ) 0 _).2,
        ((AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply _).symm⟩
    exact ⟨x, hx, by simp only [γ, hxe, AddCircle.liftIco_zero_coe_apply hx], hxe⟩
  have hγi : Function.Injective γ := fun z w e => by
    obtain ⟨s, hs, hse, hz⟩ := hγeq z
    obtain ⟨t, ht, hte, hw⟩ := hγeq w
    obtain ⟨-, k, hk⟩ := hd.2.2.1 l l s t (Subtype.ext ((hMA s).symm.trans
      ((congrArg _ (hse.symm.trans (e.trans hte))).trans (hMA t))))
    refine (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.injective ?_
    rw [hz, hw, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, by simp [hk]⟩
  obtain ⟨G, hGc, hGi, hGS, hGo, hGb, -, hGf⟩ := exists_jordan_disc hγc hγi
  have hγΩ : range γ ⊆ Ω := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, -, ht, -⟩ := hγeq z
    exact ht ▸ hMΩ t
  have hclΩ : closure (G '' ball 0 1) ⊆ Ω := closure_subset_of_frontier_subset
    hF.isBounded_interior hF.isPreconnected_compl hGo hGb (hGf ▸ hγΩ)
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ Ω := fun z hz => by
    refine hclΩ ?_
    have hzc : z ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball (0 : ℂ) one_ne_zero]
    exact ((hGc z hz).mono ball_subset_closedBall).mem_closure_image hzc
  have hmem : ∀ z : closedBall (0 : ℂ) 1, collarStrip π (G z) ∈ S.punctured := fun z hzm => by
    have hz := h.im_mem_disc' hF (hΩD (hball z z.2))
    exact (hF.im_pos (fun t ht => (h.mem_strip t ht).1) (hball z z.2)).ne'
      ((hπ.collarStrip_mem_boundary_iff hz).1 (hb hzm))
  let f : closedBall (0 : ℂ) 1 → S.punctured := fun z => ⟨collarStrip π (G z), hmem z⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨f, (Continuous.isClosedEmbedding
    ((hPc.comp_continuous (hGc.comp_continuous continuous_subtype_val Subtype.coe_prop)
      fun z => hΩD (hball z z.2)).subtype_mk _) fun z w e => ?_).isEmbedding, ?_⟩
  · exact Subtype.ext (hGi z.2 w.2 (h.injOn_collarStrip hπ hF (hΩD (hball z z.2))
      (hΩD (hball w w.2)) (congrArg Subtype.val e)))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hc⟩ := hGS.subset (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 hz))
    obtain ⟨t, -, ht, -⟩ := hγeq c
    exact ⟨t, Subtype.ext (by rw [show (f z : S.carrier) = collarStrip π (G z) from rfl, ← hc, ht,
      hMA])⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz, hze⟩ := hGS.superset (mem_range_self
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero ((t : ℝ) : AddCircle (1 : ℝ))))
    refine ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, Subtype.ext ?_⟩
    show collarStrip π (G z) = g t
    have hfract : ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-⌊t⌋, by rw [Int.fract, zsmul_one]; push_cast; ring⟩
    rw [hze]
    simp only [γ, Homeomorph.symm_apply_apply, ← hfract,
      AddCircle.liftIco_zero_coe_apply (show Int.fract t ∈ Ico (0 : ℝ) 1 from
        ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩), hMA]
    have := hgper.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at this
    exact this

end IsArcLift

/-- The upper and the lower half circle of the closed disc go to those of the whole plane. -/
lemma image_halfCircle (G : ℂ → S.carrier) (P : ℂ → Prop) :
    (fun z : closedBall (0 : ℂ) 1 => G z) '' {z | ‖(z : ℂ)‖ = 1 ∧ P z} =
      G '' {z | ‖z‖ = 1 ∧ P z} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.1.le⟩, hz, rfl⟩

/-- **An innermost returning arc is parallel to the boundary.** A positively ordered diagram
without double points and without trivial loops that has more ends on a boundary circle than
points on the circle at depth one has an arc parallel to the boundary. -/
theorem hasBoundaryParallelArc_of_crossingless (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    {α : StatedTangle S.punctured} (hd : α.toTangle.IsEmbeddedDiagram)
    (hl : ∀ l, ¬α.toTangle.IsTrivialLoop l) (hp : α.toTangle.IsPositivelyOrdered)
    (hfin : (α.toTangle.surfaceShadow ∩ innerCircle π).Finite)
    (hcard : (α.toTangle.surfaceShadow ∩ innerCircle π).ncard <
      {p : α.End | ((α.endPoint p).proj.1 : S.carrier) ∈ outerCircle π}.ncard) :
    S.HasBoundaryParallelArc α := by
  classical
  set T := α.toTangle
  obtain ⟨i₀, hi₀⟩ := hπ.exists_arc_mem_closedCollar hd hfin hcard
  obtain ⟨L₀, hL₀⟩ := exists_isArcLift hπ hd hi₀
  have hex : ∃ n, ∃ j L, IsArcLift π T j L ∧ (endsUnder π T L).ncard = n :=
    ⟨_, i₀, L₀, hL₀, rfl⟩
  obtain ⟨i, L, hL, hn⟩ := Nat.find_spec hex
  obtain ⟨F, hF⟩ := hL.exists_disc
  have hinside : ∀ z : closedBall (0 : ℂ) 1, (F z).im ∈ Ico (0 : ℝ) 2 := fun z =>
    hL.im_mem_disc' hF (mem_image_of_mem F z.2)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 → S.carrier := fun z => collarStrip π (F z)
  have hf : Topology.IsEmbedding f := (Continuous.isClosedEmbedding
    (hπ.continuousOn_collarStrip.comp_continuous
      (hF.continuousOn.comp_continuous continuous_subtype_val Subtype.coe_prop) hinside)
    fun z w e => Subtype.ext (hF.injOn z.2 w.2 (hL.injOn_collarStrip hπ hF
      (mem_image_of_mem F z.2) (mem_image_of_mem F w.2) e))).isEmbedding
  refine ⟨T, i, f, .refl _, hp, hf, ?_, ?_, fun x hx _ => hb hx,
    fun s hs t ht e => (hd.2.2.2.2 i i s hs t ht (Subtype.ext e)).2, hd.2.1 i, ?_⟩
  · rw [show f = fun z : closedBall (0 : ℂ) 1 => (collarStrip π ∘ F) z from rfl,
      image_halfCircle (collarStrip π ∘ F) (fun z => 0 ≤ z.im), image_comp, hF.upper, image_image,
      hL.image]
    rfl
  · rw [show f = fun z : closedBall (0 : ℂ) 1 => (collarStrip π ∘ F) z from rfl,
      image_halfCircle (collarStrip π ∘ F) (fun z => z.im ≤ 0), image_comp, hF.lower]
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact (hπ.collarStrip_mem_boundary_iff (by simp)).2 (Complex.ofReal_im x)
  · rintro k ⟨q, hq, rfl⟩ ⟨z, hz⟩
    have hk : (q.proj.1 : S.carrier) ∈ collarStrip π '' (F '' closedBall 0 1) :=
      hz ▸ mem_image_of_mem _ (mem_image_of_mem F z.2)
    rcases hq with hq | hq
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hq
      exact absurd (hL.isTrivialLoop_of_mem hπ hb hd hF hk) (hl l)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hq
      rcases eq_or_ne j i with rfl | hji
      · exact mem_image_of_mem _ ht
      obtain ⟨L', hL', hlt⟩ := hL.exists_smaller hπ hd hF hji ht hk
      exact absurd ⟨j, L', hL', rfl⟩ (Nat.find_min hex (hn ▸ hlt))

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **A crossingless link with a returning arc vanishes in the reduced algebra.** -/
theorem toReduced_mk_eq_zero_of_crossingless (hπ : IsBoundaryStrip S π) (hb : S.BoundaryMarked)
    {α : StatedTangle S.punctured} (hα : S.IsLink α) (hd : α.toTangle.IsEmbeddedDiagram)
    (hp : α.toTangle.IsPositivelyOrdered)
    (hfin : (α.toTangle.surfaceShadow ∩ innerCircle π).Finite)
    (hcard : (α.toTangle.surfaceShadow ∩ innerCircle π).ncard <
      ((fun y : (S.punctured × ℝ) × ℤˣ => y.1) '' α.statedEnds ∩
        {y | (y.1 : S.carrier) ∈ outerCircle π}).ncard) :
    S.toReducedSkeinAlgebra R A (MarkedSurface.MarkedSkeinAlgebra.mk R A α hα) = 0 := by
  induction hn : α.numLoops using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases hl : ∀ l, ¬α.toTangle.IsTrivialLoop l
  · refine (RingQuot.mkAlgHom_rel R (s := S.reducedRelation R A)
      ⟨α, hα, hasBoundaryParallelArc_of_crossingless hπ hb hd hl hp hfin ?_, rfl, rfl⟩).trans
      (map_zero _)
    refine hcard.trans_le ?_
    refine le_trans (ncard_le_ncard ?_ ((toFinite _).image
      fun p : α.End => (α.endPoint p).proj)) (ncard_image_le (toFinite _))
    rintro y ⟨⟨_, ⟨p, rfl⟩, rfl⟩, hy⟩
    exact ⟨p, hy, rfl⟩
  push Not at hl
  obtain ⟨l, hl⟩ := hl
  obtain ⟨c, β, hβ, hβd, hlt, hends, hsub, -, hval⟩ :=
    MarkedSurface.exists_trivialLoopRemoval R A hα hd hl
  have hsh : β.toTangle.surfaceShadow ∩ innerCircle π ⊆
      α.toTangle.surfaceShadow ∩ innerCircle π :=
    inter_subset_inter_left _ (image_mono hsub)
  rw [hval, map_smul, ih _ (hn ▸ hlt) hβ hβd
    (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hends) (hfin.subset hsh)
    ((ncard_le_ncard hsh hfin).trans_lt (hends ▸ hcard)) rfl, smul_zero]

end Skein.MarkedBridge

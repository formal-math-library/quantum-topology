/-
A shift of an irreducible diagram in normal position.
-/
import Canon.Bridge.Proofs.Export.Skein.ShiftedDiagram
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.ColourClass

/-!
# Every irreducible diagram has a shift in normal position

The slid curves of an irreducible diagram, moved into normal position with the ends kept on the
landing intervals, are a shift of the diagram: an arc is homotopic to its moved slid arc with
tails to the head vertices, a loop freely to its moved slid loop.

## Main results

* `Export.exists_isShiftedCurve_hasFaceArcs`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Export

open Canon Canon.IdealTriangulation Canon.Skein Canon.MarkedSurface
  Canon.MarkedSurface.ShiftBoxes Canon.Skein.Shift

variable {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S} {B : ShiftBoxes S}

/-- A slid arc with tails has tails to head vertices. -/
lemma hasHeadTails_tailedSlide {D : CurveDiagram S} {i : Fin D.numCurves}
    (hi : D.isArc i = true) : HasHeadTails T (B.tailedSlide D hi) := by
  intro e
  set p : S.marked := ⟨_, D.isTransverse.end_mem_marked hi e⟩
  set A := B.endCoord p (endVelocity S (D.curve i) e)
  have hA : A ∈ Ioc (0 : ℝ) 2 :=
    ⟨(shiftAngle_mem _).1, (shiftAngle_mem _).2.le.trans (by norm_num)⟩
  obtain ⟨s, hs, hmap, htail⟩ := B.exists_side_tailPath p T
  have hηt : ∀ r ∈ Ioc (0 : ℝ) (1 / 3),
      B.tailedSlide D hi (tailTime e r) = B.tailPath p (3 * r * A) := by
    intro r hr
    cases e
    · exact if_pos hr.2
    · have h₁ : ¬(1 - r) ≤ (1 / 3 : ℝ) := by linarith [hr.2]
      have h₂ : ¬(1 - r) < (2 / 3 : ℝ) := by linarith [hr.2]
      simp only [tailedSlide, tailTime, cond_true, if_neg h₁, if_neg h₂, sub_sub_cancel]
      rfl
  refine ⟨s, hs, fun r hr => ?_, fun δ hδ => ?_⟩
  · rw [hηt r hr]
    exact hmap ⟨mul_pos (by linarith [hr.1]) hA.1,
      (mul_le_of_le_one_left hA.1.le (by linarith [hr.2])).trans hA.2⟩
  · have hlim : Tendsto (fun r => 3 * r * A) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono
        fun r (hr : 0 < r) => mul_pos (by linarith) hA.1⟩
      simpa using ((continuous_id.const_mul (3 : ℝ)).mul_const A).tendsto' 0 0
        (by simp) |>.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (htail δ hδ),
      Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with r hz hr
    rwa [hηt r hr]

variable {D : CurveDiagram S}

/-- The slid curves, carried by the stages of a motion with the ends on their landing intervals,
form a slid family. -/
lemma isSlidFamily_of_motion {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : B.IsSlideMotion D Φ) (hD : D.IsCrossingless) :
    B.IsSlidFamily D.isArc (fun i b => D.curve i (endParam b))
      fun i s t => (Φ s (B.slidePunctured D i t) : S.carrier) where
  contMDiffOn i := contMDiff_subtype_val.comp_contMDiffOn (hΦ.1.comp_contMDiffOn
    (contMDiff_fst.contMDiffOn.prodMk
      ((B.contMDiffOn_slidePunctured D i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)))
  periodic i hi s t :=
    congrArg Subtype.val (((B.isProperCurveFamily_slidePunctured hD).map (Φ s)).periodic i hi t)
  notMem_boundary i t ht s := fun hb =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((B.isProperCurveFamily_slidePunctured hD).map (Φ s)).isInteriorPoint i t ht)
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hb)
  velocity_ne_zero i t ht s :=
    ((B.isProperCurveFamily_slidePunctured hD).map (Φ s)).velocity_ne_zero i t ht
  transverse i hi b s :=
    ((B.isProperCurveFamily_slidePunctured hD).map (Φ s)).transverse i hi b
  landing i hi b s := ⟨D.isTransverse.end_mem_marked hi b, hΦ.2.2 i hi b s⟩
  meet i j u hu t ht s e :=
    ((B.isProperCurveFamily_slidePunctured hD).map (Φ s)).meet i j u hu t ht (Subtype.ext e)

/-- The moved slid curve is a shift of the curve. -/
lemma isShiftedCurve_of_motion {Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    (hΦ : B.IsSlideMotion D Φ) (hD : D.IsCrossingless) (i : Fin D.numCurves) :
    IsShiftedCurve T (D.isArc i) (D.curve i)
      fun t => (Φ 1 (B.slidePunctured D i t) : S.carrier) := by
  have hF := isSlidFamily_of_motion hΦ hD
  refine ⟨fun hi => ?_, fun hi => ?_, fun t _ => (Φ 1 (B.slidePunctured D i t)).2⟩
  · have hdom : paramDomain (D.isArc i) = Icc 0 1 := by rw [hi]; rfl
    have hc : ContinuousOn (fun t => (Φ 1 (B.slidePunctured D i t) : S.carrier)) (Icc 0 1) :=
      (continuous_subtype_val.comp (Φ 1).continuous).comp_continuousOn
        (hdom ▸ (B.contMDiffOn_slidePunctured D i).continuousOn)
    refine ⟨hc, fun u hu t ht e => ?_,
      B.tailedSlide (hF.diagram 1) (i := i) hi,
      IsArcHomotopic.trans ?_ (B.isArcHomotopic_tailedSlide (D := hF.diagram 1) (i := i) hi),
      hasHeadTails_tailedSlide _, fun v hv => ?_⟩
    · exact ((hF.meet i i u (hdom.symm ▸ hu) t (hdom.symm ▸ ht) 1 e).2.2 hi).symm
    · -- the slide undone along the motion
      refine ⟨fun q => B.unslideCurve (D.isArc i) (fun b => D.curve i (endParam b))
          (fun t => (Φ q.1 (B.slidePunctured D i t) : S.carrier)) q.2, ?_, fun t ht => ?_,
        fun _ _ => rfl, fun s _ => ⟨B.unslideCurve_end hi false _ _, B.unslideCurve_end hi true _ _⟩,
        fun s _ t ht => ?_⟩
      · exact (hF.contMDiffOn_unslideCurve i).continuousOn.mono
          fun q hq => ⟨mem_univ _, hdom.symm ▸ hq.2⟩
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
        · exact B.unslideCurve_end hi false _ _
        · exact B.unslideCurve_end hi true _ _
        · have h' : t ∈ innerDomain (D.isArc i) := by rw [hi]; exact h
          simp only [unslideCurve, h', if_true, hΦ.2.1]
          show B.unslide (B.slideCurve D i t) = _
          rw [B.slideCurve_inner D h', B.unslide_slide (notMem_boundary_inner D h')]
      · exact ((hF.isTransverse s).2.2.2.2.1 i t (by rw [hi]; exact ht)).2
    · have hv' : (v + 1) / 3 ∈ Icc (1 / 3 : ℝ) (2 / 3) :=
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
      dsimp only
      rw [B.tailedSlide_eqOn (D := hF.diagram 1) (i := i) hi hv']
      dsimp only
      rw [show 3 * ((v + 1) / 3) - 1 = v by ring]
      exact (hF.slideCurve_diagram 1 i (hdom.symm ▸ hv)).symm
  · have hdom : paramDomain (D.isArc i) = univ := by rw [hi]; rfl
    have hin : ∀ t, t ∈ innerDomain (D.isArc i) := fun t => by rw [hi]; exact mem_univ t
    have hcs : Continuous (B.slidePunctured D i) := by
      have := (B.contMDiffOn_slidePunctured D i).continuousOn
      rw [hdom] at this
      exact continuousOn_univ.1 this
    have hb : ∀ t, D.curve i t ∉ S.boundary := fun t => notMem_boundary_inner D (hin t)
    have hc : Continuous (D.curve i) := by
      have := D.isTransverse.continuousOn i
      rw [hi] at this
      exact continuousOn_univ.1 this
    obtain ⟨M, hMc, hM, hMm⟩ := B.exists_slideHomotopy
    have hslide : ∀ t, (B.slidePunctured D i t : S.carrier) = B.slide (D.curve i t) := fun t =>
      B.slideCurve_inner D (hin t)
    refine ⟨(continuous_subtype_val.comp (Φ 1).continuous).comp hcs, hF.periodic i hi 1,
      fun u t e => (hF.meet i i u (hdom.symm ▸ mem_univ u) t (hdom.symm ▸ mem_univ t) 1 e).2.1,
      fun q => if q.1 ≤ 1 / 2 then M (2 * q.1, D.curve i q.2)
        else (Φ (2 * q.1 - 1) (B.slidePunctured D i q.2) : S.carrier), ?_, fun q hq => ?_,
      fun r hr u => ?_, fun u => ?_, fun u => ?_⟩
    · have hleft : ContinuousOn (fun q : ℝ × ℝ => M (2 * q.1, D.curve i q.2))
          (Icc 0 (1 / 2) ×ˢ univ) :=
        hMc.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hb _⟩
      have hright : Continuous fun q : ℝ × ℝ =>
          (Φ (2 * q.1 - 1) (B.slidePunctured D i q.2) : S.carrier) :=
        continuous_subtype_val.comp ((hΦ.1.continuous).comp
          ((by fun_prop : Continuous fun q : ℝ × ℝ => 2 * q.1 - 1).prodMk
            (hcs.comp continuous_snd)))
      have hsplit : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =
          Icc (0 : ℝ) (1 / 2) ×ˢ univ ∪ Icc (1 / 2 : ℝ) 1 ×ˢ univ := by
        rw [← union_prod, Icc_union_Icc_eq_Icc] <;> norm_num
      rw [hsplit]
      refine (hleft.congr fun q hq => if_pos hq.1.2).union_of_isClosed
        (hright.continuousOn.congr fun q hq => ?_) (isClosed_Icc.prod isClosed_univ)
        (isClosed_Icc.prod isClosed_univ)
      rcases eq_or_lt_of_le hq.1.1 with h | h
      · obtain ⟨r, u⟩ := q
        obtain rfl : 1 / 2 = r := h
        dsimp only
        rw [if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hΦ.2.1,
          (hM _ (hb _)).2]
        exact (hslide _).symm
      · rw [if_neg h.not_ge]
    · dsimp only
      split_ifs with h
      · exact hMm _ ⟨⟨by linarith [hq.1.1], by linarith⟩, hb _⟩
      · exact (Φ _ _).2
    · dsimp only
      split_ifs
      · rw [D.isTransverse.periodic hi u]
      · exact hF.periodic i hi _ u
    · dsimp only
      rw [if_pos (by norm_num), mul_zero]
      exact (hM _ (hb u)).1
    · dsimp only
      rw [if_neg (by norm_num)]
      norm_num

/-- **An irreducible diagram has a shift in normal position.** -/
theorem exists_isShiftedCurve_hasFaceArcs (B : ShiftBoxes S) (hD : D.IsIrreducible) :
    ∃ x : Fin D.numCurves → ℝ → S.carrier,
      (∀ i, IsShiftedCurve T (D.isArc i) (D.curve i) (x i)) ∧
      Pairwise (Disjoint on fun i => curveImage (D.isArc i) (x i)) ∧
      HasFaceArcs T (⋃ i, curveImage (D.isArc i) (x i)) := by
  obtain ⟨Φ, hΦ, hN⟩ :=
    B.exists_isNormalShadow_slideMotion T.isIdealTriangle_faceGluing T.isCompatible_faceGluing hD
  obtain ⟨K, hK⟩ := exists_shiftField B hD.1.flatLink
  obtain ⟨α, β, -, -, hn, himg⟩ :=
    hN ((B.shiftTangle hD.1.flatLink _ hK.isShiftHeight.toIsLinkHeight).map (Φ 1))
      (fun _ => rfl)
      ((B.isEmbeddedDiagram_shiftTangle (L := hD.1.flatLink) hD.1
        hK.isShiftHeight.toIsLinkHeight).map (Φ 1))
      (by
        rw [StatedTangle.fst_image_map, B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight]
        rfl)
  have hF := isSlidFamily_of_motion hΦ hD.1
  refine ⟨fun i t => (Φ 1 (B.slidePunctured D i t) : S.carrier),
    isShiftedCurve_of_motion hΦ hD.1, fun i j hij => disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨t, ht, e⟩
    refine hij ((hF.meet i j u ?_ t ?_ 1 e.symm).1)
    · exact hu
    · exact ht
  · have hX : α.toTangle.surfaceShadow =
        ⋃ i, curveImage (D.isArc i) fun t => (Φ 1 (B.slidePunctured D i t) : S.carrier) := by
      rw [Tangle.surfaceShadow, ← image_image (g := Subtype.val) (f := Prod.fst), himg, slidImage,
        image_iUnion, image_iUnion]
      simp only [image_image, curveImage]
      refine iUnion_congr fun i => ?_
      cases D.isArc i <;> rfl
    rw [← hX]
    exact hn.exists_faceArcs T.isIdealTriangle_faceGluing T.isCompatible_faceGluing

end Export

end

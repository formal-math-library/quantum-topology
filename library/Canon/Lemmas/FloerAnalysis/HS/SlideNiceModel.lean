/-
The nice model on the base of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.BandPicture
import Canon.Lemmas.FloerAnalysis.HS.NiceFamilies
import Canon.Lemmas.FloerAnalysis.HS.NiceModelDiagram
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPicture
import Canon.Lemmas.FloerAnalysis.HS.SlideCore

/-!
# The nice model of a handleslide

The cores and the nice family of a base make a diagram with the picture of the nice model: the
pants hold the seven regions of the core, every other band two thin bigons, and outside these
pieces the cores alone cut the surface, so every other region holds a basepoint.

## Main results

* `FloerAnalysis.HS.SlideBase.nonempty_realisation`: the picture.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer
open FloerAnalysis.Isotopy FloerAnalysis.NiceModel
open scoped Manifold ContDiff

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- **The nice model of a base.** -/
theorem nonempty_realisation {e : ℝ} (he : B.shape.IsPictureSmall e B.margin) (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily) :
    Nonempty (Realisation (withCircles hcore (B.isDiagramFamily_niceFamily he hw hslid)
      (B.crosses_core_niceFamily he)) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}) := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨ht0, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hpos := he.pos
  have hmargin := he.margin
  have := B.depth_lt_δ he
  set ι := {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}
  set a := range ∘ B.coreCurve
  set b := range ∘ B.niceFamily e
  have hth := B.thickened_margin_subset_window
  have hkept : range (B.coreCurve B.kept) =
      B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight := by
    rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]
  have hold : range (B.coreCurve B.slid) =
      B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight := by
    rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
  have hinner : range (B.niceFamily e B.kept) =
      B.chart '' roundCircle (B.shape.oldRight - e) (B.shape.keptRight - 2 * e) := by
    rw [B.niceFamily_kept, range_comp, PantsShape.niceInnerCurve, range_roundCurve (by linarith)]
  have houter : range (B.niceFamily e B.slid) =
      B.chart '' roundCircle (B.shape.oldLeft + e) (B.shape.keptRight - e) := by
    rw [B.niceFamily_slid, range_comp, PantsShape.niceOuterCurve, range_roundCurve (by linarith)]
  -- the pieces
  obtain ⟨P, hPs, -, hPq, hPc⟩ := he.exists_pantsPicture (a := a) (b := b) B.isDisc
    (hth.trans B.window_subset) (fun z hz => B.chart_mem_coreCurve (hth hz))
    (fun z hz => B.chart_mem_niceFamily he (hth hz))
  choose Q hQs _ hQq hQc using fun l : ι => exists_bandPicture (a := a) (b := b)
    (B.isBandFamily.isBand l.1) (by norm_num : (1 / 8 : ℝ) ≠ 0) (by norm_num)
    (fun q hq => B.band_mem_coreCurve hq) (fun q hq => B.band_mem_niceFamily he l.2.1 l.2.2 hq)
  have hQdisj : Pairwise fun l l' => Disjoint (Q l).support (Q l').support := fun l l' hne => by
    show Disjoint (Q l).support (Q l').support
    rw [hQs, hQs, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    exact hne (Subtype.ext (B.isBandFamily.eq_of_apply_eq l'.1 l.1 q' q hq' hq heq).symm)
  set F := LocalPicture.family Q hQdisj
  have hPF : Disjoint P.support F.support := by
    rw [hPs, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 (show B.chart z ∈ ⋃ l, (Q l).support from hm)
    rw [hQs] at hl
    obtain ⟨q, hq, heq⟩ := hl
    exact B.band_window l.1 l.2.1 l.2.2 q hq ⟨z, hth hz, heq.symm⟩
  set PF := P.sum F hPF
  have hsub : curveUnion b ⊆ PF.support := fun x hx => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    show x ∈ P.support ∪ ⋃ l, (Q l).support
    simp only [hPs, hQs]
    by_cases hk : l = B.kept
    · subst hk
      refine Or.inl (image_mono ?_ (hinner.subset hl))
      rw [← range_roundCurve (by linarith)]
      refine B.shape.range_roundCurve_subset (by linarith) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;>
        simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
    by_cases hs : l = B.slid
    · subst hs
      refine Or.inl (image_mono ?_ (houter.subset hl))
      rw [← range_roundCurve (by linarith)]
      refine B.shape.range_roundCurve_subset (by linarith) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;>
        simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
    rw [show b l = range (bandCurve B.band (1 / 8, 0) l) from
      congrArg range (B.niceFamily_of_ne e hk hs), B.isBandFamily.range_bandCurve] at hl
    obtain ⟨θ, rfl⟩ := hl
    exact Or.inr (mem_iUnion.2 ⟨⟨l, hk, hs⟩, (θ, _),
      (abs_wave_le _ θ).trans_lt (by norm_num), rfl⟩)
  have hW : Disjoint PF.support (range D.w) := by
    show Disjoint (P.support ∪ ⋃ l, (Q l).support) _
    simp only [hPs, hQs, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨((B.disjoint_avoid.mono_left (image_mono hth)).mono_right hw), fun l => ?_⟩
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hm
    exact B.isBandFamily.notMem l.1 q hq (hw hm)
  have hnice := B.isDiagramFamily_niceFamily he hw hslid
  have hclosed : ∀ f : Fin D.d → Circle → D.Surface, IsDiagramFamily D f →
      IsClosed (curveUnion (range ∘ f)) := fun f hf =>
    isClosed_iUnion_of_finite fun l =>
      (isCompact_range (hf.isSmoothEmbedding l).contMDiff.continuous).isClosed
  set T := PF.table (W := range D.w) (hclosed _ hcore) (hclosed _ hnice) hsub hW
    (by rintro _ ⟨k, rfl⟩; exact fun h => h.elim (hcore.w_notMem k) (hnice.w_notMem k))
    (fun p hp => hcore.exists_mem p hp)
  let idx : Bool ⊕ ι ≃ Fin D.d := Equiv.ofBijective
    (Sum.elim (fun b => if b then B.kept else B.slid) fun l => l.1) ⟨by
      rintro (b | ⟨l, hl, hl'⟩) (b' | ⟨m, hm, hm'⟩) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · cases b <;> cases b' <;> simp_all [B.kept_ne, B.kept_ne.symm]
      · exfalso; cases b <;> simp_all
      · exfalso; cases b' <;> simp_all
      · subst h; rfl, fun l => by
      by_cases h : l = B.kept
      · exact ⟨.inl true, h.symm⟩
      by_cases h' : l = B.slid
      · exact ⟨.inl false, h'.symm⟩
      exact ⟨.inr ⟨l, h, h'⟩, rfl⟩⟩
  refine ⟨⟨idx, T, ?_, ?_, ?_⟩⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩)
    · obtain ⟨z, hz, heq, hlo, -⟩ := hPc (k, s)
      have hA : P.crossing (k, s) ∈ B.chart '' roundCircle (B.shape.lowerEnds k).1
          (B.shape.lowerEnds k).2 := heq ▸ mem_image_of_mem _ hlo
      cases k
      case p | e => exact hkept.symm.subset hA
      case q | f => exact hold.symm.subset hA
    · obtain ⟨q, hq0, -, hq⟩ := hQc l s
      show (Q l).crossing s ∈ range (B.coreCurve l.1)
      rw [hq, B.range_coreCurve, ← B.range_band_core]
      exact ⟨q.1, by rw [← hq0]⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩)
    · obtain ⟨z, hz, heq, -, hup, -⟩ := hPc (k, s)
      have hB : P.crossing (k, s) ∈ B.chart '' roundCircle (B.shape.upperEnds e k).1
          (B.shape.upperEnds e k).2 := heq ▸ mem_image_of_mem _ hup
      cases k
      case e | f => exact hinner.symm.subset hB
      case p | q => exact houter.symm.subset hB
    · obtain ⟨q, hq0, hqs, hq⟩ := hQc l s
      show (Q l).crossing s ∈ range (B.niceFamily e l.1)
      rw [hq, B.niceFamily_of_ne e l.2.1 l.2.2, B.isBandFamily.range_bandCurve]
      exact ⟨q.1, congrArg _ (Prod.ext rfl (by simp [wave, hqs, hq0]))⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩) <;> refine Or.inl (funext fun j => ?_)
    · show (P.quarter (k, s) j).map Sum.inl = _
      rw [hPq]
      rfl
    · show (((Q l).quarter s j).map fun n => (l, n)).map Sum.inr = _
      rw [hQq]
      cases s <;> fin_cases j <;> rfl

end FloerAnalysis.HS.SlideBase

end

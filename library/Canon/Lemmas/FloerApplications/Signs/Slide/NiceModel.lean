/-
The picture of the nice model on a frame.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.NiceFamily
import Canon.Lemmas.FloerAnalysis.HS.BandPicture
import Canon.Lemmas.FloerAnalysis.HS.NiceModelDiagram
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPicture

/-!
# The nice model next to a thin slide

With marked points off a frame, one in every component of the surface without the circles before
the slide, these circles and the family of the nice model have its picture: the pants hold the
seven regions of the core, every other band two thin bigons and every other region a marked point.
The family is isotopic to the thin one, so on based diagrams too a thin slide is next to the nice
model (Ozsváth and Szabó, Proposition 9.4 and Section 9.2).

## Main results

* `FarFloer.Signs.niceIndex`: the numbering of the circles.
* `FarFloer.Signs.exists_niceTable`: the picture, and where its regions lie.
* `FarFloer.Signs.exists_niceModel`: a family isotopic to the thin one with the picture.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.HS
open Manifold3
open FloerAnalysis.Isotopy FloerAnalysis.NiceModel
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K) {e : ℝ}

/-- The circles on a frame as those of the nice model: the kept one, the slid one, the others. -/
def niceIndex : Bool ⊕ {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid} ≃ Fin d :=
  Equiv.ofBijective (Sum.elim (fun b => if b then B.kept else B.slid) fun l => l.1) <| by
    refine ⟨?_, fun l => ?_⟩
    · rintro (b | ⟨l, hl, hl'⟩) (b' | ⟨m, hm, hm'⟩) h <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
      · cases b <;> cases b' <;> simp_all [B.kept_ne, B.kept_ne.symm]
      · exfalso; cases b <;> simp_all
      · exfalso; cases b' <;> simp_all
      · subst h; rfl
    · by_cases h : l = B.kept
      · exact ⟨.inl true, h.symm⟩
      by_cases h' : l = B.slid
      · exact ⟨.inl false, h'.symm⟩
      exact ⟨.inr ⟨l, h, h'⟩, rfl⟩

variable {B} (he : B.shape.IsPictureSmall e (frameMargin B)) (heδ : e < B.δ)
include he heδ

/-- **The picture of the nice model on a frame**: the table of regions, crossings and quarters.
The core is the image of the plane picture; the other regions lie in the bands, between the circles
and the graphs of a small multiple of the sine. -/
theorem exists_niceTable [ConnectedSpace S] {W : Set S} (hWK : W ⊆ K)
    (hcomp : ∀ p ∉ circleSet B.coreCurve,
      ∃ w ∈ W, w ∈ connectedComponentIn (circleSet B.coreCurve)ᶜ p) :
    ∃ T : RegionTable (range ∘ B.coreCurve) (range ∘ niceAt B e 1) W
        (RegionName {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid})
        (Crossing {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid}),
      (∀ c, (T.crossing c : S) ∈ range (B.coreCurve (niceIndex B (lowerIndex c)))) ∧
      (∀ c, (T.crossing c : S) ∈ range (niceAt B e 1 (niceIndex B (upperIndex c)))) ∧
      (∀ c, T.quarter c = modelQuarter c) ∧
      (∀ r, T.region (.inl r) = B.chart '' B.shape.planeRegion e r) ∧
      (∀ c, ∃ z, T.crossing (.inl c) = B.chart z ∧
        roundForm (B.shape.lowerEnds c.1).1 (B.shape.lowerEnds c.1).2 z = 0 ∧
        roundForm (B.shape.upperEnds e c.1).1 (B.shape.upperEnds e c.1).2 z = 0 ∧
        if c.2 then z.im < 0 else 0 < z.im) ∧
      ∀ l, T.region (.inr l) = B.shell l.1 '' {q | if l.2 then 0 < q.2 ∧ q.2 < 1 / 8 * Real.sin q.1
        else q.2 < 0 ∧ 1 / 8 * Real.sin q.1 < q.2} := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hpos := he.pos; have hmargin := he.margin
  set ι := {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid}
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv := abs_niceWave h1
  have h0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  obtain ⟨hspec, -⟩ := niceAt_spec hpos heδ h1
  -- the four circles on the pants
  have hout : range (niceAt B e 1 B.slid) =
      B.chart '' roundCircle (B.shape.oldLeft + e) (B.shape.keptRight - e) := by
    rw [niceAt, if_pos rfl, range_comp]
    simp [range_roundCurve (show B.shape.oldLeft + e < B.shape.keptRight - e by linarith)]
  have hinn : range (niceAt B e 1 B.kept) =
      B.chart '' roundCircle (B.shape.oldRight - e) (B.shape.keptRight - 2 * e) := by
    rw [niceAt, if_neg B.kept_ne, if_pos rfl, range_comp]
    simp [range_roundCurve (show B.shape.oldRight - e < B.shape.keptRight - 2 * e by linarith)]
  have hrest : ∀ m, m ≠ B.kept → m ≠ B.slid →
      range (niceAt B e 1 m) = range (bandCurve B.shell ((1 : ℝ) * (1 / 8), 0) m) := fun m k s => by
    rw [niceAt, if_neg s, if_neg k]
  have hcoreRest : ∀ m, m ≠ B.kept → m ≠ B.slid →
      range (B.coreCurve m) = range (bandCurve B.shell (0 : ℝ × ℝ) m) := fun m _ _ =>
    range_coreCurve_band m
  obtain ⟨⟨o1, o2, o3⟩, hwo, hwi⟩ := niceAt_ends hpos heδ h1
  have hwout : roundCircle (B.shape.oldLeft + e) (B.shape.keptRight - e) ⊆ B.window := by
    rw [← range_roundCurve (show B.shape.oldLeft + e < B.shape.keptRight - e by linarith)]
    simpa using hwo
  have hwinn : roundCircle (B.shape.oldRight - e) (B.shape.keptRight - 2 * e) ⊆ B.window := by
    rw [← range_roundCurve (show B.shape.oldRight - e < B.shape.keptRight - 2 * e by linarith)]
    simpa using hwi
  have hth := thickened_subset_window B
  obtain ⟨P, hPs, hPr, hPq, hPc⟩ := he.exists_pantsPicture (a := range ∘ B.coreCurve)
    (b := range ∘ niceAt B e 1) B.isDisc (hth.trans B.window_subset)
    (fun z hz => chart_mem_iff_forms range_coreCurve_round.1 roundCircle_core_subset_window.1
      range_coreCurve_round.2 roundCircle_core_subset_window.2 h0 hcoreRest (hth hz))
    (fun z hz => (chart_mem_iff_forms hout hwout hinn hwinn hv hrest (hth hz)).trans or_comm)
  -- the other bands
  choose Q hQs hQr hQq hQc using fun l : ι => exists_bandPicture (a := range ∘ B.coreCurve)
    (b := range ∘ niceAt B e 1) (B.isBandFamily_shell.isBand l.1) (by norm_num : (1 / 8 : ℝ) ≠ 0)
    (by norm_num)
    (fun q hq => (shell_mem_iff_wave h0
      (fun m hm => by
        rcases hm with rfl | rfl
        exacts [range_coreCurve_round.2.trans_subset
            (image_mono roundCircle_core_subset_window.2),
          range_coreCurve_round.1.trans_subset (image_mono roundCircle_core_subset_window.1)])
      hcoreRest l.2.1 l.2.2 hq).trans (by simp [wave]))
    (fun q hq => (shell_mem_iff_wave hv (fun m hm => range_niceAt_subset hpos heδ h1 hm) hrest
      l.2.1 l.2.2 hq).trans (by simp [wave]))
  have hQdisj : Pairwise fun l l' => Disjoint (Q l).support (Q l').support := fun l l' hne => by
    show Disjoint (Q l).support (Q l').support
    rw [hQs, hQs, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    exact hne (Subtype.ext (B.isBandFamily_shell.eq_of_apply_eq l'.1 l.1 q' q hq' hq heq).symm)
  set F := LocalPicture.family Q hQdisj
  have hPF : Disjoint P.support F.support := by
    rw [hPs, disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 (show B.chart z ∈ ⋃ l, (Q l).support from hm)
    rw [hQs] at hl
    obtain ⟨q, hq, heq⟩ := hl
    exact B.shell_window l.1 l.2.1 l.2.2 q hq ⟨z, hth hz, heq.symm⟩
  set PF := P.sum F hPF
  have hsub : curveUnion (range ∘ niceAt B e 1) ⊆ PF.support := fun x hx => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    show x ∈ P.support ∪ ⋃ l, (Q l).support
    simp only [hPs, hQs]
    by_cases h : l = B.kept ∨ l = B.slid
    · refine Or.inl ?_
      rcases h with rfl | rfl
      · refine image_mono ?_ (hinn.subset hl)
        rw [← range_roundCurve (by linarith)]
        refine B.shape.range_roundCurve_subset (by linarith) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;>
          simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
      · refine image_mono ?_ (hout.subset hl)
        rw [← range_roundCurve (by linarith)]
        refine B.shape.range_roundCurve_subset (by linarith) ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ <;>
          simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] <;> nlinarith
    · obtain ⟨k, s⟩ := not_or.1 h
      rw [comp_apply, hrest l k s, B.isBandFamily_shell.range_bandCurve] at hl
      obtain ⟨θ, rfl⟩ := hl
      exact Or.inr (mem_iUnion.2 ⟨⟨l, k, s⟩, (θ, _), (abs_wave_le _ θ).trans_lt hv, rfl⟩)
  have hW : Disjoint PF.support W := by
    show Disjoint (P.support ∪ ⋃ l, (Q l).support) _
    simp only [hPs, hQs, disjoint_union_left, disjoint_iUnion_left]
    refine ⟨(B.disjoint_avoid.mono_left (image_mono hth)).mono_right hWK, fun l => ?_⟩
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hm
    exact B.isBandFamily_shell.notMem l.1 q hq (hWK hm)
  have hWoff : W ⊆ offCurves (range ∘ B.coreCurve) (range ∘ niceAt B e 1) := fun w hw h => by
    rcases h with h | h <;> obtain ⟨m, hm⟩ := mem_iUnion.1 h
    · obtain ⟨θ, rfl⟩ := (B.range_coreCurve m).subset hm
      exact B.isBandFamily_shell.notMem m (θ, 0) (by simp) (hWK hw)
    · exact disjoint_left.1 (hspec m).2 hm (hWK hw)
  have hclosed : ∀ f : Fin d → Circle → S,
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f l)) →
        IsClosed (curveUnion (range ∘ f)) := fun f hf =>
    isClosed_iUnion_of_finite fun l => (isCompact_range (hf l).contMDiff.continuous).isClosed
  set T := PF.table (W := W) (hclosed _ B.isSmoothEmbedding_coreCurve)
    (hclosed _ fun l => (hspec l).1) hsub hW hWoff (fun p hp => hcomp p hp)
  refine ⟨T, ?_, ?_, ?_, hPr, fun c => (hPc c).imp fun _ h => h.2, fun l => hQr l.1 l.2⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩)
    · obtain ⟨z, -, heq, hlo, -⟩ := hPc (k, s)
      have hA : P.crossing (k, s) ∈ B.chart '' roundCircle (B.shape.lowerEnds k).1
          (B.shape.lowerEnds k).2 := heq ▸ mem_image_of_mem _ hlo
      cases k
      case p | e => exact range_coreCurve_round.2.symm.subset hA
      case q | f => exact range_coreCurve_round.1.symm.subset hA
    · obtain ⟨q, hq0, -, hq⟩ := hQc l s
      show (Q l).crossing s ∈ range (B.coreCurve l.1)
      rw [hq, B.range_coreCurve]
      exact ⟨q.1, congrArg _ (Prod.ext rfl hq0.symm)⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩)
    · obtain ⟨z, -, heq, -, hup, -⟩ := hPc (k, s)
      have hB : P.crossing (k, s) ∈ B.chart '' roundCircle (B.shape.upperEnds e k).1
          (B.shape.upperEnds e k).2 := heq ▸ mem_image_of_mem _ hup
      cases k
      case e | f => exact hinn.symm.subset hB
      case p | q => exact hout.symm.subset hB
    · obtain ⟨q, hq0, hqs, hq⟩ := hQc l s
      show (Q l).crossing s ∈ range (niceAt B e 1 l.1)
      rw [hq, hrest l.1 l.2.1 l.2.2, B.isBandFamily_shell.range_bandCurve]
      exact ⟨q.1, congrArg _ (Prod.ext rfl (by simp [wave, hqs, hq0]))⟩
  · rintro (⟨k, s⟩ | ⟨l, s⟩) <;> refine funext fun j => ?_
    · show (P.quarter (k, s) j).map Sum.inl = _
      rw [hPq]
      rfl
    · show (((Q l).quarter s j).map fun n => (l, n)).map Sum.inr = _
      rw [hQq]
      cases s <;> fin_cases j <;> rfl

omit he heδ in
/-- **The nice model next to a thin slide**: a family of disjoint circles off the avoided set,
isotopic to the thin family, crossing the circles before the slide and, for any marked points in
the avoided set that meet every component off these circles, with the picture of the nice
model. -/
theorem exists_niceModel [ConnectedSpace S] {ν η : ℝ} (P : IsThinParam B ν η) :
    ∃ c : Fin d → Circle → S,
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l) ∧ Disjoint (range (c l)) K) ∧
      (Pairwise fun l m => Disjoint (range (c l)) (range (c m))) ∧
      IsSmoothCircleIsotopy K (thinFamily B ν η) c ∧ CurveFamily.Crosses B.coreCurve c ∧
      ∀ W ⊆ K, (∀ p ∉ circleSet B.coreCurve,
        ∃ w ∈ W, w ∈ connectedComponentIn (circleSet B.coreCurve)ᶜ p) →
        ∃ (idx : Bool ⊕ {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid} ≃ Fin d)
          (T : RegionTable (range ∘ B.coreCurve) (range ∘ c) W
            (RegionName {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid})
            (Crossing {l : Fin d // l ≠ B.kept ∧ l ≠ B.slid})),
          (∀ x, (T.crossing x : S) ∈ range (B.coreCurve (idx (lowerIndex x)))) ∧
          (∀ x, (T.crossing x : S) ∈ range (c (idx (upperIndex x)))) ∧
          ∀ x, T.quarter x = modelQuarter x ∨
            T.quarter x = fun j : ZMod 4 => modelQuarter x (j + 2 : ZMod 4) := by
  obtain ⟨e, he, heδ⟩ := (eventually_isPictureSmall B).exists
  obtain ⟨hspec, hdisj⟩ := niceAt_spec he.pos heδ (s := 1) ⟨zero_le_one, le_rfl⟩
  refine ⟨niceAt B e 1, hspec, hdisj, isSmoothCircleIsotopy_thin_nice he.pos heδ P,
    crosses_core_nice he.pos heδ, fun W hWK hcomp => ?_⟩
  obtain ⟨T, hl, hu, hq, -⟩ := exists_niceTable he heδ hWK hcomp
  exact ⟨niceIndex B, T, hl, hu, fun x => Or.inl (hq x)⟩

end FarFloer.Signs

end

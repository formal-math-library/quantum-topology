/-
The readings of a family in the discs of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePair
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity

/-!
# Readings in the discs of two merging sheets

In the two discs one chart carries all cut-off functions, so there the reading of a family in that
chart is its own section.  Hence small readings give small sections.

## Main results

* `BorderedFloer.Strips.East.DoublePair.sheet_mem_east_iff`: the punctures in a disc.
* `BorderedFloer.Strips.East.DoublePair.rep_combine_eq`: the reading is the section.
* `BorderedFloer.Strips.East.DoublePair.norm_sectionValue_le`: small sections in the discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hv : IsStripMap v Pm Pp}
  {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A disc meets the punctures at east infinity in its centre. -/
theorem sheet_mem_east_iff (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.sheet k w ∈ E ↔ w = 0 := by
  rw [sheet, ((D.spec k).east _ (planePoint_mem hw)).1, planePoint, edgeCoord_eastPoint]

/-- In a disc the reading of a family in the chart of the disc is its section. -/
theorem rep_combine_eq (hp' : p ≠ ⊤) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool)
    {x : ℝ × ℝ} (hx : x ∈ mergeRegion t₀ D.radius) :
    CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η (D.chart k)) x =
      CR.rep (η (D.chart k)) x := by
  have hd := D.spec k
  obtain ⟨hsrc, hco⟩ := M.chartPoint_mem
    ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hx, (hd.part x hx).1⟩
  set q := chartPoint (M.cover.chart (D.chart k)) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart (D.chart k)).toFun q) = x := by
    rw [hco, ContinuousLinearEquiv.apply_symm_apply]
  have hψ : M.cover.psi (D.chart k) q = 1 := (hd.one x hx).1
  conv_lhs => rw [← hxq]
  rw [M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hsrc
      (subset_tsupport _ (show M.cover.psi (D.chart k) q ≠ 0 by rw [hψ]; exact one_ne_zero)),
    SourceCover.patch, Finset.sum_eq_single (D.chart k)
      (fun j _ hj => by rw [(hd.others x hx j hj).2, zero_smul]) (by simp),
    (hd.one x hx).2.1, one_smul, SourceCover.frameChange_self, ContinuousLinearMap.id_apply, hxq]

variable (hv hbd) in
/-- Small readings give small sections in the discs. -/
theorem norm_sectionValue_le (hp' : p ≠ ⊤) {δ : ℝ}
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ δ) (k : Bool)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) : ‖D.sectionValue η k w‖ ≤ δ := by
  refine (norm_le_pi_norm (CR.rep (η (D.chart k)) (planePoint t₀ w)) 0).trans ?_
  rw [← D.rep_combine_eq (hv := hv) (hbd := hbd) hp' η k (planePoint_mem hw)]
  exact hη _ _

end BorderedFloer.Strips.East.DoublePair

end

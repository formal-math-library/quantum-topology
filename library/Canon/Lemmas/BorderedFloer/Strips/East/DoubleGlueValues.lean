/-
The values of the maps near two merging sheets are small and miss the middle of the ray.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleInner
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZeroDisc
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlue
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedAvoids

/-!
# The values near two merging sheets

In a disc of a merging sheet, away from its centre, the corrected value in the chart at the
puncture depends continuously on the small numbers, the family and the point, and without merging
it is that of the map of the model.  So near the curve it stays small and misses `1 / 2`, uniformly
away from the centre, and at a matched zero the values on the whole piece do so too.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.discValue`: the value in a disc.

## Main results

* `BorderedFloer.Strips.East.DoublePair.eventually_discValue`: its size in the discs.
* `BorderedFloer.Strips.East.DoublePair.eventually_innerValue`: the size on the piece.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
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
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ × ℝ} {η : Fin M.cover.size → TR.StripSections 1 p}

/-- The corrected value in a disc in the chart at the puncture. -/
def discValue (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) (w : ℂ) : ℂ :=
  H.endChart (M.centre (D.sheet k w)) *
    Complex.exp (D.sectionValue η k w + D.correction s η k w)

/-- The map of the old source in a disc. -/
theorem outerCurve_eq_symm (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    D.outerCurve s η (D.sheet k w) = H.endChart.symm (D.discValue s η k w) :=
  D.outerCurve_sheet s η k hw

/-- Outside the cut-off nothing is corrected. -/
theorem discValue_of_le (k : Bool) {w : ℂ} (hw : D.cut.rOut ≤ ‖w‖) :
    D.discValue s η k w =
      H.endChart (M.centre (D.sheet k w)) * Complex.exp (D.sectionValue η k w) := by
  simp [discValue, correction, D.cut.zero_of_le_dist (by simpa using hw : D.cut.rOut ≤ dist w 0)]

/-- Without merging nothing is corrected away from the centre. -/
theorem discValue_zero (k : Bool) {w : ℂ} (hw : w ≠ 0) :
    D.discValue 0 η k w =
      H.endChart (M.centre (D.sheet k w)) * Complex.exp (D.sectionValue η k w) := by
  cases k <;> simp [discValue, correction, sheetCorrection_zero _ _ _ hw, sheetMixing_zero hw]

/-- On the piece the value over a point off the inner part is that in the disc. -/
theorem innerValue_eq_discValue (hp : 0 < s.1) (hq : 0 < s.2)
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) {z : ℂ} (hzi : 0 ≤ z.im) (hz : z ≠ 0)
    (hp' : s.1 < ‖doubleCover s.1 s.2 z‖ / 8) (hq' : s.2 < ‖doubleCover s.1 s.2 z‖ / 8)
    (hR : ‖doubleCover s.1 s.2 z‖ ≤ D.cut.rIn) :
    D.innerValue s η z =
      D.discValue s η (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z) := by
  conv_lhs => rw [eq_sheetRoot hp hq hzi hz hp' hq']
  exact D.innerValue_sheetRoot hp hq hmatch _ (doubleCover_im_nonneg hp.le hq.le hzi) hp' hq' hR

/-- A point of a disc lies over a chart at east infinity, where the centre is small. -/
theorem norm_endChart_sheet (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    M.centre (D.sheet k w) ∈ H.endChart.source ∧
      ‖H.endChart (M.centre (D.sheet k w))‖ < M.size :=
  M.norm_endChart_centre
    (not_disjoint_iff.2 ⟨_, (D.spec k).puncture.2.1, (D.spec k).puncture.1⟩)
    (M.cover.mem_nbhd (D.sheet_spec k hw).1.1)

/-- Off the centre the value is not zero. -/
theorem discValue_ne_zero (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
    (h0 : w ≠ 0) : D.discValue s η k w ≠ 0 :=
  mul_ne_zero (FlatSystem.endChart_ne_zero (D.norm_endChart_sheet k hw).1
    (M.centre_ne_puncture (mt (D.sheet_mem_east_iff k hw).1 h0))) (Complex.exp_ne_zero _)

/-- **The value is continuous** in the small numbers, the family and the point. -/
theorem continuousWithinAt_discValue (hp : 2 < p) (hp' : p ≠ ⊤) (s : ℝ × ℝ)
    (η : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
    (hs₁ : |s.1| < ‖w‖ / 8) (hs₂ : |s.2| < ‖w‖ / 8) :
    ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        D.discValue a.1.1 a.1.2 k a.2)
      (univ ×ˢ (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})) ((s, η), w) := by
  set S : Set (((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ) :=
    univ ×ˢ (ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
  have hmem : ((s, η), w) ∈ S := ⟨mem_univ _, hw⟩
  set g : Bool → ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ → ℂ := fun l a =>
    scalarEquiv (TR.stripEval hp hp' (a.1.2 (D.chart l)) (planePoint t₀ a.2)) with hgdef
  have hplane : Continuous (planePoint t₀) :=
    Complex.equivRealProdCLM.continuous.comp (continuous_eastPoint t₀)
  have hg : ∀ l, Continuous (g l) := fun l =>
    scalarEquiv.continuous.comp (continuous_eval.comp
      (((TR.stripEval hp hp').continuous.comp ((continuous_apply (D.chart l)).comp
        (continuous_snd.comp continuous_fst))).prodMk (hplane.comp continuous_snd)))
  have hg0 : ∀ l, Continuous fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
      g l (a.1, 0) := fun l => (hg l).comp (continuous_fst.prodMk continuous_const)
  have hsv : ∀ l, ∀ a ∈ S, D.sectionValue a.1.2 l a.2 = g l a := fun l a ha => by
    rw [sectionValue, hgdef]
    simp only
    rw [TR.stripEval_apply, TR.stripClamp_of_mem
      (mem_strip_of_mem_mergeRegion (D.spec l).radius.2 (planePoint_mem ha.2))]
  have hh : ∀ l, ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ => D.holo l a.2)
      S ((s, η), w) := fun l =>
    (((D.spec l).holomorphic.1.differentiableAt (isOpen_ball.mem_nhds hw.1)).continuousAt.comp'
      (f := fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ => a.2)
      continuousAt_snd).continuousWithinAt
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have hΔ : ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        D.readingDiff a.1.2 a.2) S ((s, η), w) := by
    refine ((((hh true).add (hg true).continuousWithinAt).sub
      ((hh false).add (hg false).continuousWithinAt)).sub
        ((continuousWithinAt_const (b := D.holo true 0)).add (hg0 true).continuousWithinAt |>.sub
          ((continuousWithinAt_const (b := D.holo false 0)).add
            (hg0 false).continuousWithinAt))).congr_of_mem (fun a ha => ?_) hmem
    have h0 : ((a.1, (0 : ℂ)) :
        ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ) ∈ S := ⟨mem_univ _, h00⟩
    simp only [readingDiff, reading, upperReflect_of_nonneg ha.2.2, upperReflect_of_nonneg h00.2,
      hsv _ a ha, ← hsv _ (a.1, 0) h0, Pi.add_apply, Pi.sub_apply]
  have hc : ∀ (κ' a' b' : ℝ), ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        sheetCorrection κ' a' b' a.1.1.1 a.1.1.2 a.2) S ((s, η), w) ∧
      ContinuousWithinAt (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        sheetMixing a.1.1.1 a.1.1.2 a.2) S ((s, η), w) := fun κ' a' b' => by
    obtain ⟨h1, h2⟩ := contDiffAt_sheetCorrection hs₁ hs₂ κ' a' b' (n := 0)
    have hf : ContinuousAt (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        (a.1.1, a.2)) ((s, η), w) := by fun_prop
    exact ⟨(h1.continuousAt.comp' (f := fun a : ((ℝ × ℝ) × (Fin M.cover.size →
        TR.StripSections 1 p)) × ℂ => (a.1.1, a.2)) hf).continuousWithinAt,
      (h2.continuousAt.comp' (f := fun a : ((ℝ × ℝ) × (Fin M.cover.size →
        TR.StripSections 1 p)) × ℂ => (a.1.1, a.2)) hf).continuousWithinAt⟩
  have hcut : ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ => (D.cut a.2 : ℂ))
      S ((s, η), w) :=
    (Complex.continuous_ofReal.comp (D.cut.continuous.comp continuous_snd)).continuousWithinAt
  have hcorr : ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        D.correction a.1.1 a.1.2 k a.2) S ((s, η), w) := by
    cases k
    · refine (hcut.mul ((hc D.lower D.right D.left).1.sub
        ((hc 0 0 0).2.mul hΔ))).congr_of_mem (fun a _ => ?_) hmem
      simp [correction]
    · refine (hcut.mul ((hc (D.left + D.right - D.lower) D.left D.right).1.add
        ((hc 0 0 0).2.mul hΔ))).congr_of_mem (fun a _ => ?_) hmem
      simp [correction]
  have hsheet : ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ => D.sheet k a.2)
      S ((s, η), w) :=
    (D.continuousOn_sheet k).comp (t := ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
      continuous_snd.continuousOn (fun a ha => ha.2) _ hmem
  have hcen : ContinuousWithinAt
      (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ =>
        H.endChart (M.centre (D.sheet k a.2))) S ((s, η), w) :=
    ContinuousAt.comp_continuousWithinAt (f := fun a :
        ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × ℂ => M.centre (D.sheet k a.2))
      (H.endChart.continuousAt (D.norm_endChart_sheet k hw).1)
      (M.isCentre.continuous.continuousAt.comp_continuousWithinAt hsheet)
  refine (hcen.mul (((hg k).continuousWithinAt.add hcorr).cexp)).congr_of_mem (fun a ha => ?_) hmem
  simp only [discValue, hsv k a ha, Pi.mul_apply, Pi.add_apply]

variable [BorderedRiemannSurface X] [CompactSpace X]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- The map of the model in a disc for small readings. -/
theorem discValue_zero_spec (hp' : p ≠ ⊤) {δ : ℝ} (hδ : δ < M.radius)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ δ) (k : Bool)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    let y := H.endChart (M.centre (D.sheet k w)) * Complex.exp (D.sectionValue η k w)
    ‖y‖ < M.size * Real.exp M.radius ∧ (y = ((1 / 2 : ℝ) : ℂ) →
      M.curve η (D.sheet k w) = H.endChart.symm ((1 / 2 : ℝ) : ℂ)) := by
  intro y
  have hlt := (D.norm_endChart_sheet k hw).2
  refine ⟨?_, fun hy => by rw [D.curve_sheet η k hw]; exact congrArg _ hy⟩
  rw [norm_mul, Complex.norm_exp]
  refine mul_lt_mul' hlt.le (Real.exp_lt_exp.2 ?_) (Real.exp_pos _).le
    ((norm_nonneg _).trans_lt hlt)
  exact (Complex.re_le_norm _).trans_lt ((D.norm_sectionValue_le hv hbd hp' hη k hw).trans_lt hδ)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A curve that avoids the region of the basepoint misses the middle of its ray. -/
theorem ne_middle_of_avoids {Y : Type*} {f : Y → H.Surface} (h : ∀ q, f q ∉ H.baseRegion) (q : Y) :
    f q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun he => by
  have hray : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
  have hn : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H.alphaSet ∪ H.betaSet := by
    obtain ⟨hsrc, hα⟩ := DomainFiniteness.baseRay_subset H hray
    rintro (h' | h')
    · exact hα h'
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
  exact h q (he ▸ mem_iUnion₂.2 ⟨_, hray, mem_connectedComponentIn hn⟩)

/-- **The values in the discs**: near a family whose map avoids the region of the basepoint and
no merging they are small and miss `1 / 2`, uniformly away from the centres, and the maps of the
model miss the middle of the ray. -/
theorem eventually_discValue (hp : 2 < p) (hp' : p ≠ ⊤) (havoid : ∀ q, u q ∉ H.baseRegion)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) {ρ : ℝ} (hρ : 0 < ρ) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀),
        (∀ q, M.curve a.2 q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) ∧
        ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, ρ ≤ ‖w‖ →
          ‖D.discValue a.1 a.2 k w‖ < M.size * Real.exp M.radius ∧
            D.discValue a.1 a.2 k w ≠ ((1 / 2 : ℝ) : ℂ) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hδ₁r : c' < M.radius := hc'δ.trans_le hδ.le_radius
  have hη₀' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c' :=
    fun i x => (hη₀ i x).trans ((le_max_left c 0).trans hc'.le)
  have hne : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := ne_middle_of_avoids havoid
  have hmid : ∀ᶠ η in 𝓝 η₀, ∀ q, M.curve η q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := by
    refine (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun η q => M.curve η q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) fun q _ => ?_).mono
        fun η hη q => hη q (mem_univ q)
    exact (M.continuousAt_curve hv hbd hp hp' hδ hc hη₀ q).eventually_ne
      (by rw [hu]; exact hne q)
  set A : Set ℂ := closedBall 0 D.cut.rOut ∩ {w | ρ ≤ ‖w‖} ∩ {w | 0 ≤ w.im}
  have hA : IsCompact A :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
      |>.inter_right (isClosed_le continuous_const Complex.continuous_im)
  set G : Set ℂ := ball 0 (M.size * Real.exp M.radius) \ {((1 / 2 : ℝ) : ℂ)}
  have hG : IsOpen G := isOpen_ball.sdiff isClosed_singleton
  have hball : ball (0 : ℂ) D.radius ∈ 𝓝ˢ (closedBall (0 : ℂ) D.cut.rOut) :=
    isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball D.cut_lt)
  have hdisc : ∀ k, ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀), ∀ w ∈ A, D.discValue a.1 a.2 k w ∈ G := by
    intro k
    refine hA.eventually_forall_of_forall_eventually
      (P := fun (a : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) w =>
        w ∈ A → D.discValue a.1 a.2 k w ∈ G) (fun w hw => ?_) |>.mono fun a ha w hw => ha w hw hw
    have hwA : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball D.cut_lt hw.1.1, hw.2⟩
    have hw0 : 0 < ‖w‖ := hρ.trans_le hw.1.2
    have hc := D.continuousWithinAt_discValue hp hp' 0 η₀ k hwA (by simpa using hw0)
      (by simpa using hw0)
    have hval : D.discValue 0 η₀ k w ∈ G := by
      obtain ⟨h1, h2⟩ := D.discValue_zero_spec hv hbd hp' hδ₁r hη₀' k hwA
      rw [D.discValue_zero k (norm_pos_iff.1 hw0)]
      exact ⟨mem_ball_zero_iff.2 h1, fun he => hne _ (hu ▸ h2 he)⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.preimage_mem_nhdsWithin (hG.mem_nhds hval))]
      with a ha hwA'
    exact ha ⟨mem_univ _, closedBall_subset_ball D.cut_lt hwA'.1.1, hwA'.2⟩
  have hηsnd : Tendsto (fun a : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p) => a.2)
      (𝓝 ((0 : ℝ × ℝ), η₀)) (𝓝 η₀) := continuous_snd.tendsto _
  filter_upwards [eventually_all.2 hdisc, hηsnd.eventually hmid,
    hηsnd.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
      fun i x => (hη₀ i x).trans (le_max_left c 0))]
    with a ha hm hr
  refine ⟨hm, fun k w hw hwρ => ?_⟩
  rcases le_total ‖w‖ D.cut.rOut with hle | hle
  · obtain ⟨h1, h2⟩ := ha k w ⟨⟨mem_closedBall_zero_iff.2 hle, hwρ⟩, hw.2⟩
    exact ⟨mem_ball_zero_iff.1 h1, h2⟩
  · rw [D.discValue_of_le k hle]
    obtain ⟨h1, h2⟩ := D.discValue_zero_spec hv hbd hp' hδ₁r hr k hw
    exact ⟨h1, fun he => hm _ (h2 he)⟩

/-- **The values on the piece** of a matched zero near the curve are small and miss `1 / 2`. -/
theorem eventually_innerValue (hp : 2 < p) (hp' : p ≠ ⊤)
    (havoid : ∀ q, u q ∉ H.baseRegion) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
        D.IsMatchedZero hv hbd a.1 a.2 → ∀ z ∈ doublePiece a.1.1 a.1.2 (2 * D.gluingRadius),
          ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius ∧
            D.innerValue a.1 a.2.2 z ≠ ((1 / 2 : ℝ) : ℂ) := by
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hcl : closedBall (0 : ℂ) D.cut.rIn ⊆ ball 0 D.radius := closedBall_subset_ball hlt
  choose C hC using fun k => (isCompact_closedBall (0 : ℂ) D.cut.rIn).exists_bound_of_continuousOn
    ((D.spec k).holomorphic.1.continuousOn.mono hcl)
  have hsize : 0 < M.size :=
    (norm_nonneg _).trans_lt (D.norm_endChart_sheet true (w := 0)
      ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩).2
  obtain ⟨R, hR, hsmall⟩ := exists_innerValue_lt (p := p) D (ρ := D.cut.rIn)
    (C := max (C true) (C false) + δ) (ε := min (M.size * Real.exp M.radius) (1 / 2))
    D.cut.rIn_pos (lt_min (mul_pos hsize (Real.exp_pos _)) (by norm_num))
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  set ρ := min (2 * R) D.gluingRadius
  have hρ : 0 < ρ := lt_min (by linarith) hr
  have hproj : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => (a.1, a.2.2))
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 ((0 : ℝ × ℝ), η₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have hs : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), η₀), a.1.1 < min (ρ / 8) R ∧ a.1.2 < min (ρ / 8) R :=
    ((continuous_fst.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
      (by simpa using lt_min (show (0 : ℝ) < ρ / 8 by linarith) hR)).and
      ((continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simpa using lt_min (show (0 : ℝ) < ρ / 8 by linarith) hR))
  filter_upwards [hproj.eventually
    ((D.eventually_discValue hv hbd hp hp' havoid hδ hc hη₀ hu hρ).and (hs.and
    ((continuous_snd.tendsto _).eventually
      (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun i x => (hη₀ i x).trans (le_max_left c 0)))))]
    with a ⟨⟨_, hdv⟩, ⟨hs1, hs2⟩, hrep⟩ hz0 z hz
  obtain ⟨hp0, hq0, -, -⟩ := hz0.small
  rw [lt_min_iff] at hs1 hs2
  have hwD : doubleCover a.1.1 a.1.2 z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 (hz.2.2.trans_lt (by linarith)),
      doubleCover_im_nonneg hp0.le hq0.le hz.1⟩
  rcases le_total ρ ‖doubleCover a.1.1 a.1.2 z‖ with hw | hw
  · rw [D.innerValue_eq_discValue hp0 hq0 hz0.matched hz.1 hz.2.1 (by linarith) (by linarith)
      (hz.2.2.trans (by linarith))]
    exact hdv _ _ hwD hw
  · have hlt' := hsmall a.2.2 a.1 hp0 hq0 hs1.2.le hs2.2.le
      (hz0.differentiableOn_reading hp hp') (fun k w hw => ?_) hz0.matched z hz.2.1
      (hw.trans (min_le_left _ _))
    · rw [lt_min_iff] at hlt'
      refine ⟨hlt'.1, fun he => ?_⟩
      have := hlt'.2
      rw [he, Complex.norm_real] at this
      norm_num at this
    · have key : ∀ y ∈ ball (0 : ℂ) D.cut.rIn, 0 ≤ y.im →
          ‖D.holo k y + D.sectionValue a.2.2 k y‖ ≤ max (C true) (C false) + δ := fun y hy hi =>
        (norm_add_le _ _).trans (add_le_add ((hC k y (ball_subset_closedBall hy)).trans
          (by cases k <;> simp)) ((D.norm_sectionValue_le hv hbd hp' hrep k
            ⟨ball_subset_ball hlt.le hy, hi⟩).trans hc'δ.le))
      rw [reading, upperReflect]
      split_ifs with hi
      · exact key w hw hi
      · rw [Complex.norm_conj]
        exact key _ (by simpa using hw) (by rw [Complex.conj_im]; linarith [not_le.1 hi])

end BorderedFloer.Strips.East.DoublePair

end

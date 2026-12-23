/-
The equations at a section with the readings of a transferred pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleTransferCurve
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEquation
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZero
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleDiscReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZeroDisc
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.LiftEquation

/-!
# Sections with the readings of a pair

A section whose values on two merging sheets are the logarithms of a transferred pair has the
functions of the pair as readings: its matching value is the constant of the pair, the maps it
defines are the transferred curve and the form of the pair, and in the discs it solves the
equations with the terms of the sheets.  If it also stands for the moved curve off the discs, it
is a matched zero.

## Main results

* `BorderedFloer.Strips.East.DoublePair.HasPairValues`: the hypothesis on the values.
* `BorderedFloer.Strips.East.DoublePair.HasPairValues.matchValue_eq`: the constants match.
* `BorderedFloer.Strips.East.DoublePair.HasPairValues.innerValue_eq`: the map on the piece.
* `BorderedFloer.Strips.East.DoublePair.HasPairValues.isMatchedZero`: the zero.
-/

open scoped Manifold ContDiff Topology ComplexConjugate ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A section that is a continuously differentiable map on an open part has its derivative. -/
private theorem ae_jet_of_eqOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ} (ξ : TR.StripSections d p)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOs : O ⊆ strip) {G : ℝ × ℝ → Fin d → ℂ}
    (hG : ContDiffOn ℝ 1 G O) (h : EqOn (CR.rep ξ) G O) :
    ∀ᵐ x ∂volume.restrict O, CR.jet ξ x = (G x, fderiv ℝ G x (1, 0), fderiv ℝ G x (0, 1)) := by
  have hle : (volume : Measure (ℝ × ℝ)).restrict O ≤ volume.restrict strip :=
    Measure.restrict_mono hOs le_rfl
  have hval : (fun x => (CR.jet ξ x).1) =ᵐ[volume.restrict O] G :=
    ((CR.rep_ae_eq ξ).filter_mono (ae_mono hle)).trans
      ((ae_restrict_mem hO.measurableSet).mono fun x hx => h hx)
  let P₁ := (ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  let P₂ := (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))
  have hLp : ∀ (Q : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ∀ K ⊆ O,
      IsCompact K →
      MemLp (fun x => Q (CR.jet ξ x)) p (volume.restrict K) := fun Q K hK _ =>
    (Q.comp_memLp' (Lp.memLp (CR.jet ξ))).mono_measure
      (Measure.restrict_mono (hK.trans hOs) le_rfl)
  filter_upwards [hval,
    ae_eq_fderiv_of_hasWeakPartial hO hG ((ξ.2.1.1.mono hOs).congr hval EventuallyEq.rfl)
      (hLp P₁),
    ae_eq_fderiv_of_hasWeakPartial hO hG ((ξ.2.1.2.mono hOs).congr hval EventuallyEq.rfl)
      (hLp P₂)] with x h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace DoublePair

variable (D : DoublePair M t₀) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The values of a family on the half discs of radius `r` are the logarithms of a pair. -/
def HasPairValues (s : ℝ × ℝ) (η : Bool → ℂ → ℂ) (θ : Fin M.cover.size → TR.StripSections 1 p)
    (r : ℝ) : Prop :=
  ∀ k, ∀ w ∈ closedBall (0 : ℂ) r ∩ {w | 0 ≤ w.im},
    D.sectionValue θ k w = D.transferValue s η k w

namespace HasPairValues

variable {D} {s : ℝ × ℝ} {η : Bool → ℂ → ℂ} {θ : Fin M.cover.size → TR.StripSections 1 p}
  {r : ℝ} {b : M.data.Parameter} {β : ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {u' : X' → H.Surface} {v' : X' → ℂ}
  {Pm' Pp' E' : Set X'} {Φ : X → X'}
  (h : D.HasPairValues s η θ r) (hr : D.cut.rOut < r) (hrR : r < D.radius)
  (hT : D.IsTransfer b β s η u' v' Pm' Pp' E' Φ)
include h

/-- The readings above the axis. -/
theorem reading_eq (k : Bool) {w : ℂ} (hw : ‖w‖ ≤ r) (hi : 0 ≤ w.im) :
    D.reading θ k w = D.pairValue s η k w + D.matchShift s k := by
  rw [reading, upperReflect_of_nonneg hi, h k w ⟨mem_closedBall_zero_iff.2 hw, hi⟩, transferValue]
  ring

include hr hrR hT

/-- On the inner disc the readings are the functions with the constants. -/
theorem reading_eq_inner (k : Bool) {w : ℂ} (hw : ‖w‖ ≤ D.cut.rIn) :
    D.reading θ k w = η k w + D.matchShift s k := by
  have hwr : ‖w‖ ≤ r := hw.trans (D.cut.rIn_lt_rOut.le.trans hr.le)
  rcases le_or_gt 0 w.im with hi | hi
  · rw [reading_eq h k hwr hi, pairValue_of_le k hw]
  · have hc : 0 ≤ (conj w).im := by rw [Complex.conj_im]; linarith
    have h1 := reading_eq h k (w := conj w) (by rwa [Complex.norm_conj]) hc
    rw [pairValue_of_le k (by rwa [Complex.norm_conj]), reading, upperReflect_of_nonneg hc] at h1
    rw [reading, upperReflect, if_neg hi.not_ge, h1, map_add, Complex.conj_ofReal,
      ← hT.holomorphic.2.2 k _ (mem_ball_zero_iff.2
        (by rw [Complex.norm_conj]; exact hwr.trans_lt hrR)),
      Complex.conj_conj]

/-- The difference of the readings is that of the readings of the pair. -/
theorem readingDiff_eq {w : ℂ} (hw : ‖w‖ ≤ r) (hi : 0 ≤ w.im) :
    D.readingDiff θ w = D.pairValue s η true w - D.pairValue s η false w := by
  have h0 : ‖(0 : ℂ)‖ ≤ D.cut.rIn := by rw [norm_zero]; exact D.cut.rIn_pos.le
  rw [readingDiff, reading_eq h true hw hi, reading_eq h false hw hi,
    reading_eq_inner h hr hrR hT true h0, reading_eq_inner h hr hrR hT false h0,
    hT.holomorphic.2.1]
  ring

/-- **The constants match.** -/
theorem matchValue_eq :
    D.matchValue θ = (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 := by
  have h0 : ‖(0 : ℂ)‖ ≤ D.cut.rIn := by rw [norm_zero]; exact D.cut.rIn_pos.le
  rw [matchValue, reading_eq_inner h hr hrR hT true h0, reading_eq_inner h hr hrR hT false h0,
    hT.holomorphic.2.1]
  simp [matchShift]

/-- **The value on the piece** is that of the pair. -/
theorem innerValue_eq {z : ℂ} (hd : ‖doubleCover s.1 s.2 z‖ < D.cut.rIn) (hz : z ≠ 0)
    (hp : z ≠ s.1) (hq : z ≠ -(s.2 : ℂ)) :
    D.innerValue s θ z = Complex.exp ((D.angle : ℂ) * Complex.I +
      doubleLog s.1 s.2 D.left D.right D.lower z + pairFunction (η true) (η false) s.1 s.2 z) := by
  have h0 : ‖(0 : ℂ)‖ ≤ D.cut.rIn := by rw [norm_zero]; exact D.cut.rIn_pos.le
  have hc : D.reading θ true 0 - D.reading θ false 0 = -(D.matchShift s false : ℂ) := by
    rw [reading_eq_inner h hr hrR hT true h0, reading_eq_inner h hr hrR hT false h0,
      hT.holomorphic.2.1]
    simp [matchShift]
  have e : ∀ w : ℂ, ‖w‖ < D.cut.rIn → D.reading θ true w = η true w ∧
      D.reading θ false w + (D.reading θ true 0 - D.reading θ false 0) = η false w := fun w hw => by
    rw [hc, reading_eq_inner h hr hrR hT true hw.le, reading_eq_inner h hr hrR hT false hw.le]
    simp [matchShift]
    ring
  set W := doubleCover s.1 s.2 z with hW
  have hdsl : dslope (fun w => D.reading θ true w -
      (D.reading θ false w + (D.reading θ true 0 - D.reading θ false 0))) 0 W =
      dslope (fun w => η true w - η false w) 0 W := by
    have h0' : ‖(0 : ℂ)‖ < D.cut.rIn := by rw [norm_zero]; exact D.cut.rIn_pos
    rcases eq_or_ne W 0 with hW0 | hW0
    · rw [hW0, dslope_same, dslope_same]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) D.cut.rIn_pos] with w hw
      rw [(e w (mem_ball_zero_iff.1 hw)).2, (e w (mem_ball_zero_iff.1 hw)).1]
    · rw [dslope_of_ne _ hW0, dslope_of_ne _ hW0, slope_def_field, slope_def_field, (e W hd).2,
        (e 0 h0').2, (e W hd).1, (e 0 h0').1]
  rw [D.innerValue_of_ne hz hp hq, pairFunction, pairFunction, hdsl, (e W hd).2, (e W hd).1]

/-- **Off the inner discs the map is the moved curve.** -/
theorem outerCurve_sheet_eq_transfer (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) (hg : D.gluingRadius < ‖w‖)
    (hwr : ‖w‖ ≤ r) : D.outerCurve s θ (D.sheet k w) = u' (Φ (D.sheet k w)) := by
  obtain ⟨hp, hq⟩ := hT.abs_lt hg
  have hexp : D.sectionValue θ k w + D.correction s θ k w = η k w + D.sheetShift s k w +
      sheetMixing s.1 s.2 w * (η k w - η (!k) w) + D.matchShift s k - D.holo k w := by
    rw [h k w ⟨mem_closedBall_zero_iff.2 hwr, hw.2⟩, transferValue,
      ← pairValue_add_correction (D := D) (η := η) k hp hq, correction,
      readingDiff_eq h hr hrR hT hwr hw.2]
    cases k <;> simp [sheetShift] <;> ring
  rw [D.outerCurve_sheet s θ k hw, hexp, ← hT.endChart_value k hw hg,
    H.endChart.left_inv (hT.value k w hw hg).1]

/-- The equation of a sheet in its disc. -/
theorem ae_disc_equation [BorderedRiemannSurface X] [CompactSpace X]
    {hv : IsStripMap v Pm Pp}
    {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}
    (hp' : p ≠ ⊤) {c : P} (hcb : (c, b) ∈ M.domain) (k : Bool) :
    ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ r),
      TR.jetExpr (M.lead (D.chart k)) (M.zero (D.chart k)) x
          ((c, b), CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p θ (D.chart k)) x) +
        scalarEquiv.symm (D.chartTerm s θ (D.chart k) x) = 0 := by
  set O := openMergeRegion t₀ r
  have hO : IsOpen O := isOpen_openMergeRegion t₀ r
  have hsub : O ⊆ openMergeRegion t₀ D.radius := fun x hx => ⟨hx.1, hx.2.trans hrR⟩
  have hOs : O ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion (D.spec k).radius.2 (openMergeRegion_spec (hsub hx)).1
  obtain ⟨h1, h2, h3, h4⟩ := hT.small
  have hgr := D.gluingRadius_spec
  have hs : |s.1| < D.cut.rIn / 8 ∧ |s.2| < D.cut.rIn / 8 := by
    rw [abs_of_pos h1, abs_of_pos h2]
    constructor <;> linarith
  let F := fun x : ℝ × ℝ => D.transferValue s η k (edgeCoord t₀ x)
  let Fp := fun x : ℝ × ℝ => D.pairValue s η k (edgeCoord t₀ x)
  let Fh := fun x : ℝ × ℝ => D.holo k (edgeCoord t₀ x)
  have hball : ∀ x ∈ O, edgeCoord t₀ x ∈ ball (0 : ℂ) D.radius := fun x hx =>
    mem_ball_zero_iff.2 (hx.2.trans hrR)
  have hFp : ∀ x ∈ O, ContDiffAt ℝ ∞ Fp x := fun x hx =>
    (contDiffAt_pairValue hs hT.holomorphic.1 k (hball x hx)).comp x contDiff_edgeCoord.contDiffAt
  have hFh : ∀ x ∈ O, ContDiffAt ℝ ∞ Fh x := fun x hx =>
    ((((D.spec k).holomorphic.1.contDiffOn (n := ∞) isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (hball x hx))).restrict_scalars ℝ).comp x contDiff_edgeCoord.contDiffAt
  have hF : ∀ x ∈ O, ContDiffAt ℝ ∞ F x := fun x hx =>
    ((hFp x hx).add contDiffAt_const).sub (hFh x hx)
  have hG : ContDiffOn ℝ 1 (fun x => scalarEquiv.symm (F x)) O := fun x hx =>
    ((scalarEquiv.symm.contDiff.contDiffAt.comp x (hF x hx)).of_le (by simp)).contDiffWithinAt
  have hrep : EqOn (CR.rep (θ (D.chart k))) (fun x => scalarEquiv.symm (F x)) O := fun x hx => by
    have hi : 0 ≤ (edgeCoord t₀ x).im := edgeCoord_im_nonneg hx.1.le
    have h5 := h k _ ⟨mem_closedBall_zero_iff.2 hx.2.le, hi⟩
    rw [sectionValue, planePoint_edgeCoord] at h5
    exact ((ContinuousLinearEquiv.symm_apply_apply scalarEquiv _).symm.trans
      (congrArg scalarEquiv.symm h5))
  filter_upwards [ae_jet_of_eqOn (θ (D.chart k)) hO hOs hG hrep,
    ae_restrict_of_ae_restrict_of_subset hsub (ae_jet_reading (hv := hv) (hbd := hbd) hp' θ k),
    ae_restrict_mem hO.measurableSet] with x hx hj hxO
  have hi : 0 ≤ (edgeCoord t₀ x).im := edgeCoord_im_nonneg hxO.1.le
  have hd : ∀ e, fderiv ℝ (fun y => scalarEquiv.symm (F y)) x e =
      scalarEquiv.symm (fderiv ℝ F x e) := fun e => by
    have hc : HasFDerivAt (fun y => scalarEquiv.symm (F y)) _ x :=
      (scalarEquiv.symm.hasFDerivAt).comp x ((hF x hxO).differentiableAt (by simp)).hasFDerivAt
    rw [hc.fderiv]
    rfl
  have hFd : ∀ e, fderiv ℝ F x e = fderiv ℝ Fp x e - fderiv ℝ Fh x e := fun e => by
    have hc : HasFDerivAt F _ x := (((hFp x hxO).differentiableAt (by simp)).hasFDerivAt.add_const
      (D.matchShift s k : ℂ)).sub ((hFh x hxO).differentiableAt (by simp)).hasFDerivAt
    rw [hc.fderiv]
    rfl
  have hpair := equation_pairValue (t₀ := t₀) hs hT.holomorphic.1 k (x := x) (hxO.2.trans hrR)
  have hholo : fderiv ℝ Fh x (1, 0) + Complex.I * fderiv ℝ Fh x (0, 1) = 0 :=
    equation_comp_edgeCoord ((D.spec k).holomorphic.1.differentiableAt
      (isOpen_ball.mem_nhds (hball x hxO)))
  have hΔ := readingDiff_eq h hr hrR hT hxO.2.le hi
  obtain ⟨el, ez⟩ := (D.spec k).lead_zero_eq (hsub hxO) hcb (scalarEquiv.symm (F x))
  rw [hj, D.chartTerm_chart]
  refine scalarEquiv.injective ?_
  rw [hx]
  simp only [TR.jetExpr, el, ez, add_zero, map_add, map_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hd, hFd, sheetTerm, hΔ, Fp]
  cases k <;> simp only [sheetShift, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] at hpair ⊢ <;> linear_combination hpair - hholo

/-- **The zero.**  If such a section stands for the moved curve off the discs, with small readings
there, it is a matched zero. -/
theorem isMatchedZero [BorderedRiemannSurface X] [CompactSpace X]
    {hv : IsStripMap v Pm Pp}
    {hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)}
    (hp' : p ≠ ⊤) {K : H.StructureFamily} {x' y' : H.Generator}
    {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h' : IsSimpleCurve H K x' y' ρ' Pm' Pp' E' u' v') {c : P}
    (hc : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J c) (hcb : (c, b) ∈ M.domain)
    (hreg : M.data.IsRegular b)
    (hadapt : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    (hE : E.Finite)
    (hθ : ∀ i, ∀ z, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p θ i) z‖ < M.radius)
    (hpoint : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E → q ∈ D.far D.cut.rOut →
      M.point i q (M.cover.patch (M.cover.frameChange M.centre) θ i q) = u' (Φ q)) :
    D.IsMatchedZero hv hbd s ((c, b), θ) := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  obtain ⟨hρ0, hρ3, hρR⟩ := D.gluingRadius_spec
  have hfar : D.far D.cut.rOut ⊆ D.far D.gluingRadius :=
    far_anti (by linarith [D.cut.rIn_lt_rOut])
  refine ⟨hT.small, ⟨hcb, hreg⟩, fun q hq => ?_, (matchValue_eq h hr hrR hT).symm, fun i => ?_⟩
  · by_cases hqf : q ∈ D.far D.gluingRadius
    · have hnP : q ∉ Pm ∪ Pp := fun hP => hq (hv.subset_boundary hP)
      rw [← hT.map q hqf hnP]
      have := h'.source.1
      have := h'.source.2
      exact h'.isStripMap.re_mem_Ioo fun hb => hq ((hT.boundary_iff q hqf).1 hb)
    obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ : ∃ k, q ∈ D.sheet k '' (closedBall 0 D.gluingRadius ∩
        {w | 0 ≤ w.im}) := by
      by_contra hne
      exact hqf fun k hk => hne ⟨k, hk⟩
    have hwb : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball (by linarith) hw, hwi⟩
    have hlt := (hv.re_mem_Ioo hq)
    rw [(D.sheet_spec k hwb).2.2, eastPoint_re] at hlt
    rw [hT.shift k w hwb, eastPoint_re]
    exact hlt
  have hlift := M.ae_jetExpr_eq_zero_of_lift (u' := u') (Φ := Φ) hv hK h' hreg hadapt
    (isOpen_far D.cut_lt) (hT.continuousOn.mono hfar) (hT.injOn.mono hfar)
    (fun a ha => ⟨(hT.mem_iff a (hfar ha)).1, (hT.mem_iff a (hfar ha)).2.1⟩)
    (fun a ha => hT.boundary_iff a (hfar ha)) (fun a ha => hT.map a (hfar ha)) hbd hE hcb.2 θ i
    fun z hz hzΩ => by
      obtain ⟨hzs, hq, hqE⟩ := M.of_mem_offEast hz.1
      refine ⟨hθ i z, ?_⟩
      have hrep : CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p θ i) z =
          M.cover.patch (M.cover.frameChange M.centre) θ i
            (chartPoint (M.cover.chart i) z) := by
        rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) θ hq (subset_tsupport _ hz.2),
          (M.chartPoint_mem hzs).2, ContinuousLinearEquiv.apply_symm_apply]
      rw [hrep]
      exact hpoint i _ hq hqE hzΩ
  have hdisc := fun k => (ae_restrict_iff' (isOpen_openMergeRegion t₀ r).measurableSet).1
    (ae_disc_equation h hr hrR hT (hv := hv) (hbd := hbd) hp' hcb k)
  have hint : ∀ᵐ x ∂volume.restrict strip, x.1 < 1 := by
    rw [← FloerAnalysis.TR.restrict_interior_strip]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [show (strip : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ univ from rfl, interior_prod_eq,
      interior_Icc] at hx
    exact hx.1.2
  filter_upwards [hlift, hint, ae_restrict_of_ae (hdisc true), ae_restrict_of_ae (hdisc false)]
    with x hx hx1 hdt hdf htgt hψ
  set q := chartPoint (M.cover.chart i) x
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = x := by
    rw [show (M.cover.chart i).toFun q = toC x from (M.cover.chart i).right_inv' htgt,
      ContinuousLinearEquiv.apply_symm_apply]
  by_cases hqΩ : q ∈ D.far D.cut.rOut
  · have hterm : D.chartTerm s θ i x = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      split_ifs with hl
      · subst hl
        rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
        · simp [sheetTerm, D.cutDerivative_bump_eq_zero hw]
        · refine absurd ?_ (hqΩ l)
          refine ⟨edgeCoord t₀ x, ⟨mem_closedBall_zero_iff.2 hw,
            edgeCoord_im_nonneg hx1.le⟩, ?_⟩
          rw [sheet, planePoint_edgeCoord]
      · rfl
    rw [hterm, map_zero, add_zero, M.lead_eq_pathLead, M.zero_eq_pathZero]
    have := hx htgt hψ hqΩ
    rw [hc] at this
    exact this
  obtain ⟨k, w, ⟨hw, hwi⟩, hqw⟩ : ∃ k, q ∈ D.sheet k '' (closedBall 0 D.cut.rOut ∩
      {w | 0 ≤ w.im}) := by
    by_contra hne
    exact hqΩ fun k hk => hne ⟨k, hk⟩
  obtain ⟨hd, hcw, -⟩ := D.sheet_spec k ⟨closedBall_subset_ball D.cut_lt hw, hwi⟩
  rw [hqw] at hd hcw
  obtain rfl : i = D.chart k := by
    by_contra hne
    exact hψ ((D.weights_of_mem hd).1 i hne).1
  have hxO : x ∈ openMergeRegion t₀ r := by
    refine ⟨hx1, ?_⟩
    rw [coordOf, hxq] at hcw
    rw [hcw]
    exact (mem_closedBall_zero_iff.1 hw).trans_lt hr
  cases k
  · exact hdf hxO
  · exact hdt hxO

end HasPairValues

end DoublePair

end BorderedFloer.Strips.East

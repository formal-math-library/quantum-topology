/-
The equation near two merging sheets as a smooth map.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePairTerm
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroCriterion

/-!
# The equation near two merging sheets

For small `p, q` of all signs the equation of a model changes in the charts of two merging discs
by the terms of the pair.  The changed equation is smooth up to `p = q = 0`, where it is that of
the model; as the terms vanish where charts overlap, its zeros are found chart by chart.

## Main results

* `BorderedFloer.Strips.East.DoublePair.chartTerm_eq_zero`: no term where charts overlap.
* `BorderedFloer.Strips.East.DoublePair.exists_sheetMap`: the term of a sheet as a smooth map.
* `BorderedFloer.Strips.East.DoublePair.exists_doubleMap`: the changed equation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)

/-- The derivative of the cut-off vanishes outside its disc. -/
theorem cutDerivative_bump_eq_zero {x : ℝ × ℝ} (hx : D.cut.rOut < ‖edgeCoord t₀ x‖) :
    cutDerivative D.bump x = 0 := by
  have h : D.bump =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm).mem_nhds hx] with y hy
    exact D.cut.zero_of_le_dist (by simpa using hy.le)
  simp [cutDerivative, h.fderiv_eq]

/-- The support of the cut-off is bounded. -/
theorem tsupport_bump_subset : tsupport D.bump ⊆ {y | |y.2| < |t₀| + D.radius + 1} := fun y hy => by
  have hc : IsClosed {y : ℝ × ℝ | ‖edgeCoord t₀ y‖ ≤ D.cut.rOut} :=
    isClosed_le (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const
  have h : ‖edgeCoord t₀ y‖ ≤ D.cut.rOut := hc.closure_subset_iff.2 (fun z hz =>
    le_of_not_gt fun hlt => (show D.bump z ≠ 0 from hz)
      (D.cut.zero_of_le_dist (by simpa using hlt.le))) hy
  have h2 := Complex.abs_re_le_norm (edgeCoord t₀ y)
  rw [show (edgeCoord t₀ y).re = y.2 - t₀ by simp [edgeCoord]] at h2
  have h3 := abs_sub_abs_le_abs_sub y.2 t₀
  show |y.2| < _
  linarith [D.cut_lt]

/-- The difference of the two functions of the discs continues to the plane smoothly. -/
theorem exists_smooth_holoDiff : ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g ∧
    ∀ x, ‖edgeCoord t₀ x‖ ≤ D.cut.rOut →
      g x = D.holo true (edgeCoord t₀ x) - D.holo false (edgeCoord t₀ x) := by
  let b : ContDiffBump (0 : ℂ) :=
    { rIn := D.cut.rOut
      rOut := (D.cut.rOut + D.radius) / 2
      rIn_pos := D.cut.rOut_pos
      rIn_lt_rOut := by linarith [D.cut_lt] }
  let G := fun w => (b w : ℂ) * (D.holo true w - D.holo false w)
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun w => by
    rcases lt_or_ge ‖w‖ D.radius with hw | hw
    · have hh : ∀ j, ContDiffAt ℝ ∞ (D.holo j) w := fun j =>
        (((D.spec j).holomorphic.1.contDiffOn (n := ∞) isOpen_ball).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).restrict_scalars ℝ
      exact (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffAt.mul ((hh true).sub (hh false))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (D.cut.rOut + D.radius) / 2 < ‖w‖ by linarith [D.cut_lt])] with y hy
      simp [G, b.zero_of_le_dist (show b.rOut ≤ dist y 0 by simpa using le_of_lt hy)]
  refine ⟨fun x => G (edgeCoord t₀ x), hG.comp contDiff_edgeCoord, fun x hx => ?_⟩
  simp [G, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **No term where charts overlap.** -/
theorem chartTerm_eq_zero (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p)
    {i j : Fin M.cover.size} (hij : i ≠ j) {x : ℝ × ℝ} (hx : toC x ∈ (M.cover.chart i).target)
    (hψ : M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0) : D.chartTerm s η i x = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hl
  · subst hl
    rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
    · simp [sheetTerm, D.cutDerivative_bump_eq_zero hw]
    · have hm : chartPoint (M.cover.chart (D.chart l)) x ∈ D.disc l := by
        refine ⟨(M.cover.chart _).map_target' hx, ?_⟩
        rw [show (M.cover.chart (D.chart l)).toFun (chartPoint (M.cover.chart (D.chart l)) x) =
          toC x from (M.cover.chart _).right_inv' hx, ContinuousLinearEquiv.apply_symm_apply]
        refine ⟨?_, hw.trans_lt D.cut_lt⟩
        simpa [closedStrip] using (((M.cover.chart _).target_eq.subset hx).2).2
      exact absurd ((D.weights_of_mem hm).1 j hij.symm).1 hψ
  · rfl

/-- **The term of a sheet is a smooth map** into `L^p` of the parameters and the values in the
two charts, and vanishes with the parameters. -/
theorem exists_sheetMap (hp : 2 < p) (hp' : p ≠ ⊤) (l : Bool) :
    ∃ F : (ℝ × ℝ) × TR.StripSections 1 p × TR.StripSections 1 p →
        Lp (Fin 1 → ℂ) p (volume.restrict strip),
      ContDiffOn ℝ ∞ F (ball 0 (D.cut.rIn / 8) ×ˢ univ) ∧ (∀ ξ η, F (0, ξ, η) = 0) ∧
      ∀ s ∈ ball (0 : ℝ × ℝ) (D.cut.rIn / 8), ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        F (s, η (D.chart true), η (D.chart false)) =ᵐ[volume.restrict strip]
          fun x => scalarEquiv.symm (D.sheetTerm s η l x) := by
  have hρ : (0 : ℝ) < D.cut.rIn / 2 := half_pos D.cut.rIn_pos
  have hone : ∀ y, ‖edgeCoord t₀ y‖ < 2 * (D.cut.rIn / 2) → D.bump y = 1 := fun y hy =>
    D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith))
  obtain ⟨g, hg, hgv⟩ := D.exists_smooth_holoDiff
  obtain ⟨hφ, hφI⟩ := D.contDiff_bump
  have h0U : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (D.cut.rIn / 8) :=
    mem_ball_self (by linarith [D.cut.rIn_pos])
  have main : ∀ σ κ a b κ' a' b' : ℝ,
      ∃ F : (ℝ × ℝ) × TR.StripSections 1 p × TR.StripSections 1 p →
          Lp (Fin 1 → ℂ) p (volume.restrict strip),
        ContDiffOn ℝ ∞ F (ball 0 (D.cut.rIn / 8) ×ˢ univ) ∧ (∀ ξ η, F (0, ξ, η) = 0) ∧
        ∀ s ∈ ball (0 : ℝ × ℝ) (D.cut.rIn / 8), ∀ η : Fin M.cover.size → TR.StripSections 1 p,
          F (s, η (D.chart true), η (D.chart false)) =ᵐ[volume.restrict strip] fun x =>
            scalarEquiv.symm (cutDerivative D.bump x *
              (coupledShift (D.bump x) (sheetMixing s.1 s.2 (edgeCoord t₀ x))
                  (sheetCorrection κ a b s.1 s.2 (edgeCoord t₀ x))
                  (sheetCorrection κ' a' b' s.1 s.2 (edgeCoord t₀ x)) +
                σ * coupledGain (D.bump x) (sheetMixing s.1 s.2 (edgeCoord t₀ x)) *
                  D.readingDiff η (edgeCoord t₀ x))) := fun σ κ a b κ' a' b' => by
    let G := fun (c : ℝ × ℝ) (x : ℝ × ℝ) =>
      (σ : ℂ) * coupledGain (D.bump x) (sheetMixing c.1 c.2 (edgeCoord t₀ x))
    let S := fun (c : ℝ × ℝ) (x : ℝ × ℝ) =>
      coupledShift (D.bump x) (sheetMixing c.1 c.2 (edgeCoord t₀ x))
        (sheetCorrection κ a b c.1 c.2 (edgeCoord t₀ x))
        (sheetCorrection κ' a' b' c.1 c.2 (edgeCoord t₀ x))
    have hd : ∀ c ∈ ball (0 : ℝ × ℝ) (D.cut.rIn / 8), ∀ x, 2 * (D.cut.rIn / 2) ≤ ‖edgeCoord t₀ x‖ →
        ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) => G v.1 v.2) (c, x) ∧
          ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × (ℝ × ℝ) => S v.1 v.2) (c, x) := fun c hc x hx => by
      rw [show D.cut.rIn / 8 = D.cut.rIn / 2 / 4 by ring] at hc
      obtain ⟨h1, h2⟩ := contDiffAt_coupled κ a b κ' a' b' hφ hφI hc hx
      exact ⟨contDiffAt_const.mul h1, h2⟩
    have hU : IsOpen (ball (0 : ℝ × ℝ) (D.cut.rIn / 8)) := isOpen_ball
    obtain ⟨F, hF, hF0, hFv⟩ := exists_pairTerm (p := p) (t₀ := t₀) hp hp'
      hU hφ hone hρ D.tsupport_bump_subset (h := G) (k := S)
      (fun c hc x hx => (hd c hc x hx).1) (fun c hc x hx => (hd c hc x hx).2)
      (fun x hx => by simp [G, coupledGain, sheetMixing_zero hx])
      (fun x hx => by simp [S, coupledShift, sheetMixing_zero hx, sheetCorrection_zero _ _ _ hx])
      hg.contDiffOn
    refine ⟨F, hF, fun ξ η => hF0 ξ η h0U, fun s hs η => ?_⟩
    filter_upwards [hFv s hs (η (D.chart true)) (η (D.chart false)),
      ae_restrict_mem CR.measurableSet_strip] with x hx hxs
    rw [hx]
    congr 1
    simp only [cutTerm, G, S]
    rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hw | hw
    · simp [D.cutDerivative_bump_eq_zero hw]
    have hx0 : planePoint t₀ (edgeCoord t₀ x) = x := by
      rw [planePoint, ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]
    have h00 : planePoint t₀ 0 = ((1 : ℝ), t₀) := by simp [planePoint, eastPoint]
    have he0 : edgeCoord t₀ ((1 : ℝ), t₀) = 0 := by
      rw [← h00, planePoint, edgeCoord_eastPoint]
    rw [hgv x hw, hgv ((1 : ℝ), t₀) (by rw [he0, norm_zero]; exact D.cut.rOut_pos.le), he0]
    simp only [readingDiff, reading, upperReflect_of_nonneg (show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl),
      upperReflect_of_nonneg (edgeCoord_im_nonneg hxs.1.2), sectionValue, hx0, h00]
    ring
  cases l
  · obtain ⟨F, h1, h2, h3⟩ := main (-1) D.lower D.right D.left (D.left + D.right - D.lower)
      D.left D.right
    refine ⟨F, h1, h2, fun s hs η => (h3 s hs η).trans (Eventually.of_forall fun x => ?_)⟩
    simp [sheetTerm, sub_eq_add_neg]
  · obtain ⟨F, h1, h2, h3⟩ := main 1 (D.left + D.right - D.lower) D.left D.right D.lower D.right
      D.left
    refine ⟨F, h1, h2, fun s hs η => (h3 s hs η).trans (Eventually.of_forall fun x => ?_)⟩
    simp [sheetTerm]

variable [BorderedRiemannSurface X] [CompactSpace X] [FiniteDimensional ℝ P]

/-- **The changed equation.**  With the frames of values of a reference there is a map, smooth in
small `p, q` of all signs, the parameters and the families, equal to the equation of the model at
`p = q = 0` and with the same values, which vanishes near the reference exactly when in every chart
the equation with the term of the pair does almost everywhere where the cut-off is not zero. -/
theorem exists_doubleMap (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ) :
    ∀ η₀ : Fin M.cover.size → TR.StripSections 1 p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c) →
      ∀ K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ),
      ∀ hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K,
      (∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
        M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
          (M.base, M.cover.patch (M.cover.frameChange M.centre) η₀ i q) = K i q) →
      ∃ ε > (0 : ℝ), ∃ Φ : (ℝ × ℝ) × ((P × M.data.Parameter) ×
          (Fin M.cover.size → TR.StripSections 1 p)) →
          (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)),
        ContDiffOn ℝ ∞ Φ (ball 0 ε ×ˢ
          gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius)) ∧
        (∀ z, Φ (0, z) = gluedMap (M.cover.reading hv (M.isFrame hbd hv))
          (M.cover.gluing hv (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK))
          M.lead M.zero z) ∧
        (∀ s z, Φ (s, z) ∈ (M.cover.system hv
          (SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK)).values p) ∧
        ∀ᶠ z in 𝓝 (M.base, η₀),
          z ∈ gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius) ∧
          ∀ s ∈ ball (0 : ℝ × ℝ) ε, (Φ (s, z) = 0 ↔
            ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
              M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
              TR.jetExpr (M.lead i) (M.zero i) x
                  (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) +
                scalarEquiv.symm (D.chartTerm s z.2 i x) = 0) := by
  classical
  have hcrit := M.eventually_combineValue_eq_zero_iff (p := p) hv hbd hp hp' hδ hc
  refine fun η₀ hη₀ K hK hKeq => ⟨D.cut.rIn / 8, by linarith [D.cut.rIn_pos], ?_⟩
  set r := M.cover.reading hv (M.isFrame hbd hv)
  set hL' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hK
  choose F hF hF0 hFv using D.exists_sheetMap (p := p) hp hp'
  let T : (ℝ × ℝ) × ((P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) →
      (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) := fun c j =>
    ∑ l, if D.chart l = j then F l (c.1, c.2.2 (D.chart true), c.2.2 (D.chart false)) else 0
  refine ⟨fun c => combineValue (M.cover.gluing hv hL') p
    (fun j => TR.stripMap (M.lead j) (M.zero j) (readAt r j c.2) + T c j),
    ?_, fun z => ?_, fun s z => combineValue_mem_values hp' (M.cover.isProduct_glue hv hL') _, ?_⟩
  · refine (combineValue (M.cover.gluing hv hL') p).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun j => ContDiffOn.add ?_ (ContDiffOn.sum fun l _ => ?_))
    · have hr : ContDiff ℝ ∞ (readAt (p := p) (Q := P × M.data.Parameter) r j) :=
        ContinuousLinearMap.contDiff
          (E := (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))
          (F := (P × M.data.Parameter) × TR.StripSections 1 p) _
      exact ((M.isSmoothStripCoeff j).contDiffOn_stripMap hp hp').comp
        (hr.comp contDiff_snd).contDiffOn fun c hc => hc.2.2 j
    split_ifs
    · exact (hF l).comp (contDiff_fst.prodMk (((contDiff_apply ℝ _ (D.chart true)).comp
        (contDiff_snd.comp contDiff_snd)).prodMk ((contDiff_apply ℝ _ (D.chart false)).comp
          (contDiff_snd.comp contDiff_snd)))).contDiffOn fun c hc => ⟨hc.1, trivial⟩
    · exact contDiffOn_const
  · exact congrArg (combineValue (M.cover.gluing hv hL') p)
      (funext fun j => by simp [T, hF0])
  · refine (hcrit η₀ hη₀ K hK hKeq).mono fun z hz' => ⟨hz'.1, fun s hs => ?_⟩
    have hz := hz'.1
    have hzero := hz'.2
    let f := fun (i : Fin M.cover.size) (x : ℝ × ℝ) =>
      TR.jetExpr (M.lead i) (M.zero i) x (z.1, CR.jet (combine r p z.2 i) x) +
        scalarEquiv.symm (D.chartTerm s z.2 i x)
    have hT : ∀ i, T (s, z) i =ᵐ[volume.restrict strip]
        fun x => scalarEquiv.symm (D.chartTerm s z.2 i x) := fun i => by
      simp only [T, chartTerm, Fintype.sum_bool, map_add]
      refine (Lp.coeFn_add _ _).trans (EventuallyEq.add ?_ ?_) <;>
      · split_ifs
        · exact hFv _ s hs z.2
        · simp only [map_zero]
          exact Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)
    have hA : ∀ i, (TR.stripMap (M.lead i) (M.zero i) (readAt r i z) + T (s, z) i :
        Lp (Fin 1 → ℂ) p (volume.restrict strip)) =ᵐ[volume.restrict strip] f i := fun i =>
      (Lp.coeFn_add _ _).trans (EventuallyEq.add
        ((M.isSmoothStripCoeff i).stripMap_ae hp hp' (hz.2 i)) (hT i))
    have hB : ∀ i j, i ≠ j → ∀ x, toC x ∈ (M.cover.chart i).target →
        M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
        M.cover.psi j (chartPoint (M.cover.chart i) x) ≠ 0 →
        f i x = TR.jetExpr (M.lead i) (M.zero i) x (z.1, CR.jet (combine r p z.2 i) x) :=
      fun i j hij x hxt _ hψj => by
        have h0 : D.chartTerm s z.2 i x = 0 := D.chartTerm_eq_zero (p := p) s z.2 hij hxt hψj
        exact (congrArg (fun w : ℂ => TR.jetExpr (M.lead i) (M.zero i) x
          (z.1, CR.jet (combine r p z.2 i) x) + scalarEquiv.symm w) h0).trans (by simp)
    have hz0 := hzero (fun j => TR.stripMap (M.lead j) (M.zero j) (readAt r j z) + T (s, z) j) f
      hA hB
    exact hz0

end BorderedFloer.Strips.East.DoublePair

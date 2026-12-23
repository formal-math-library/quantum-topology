/-
The terms of two merging sheets tend to zero with the small numbers.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleDiscReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEquation
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZero
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CloseInSections
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.GluedZero

/-!
# The terms of two merging sheets in the limit

The terms that two merging sheets add to the equations are supported in an annulus about the
puncture, where their coefficients tend to zero uniformly with the two small numbers.  So they
tend to zero in `L^p`, uniformly over families with bounded values in the discs, and solutions of
the changed equations whose readings converge uniformly to those of a zero of the glued equation
converge to it in the norm of the sections.

## Main results

* `BorderedFloer.Strips.East.DoublePair.eventually_norm_sheetTerm_le`: the terms are small.
* `BorderedFloer.Strips.East.DoublePair.eventually_exists_termLp`: they are small in `L^p`.
* `BorderedFloer.Strips.East.DoublePair.tendsto_sections_of_solvesEquations`: the convergence.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The disc outside which the cut-off vanishes is compact. -/
theorem isCompact_cutDisc : IsCompact {x | ‖edgeCoord t₀ x‖ ≤ D.cut.rOut} := by
  have hc : Continuous (planePoint t₀) := by
    unfold planePoint eastPoint; fun_prop
  refine ((isCompact_closedBall (0 : ℂ) D.cut.rOut).image hc).of_isClosed_subset
    (isClosed_le (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const)
    fun x hx => ⟨edgeCoord t₀ x, mem_closedBall_zero_iff.2 hx, ?_⟩
  rw [planePoint, ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]

/-- The derivative of the cut-off vanishes where it is one. -/
theorem cutDerivative_bump_eq_zero_of_lt {x : ℝ × ℝ} (hx : ‖edgeCoord t₀ x‖ < D.cut.rIn) :
    cutDerivative D.bump x = 0 := by
  have h : D.bump =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm
      continuous_const).mem_nhds hx] with y hy
    exact D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt hy))
  simp [cutDerivative, h.fderiv_eq]

/-- **The terms are small.**  As the two numbers tend to zero the terms of the sheets tend to zero
uniformly on the strip and over families with bounded values in the discs. -/
theorem eventually_norm_sheetTerm_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), ∀ η : Fin M.cover.size → TR.StripSections 1 p,
      (∀ j, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, ‖D.sectionValue η j w‖ ≤ C) →
      ∀ l, ∀ x ∈ strip, ‖D.sheetTerm s η l x‖ ≤ ε := by
  obtain ⟨hφ, hφI⟩ := D.contDiff_bump
  obtain ⟨g, hg, hgv⟩ := D.exists_smooth_holoDiff
  set B : ℝ × ℝ → ℝ := fun x => ‖g x‖ + ‖g ((1 : ℝ), t₀)‖ + 4 * C
  have hK : IsCompact {x | ‖edgeCoord t₀ x‖ ≤ D.cut.rOut ∧ D.cut.rIn ≤ ‖edgeCoord t₀ x‖} :=
    D.isCompact_cutDisc.inter_right
      (isClosed_le continuous_const (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm)
  have hdc : Continuous (cutDerivative D.bump) := by
    have := hφ.continuous_fderiv (by simp)
    unfold cutDerivative
    fun_prop
  have main : ∀ κ a b κ' a' b' : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ × ℝ),
      ∀ x ∈ {x | ‖edgeCoord t₀ x‖ ≤ D.cut.rOut ∧ D.cut.rIn ≤ ‖edgeCoord t₀ x‖},
        ‖cutDerivative D.bump x‖ *
            (‖coupledShift (D.bump x) (sheetMixing s.1 s.2 (edgeCoord t₀ x))
                (sheetCorrection κ a b s.1 s.2 (edgeCoord t₀ x))
                (sheetCorrection κ' a' b' s.1 s.2 (edgeCoord t₀ x))‖ +
              ‖coupledGain (D.bump x) (sheetMixing s.1 s.2 (edgeCoord t₀ x))‖ * B x) < ε :=
    fun κ a b κ' a' b' => hK.eventually_forall_of_forall_eventually fun x hx => by
      obtain ⟨h1, h2⟩ := contDiffAt_coupled (t₀ := t₀) κ a b κ' a' b' hφ hφI
        (c := (0 : ℝ × ℝ)) (ρ := D.cut.rIn / 2) (mem_ball_self (by linarith [D.cut.rIn_pos]))
        (show 2 * (D.cut.rIn / 2) ≤ ‖edgeCoord t₀ x‖ by linarith [hx.2])
      have hcont := ((hdc.comp continuous_snd).norm.continuousAt (x := ((0 : ℝ × ℝ), x))).mul
        (h2.continuousAt.norm.add (h1.continuousAt.norm.mul
          (((hg.continuous.comp continuous_snd).norm.add (continuous_const (y := ‖g (1, t₀)‖))).add
            (continuous_const (y := 4 * C))).continuousAt))
      have hw : edgeCoord t₀ x ≠ 0 := norm_ne_zero_iff.1 (D.cut.rIn_pos.trans_le hx.2).ne'
      exact hcont.eventually_lt_const (by
        simp [coupledShift, coupledGain, sheetMixing_zero hw, sheetCorrection_zero _ _ _ hw, hε])
  filter_upwards [main (D.left + D.right - D.lower) D.left D.right D.lower D.right D.left,
    main D.lower D.right D.left (D.left + D.right - D.lower) D.left D.right] with s h1 h2 η hη l x
    hxs
  rcases lt_or_ge D.cut.rOut ‖edgeCoord t₀ x‖ with hout | hout
  · simp [sheetTerm, D.cutDerivative_bump_eq_zero hout, hε.le]
  rcases lt_or_ge ‖edgeCoord t₀ x‖ D.cut.rIn with hin | hin
  · simp [sheetTerm, D.cutDerivative_bump_eq_zero_of_lt hin, hε.le]
  have hw : edgeCoord t₀ x ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 (hout.trans_lt D.cut_lt), edgeCoord_im_nonneg hxs.1.2⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have he0 : edgeCoord t₀ ((1 : ℝ), t₀) = 0 := by
    rw [show ((1 : ℝ), t₀) = planePoint t₀ 0 by simp [planePoint, eastPoint], planePoint,
      edgeCoord_eastPoint]
  have hdiff : ‖D.readingDiff η (edgeCoord t₀ x)‖ ≤ B x := by
    rw [readingDiff, reading, reading, upperReflect_of_nonneg hw.2, upperReflect_of_nonneg hw.2,
      upperReflect_of_nonneg h0.2, upperReflect_of_nonneg h0.2]
    calc _ = ‖(g x - g ((1 : ℝ), t₀)) +
          ((D.sectionValue η true (edgeCoord t₀ x) - D.sectionValue η false (edgeCoord t₀ x)) -
            (D.sectionValue η true 0 - D.sectionValue η false 0))‖ := by
          rw [hgv x hout, hgv _ (by rw [he0, norm_zero]; exact D.cut.rOut_pos.le), he0]
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ((norm_sub_le _ _).trans
          ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hη true _ hw) (hη false _ hw)))
            ((norm_sub_le _ _).trans (add_le_add (hη true _ h0) (hη false _ h0)))).trans_eq
              (by ring))))
  have hbound : ∀ S G : ℂ, ‖cutDerivative D.bump x‖ * (‖S‖ + ‖G‖ * B x) < ε →
      ‖cutDerivative D.bump x * (S + G * D.readingDiff η (edgeCoord t₀ x))‖ ≤ ε ∧
        ‖cutDerivative D.bump x * (S - G * D.readingDiff η (edgeCoord t₀ x))‖ ≤ ε := by
    intro S G h
    have hG : ‖G * D.readingDiff η (edgeCoord t₀ x)‖ ≤ ‖G‖ * B x := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    constructor <;> rw [norm_mul] <;> refine le_trans ?_ h.le <;>
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    · exact (norm_add_le _ _).trans (add_le_add le_rfl hG)
    · exact (norm_sub_le _ _).trans (add_le_add le_rfl hG)
  cases l
  · simpa [sheetTerm] using (hbound _ _ (h2 x ⟨hout, hin⟩)).2
  · simpa [sheetTerm] using (hbound _ _ (h1 x ⟨hout, hin⟩)).1

/-- **The terms are small in `L^p`.** -/
theorem eventually_exists_termLp (hp : 2 < p) (hp' : p ≠ ⊤) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ × ℝ), ∀ η : Fin M.cover.size → TR.StripSections 1 p,
      (∀ j, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, ‖D.sectionValue η j w‖ ≤ C) →
      ∃ T : Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip), ‖T‖ ≤ ε ∧
        ∀ i, T i =ᵐ[volume.restrict strip] fun x => scalarEquiv.symm (D.chartTerm s η i x) := by
  choose F _ _ hFv using D.exists_sheetMap (p := p) hp hp'
  set A := {x : ℝ × ℝ | ‖edgeCoord t₀ x‖ ≤ D.cut.rOut}
  have hA : MeasurableSet A := D.isCompact_cutDisc.isClosed.measurableSet
  have hμA : volume.restrict strip A ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt D.isCompact_cutDisc.measure_lt_top).ne
  set one := indicatorConstLp p hA hμA (1 : ℝ)
  have hpos : (0 : ℝ) < ε / (2 * (‖one‖ + 1)) := by positivity
  filter_upwards [D.eventually_norm_sheetTerm_le (p := p) C hpos,
    ball_mem_nhds (0 : ℝ × ℝ) (show (0 : ℝ) < D.cut.rIn / 8 by linarith [D.cut.rIn_pos])]
    with s hs hsb η hη
  refine ⟨fun i => ∑ l, if D.chart l = i then F l (s, η (D.chart true), η (D.chart false)) else 0,
    (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_, fun i => ?_⟩
  swap
  · simp only [chartTerm, Fintype.sum_bool, map_add]
    refine (Lp.coeFn_add _ _).trans (EventuallyEq.add ?_ ?_) <;>
    · split_ifs
      · exact hFv _ s hsb η
      · simp only [map_zero]
        exact Lp.coeFn_zero (Fin 1 → ℂ) p (volume.restrict strip)
  have hle : ∀ l, ‖F l (s, η (D.chart true), η (D.chart false))‖ ≤
      ε / (2 * (‖one‖ + 1)) * ‖one‖ := fun l => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hFv l s hsb η, indicatorConstLp_coeFn (p := p) (hs := hA) (hμs := hμA)
      (c := (1 : ℝ)), ae_restrict_mem CR.measurableSet_strip] with x hx hx1 hxs
    rw [hx, hx1]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
    by_cases hxA : x ∈ A
    · simpa [indicator_of_mem hxA, scalarEquiv] using hs η hη l x hxs
    · simp [indicator_of_notMem hxA, sheetTerm,
        D.cutDerivative_bump_eq_zero (lt_of_not_ge hxA)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ =>
    show _ ≤ ε / (2 * (‖one‖ + 1)) * ‖one‖ from ?_)).trans ?_)
  · split_ifs
    · exact hle l
    · rw [norm_zero]; positivity
  · rw [Fintype.sum_bool, ← two_mul]
    field_simp
    nlinarith [norm_nonneg one]

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/- **Solutions near a zero are close in the norm.**  Let the derivative of the glued equation in
the sections at a zero have finite-dimensional kernel and closed range.  Solutions of the equations
with the terms of the two sheets, for numbers tending to zero, whose parameters converge and whose
readings converge uniformly to those of the zero, converge to it in the norm of the sections. -/
theorem tendsto_sections_of_solvesEquations [FiniteDimensional ℝ P] (hp : 2 < p) (hp' : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p)
    (hdom : (M.base, ξ.1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius))
    (hzero : gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead M.zero
      (M.base, ξ.1) = 0)
    (T : (M.cover.system hv (M.isFrame hbd hv)).sections p →L[ℝ]
      (M.cover.system hv hL').values p)
    (hT : ∀ η, (T η).1 = fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv))
      (M.cover.gluing hv hL') M.lead M.zero) (M.base, ξ.1) (0, η.1))
    [FiniteDimensional ℝ (LinearMap.ker (T : (M.cover.system hv (M.isFrame hbd hv)).sections p
      →ₗ[ℝ] (M.cover.system hv hL').values p))]
    (hrange : IsClosed (Set.range T)) {α : Type*} {l : Filter α} {s : α → ℝ × ℝ}
    {c : α → P × M.data.Parameter}
    {η : α → (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hs : Tendsto s l (𝓝 0)) (hc : Tendsto c l (𝓝 M.base))
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ a in l, ∀ i, ∀ z ∈ strip,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ((η a).1 - ξ.1) i) z‖ ≤ m)
    (hsolve : ∀ᶠ a in l, D.SolvesEquations hv hbd (s a) (c a, (η a).1)) :
    Tendsto η l (𝓝 ξ) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hinj : ∀ η : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      combine (M.cover.reading hv (M.isFrame hbd hv)) p η.1 = 0 → η = 0 := fun η h0 =>
    Subtype.ext <| funext fun j => (GluingSystem.pullSection_reading hp hp'
      (M.cover.isProduct_reading hv (M.isFrame hbd hv)) η j).symm.trans
        ((congrArg _ (congrFun h0 j)).trans (map_zero _))
  obtain ⟨b, hb, hle⟩ := eventually_readings_le hdom hsup
  refine tendsto_sections_of_gluedMap_small hp hp' (fun j => M.isSmoothStripCoeff j)
    M.isOpen_domain.1 hinj hdom hzero T hT hrange hc hsup fun e he => ?_
  filter_upwards [hsolve, hle, hc.eventually (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2),
    hs.eventually (D.eventually_exists_termLp hp hp' M.radius
      (show (0 : ℝ) < e / (‖combineValue (M.cover.gluing hv hL') p‖ + 1) by positivity))]
    with a hsolve hle hcdom hterm
  have hz : (c a, (η a).1) ∈
      gluedDomain (M.cover.reading hv (M.isFrame hbd hv)) M.domain (fun _ => M.radius) :=
    mem_gluedDomain_of_bound hcdom hb hle
  obtain ⟨W, hW, hWv⟩ := hterm (η a).1 fun j w hw => D.norm_sectionValue_le hv hbd hp'
    (fun i x => (hle i x).trans (hb i).le) j hw
  have h0 : combineValue (M.cover.gluing hv hL') p (fun j =>
      TR.stripMap (M.lead j) (M.zero j)
        (readAt (M.cover.reading hv (M.isFrame hbd hv)) j (c a, (η a).1)) + W j) = 0 :=
    M.cover.combineValue_eq_zero_of_forall hv hL' hp'
      (e := fun i x => TR.jetExpr (M.lead i) (M.zero i) x
          (c a, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p (η a).1 i) x) +
        scalarEquiv.symm (D.chartTerm (s a) (η a).1 i x))
      (fun i => (Lp.coeFn_add _ _).trans (EventuallyEq.add
        ((M.isSmoothStripCoeff i).stripMap_ae hp hp' (hz.2 i)) (hWv i))) hsolve
  have hval : gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead M.zero
      (c a, (η a).1) = -combineValue (M.cover.gluing hv hL') p W :=
    eq_neg_of_add_eq_zero_left
      (((combineValue (M.cover.gluing hv hL') p).map_add _ W).symm.trans h0)
  refine (congrArg norm hval).trans_le ((norm_neg _).trans_le ?_)
  calc ‖combineValue (M.cover.gluing hv hL') p W‖
      ≤ ‖combineValue (M.cover.gluing hv hL') p‖ *
          (e / (‖combineValue (M.cover.gluing hv hL') p‖ + 1)) :=
        ((combineValue (M.cover.gluing hv hL') p).le_opNorm W).trans
          (mul_le_mul_of_nonneg_left hW (norm_nonneg _))
    _ ≤ e * 1 := by
        rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (combineValue (M.cover.gluing hv hL') p)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) he.le

end BorderedFloer.Strips.East.DoublePair

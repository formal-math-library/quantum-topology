/-
Zeros of the equation at two merging sheets are holomorphic in the discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoublePairTerm
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsRegular

/-!
# The equation in the discs of two merging sheets

Inside the two discs the equation of a family says that the sum and the difference of its
readings, with the cut off small terms, solve the Cauchy–Riemann equation weakly, so they are
holomorphic.  Where the cut-off is one the readings are themselves holomorphic up to the centre
and continue by conjugation, and elsewhere the corrected readings are holomorphic.

## Main results

* `BorderedFloer.Strips.East.holomorphic_of_affine_equation`: affine functions of a section.
* `BorderedFloer.Strips.East.DoublePair.differentiableOn_reading`: the readings on the inner disc.
* `BorderedFloer.Strips.East.DoublePair.differentiableAt_corrected`: the corrected readings.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.East

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- The coordinate of a point of the plane determines it. -/
theorem planePoint_edgeCoord (t₀ : ℝ) (x : ℝ × ℝ) : planePoint t₀ (edgeCoord t₀ x) = x := by
  rw [planePoint, ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply]

/-- Above the axis the point of a coordinate is in the open half disc. -/
theorem planePoint_mem_open {t₀ R : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) (hi : 0 < w.im) :
    planePoint t₀ w ∈ openMergeRegion t₀ R := by
  refine ⟨?_, by rw [planePoint, edgeCoord_eastPoint]; exact mem_ball_zero_iff.1 hw⟩
  simp [planePoint, hi]

/-- A solution of the Cauchy–Riemann equation is holomorphic in the coordinate. -/
theorem differentiableAt_comp_planePoint {t₀ : ℝ} {U : ℝ × ℝ → ℂ} {w : ℂ}
    (hU : DifferentiableAt ℝ U (planePoint t₀ w))
    (h : fderiv ℝ U (planePoint t₀ w) (0, 1) =
      Complex.I * fderiv ℝ U (planePoint t₀ w) (1, 0)) :
    DifferentiableAt ℂ (fun z => U (planePoint t₀ z)) w := by
  have he : HasFDerivAt (planePoint t₀) ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (Complex.I • ContinuousLinearMap.id ℝ ℂ)) w :=
    Complex.equivRealProdCLM.hasFDerivAt.comp w
      (((hasFDerivAt_id w).const_mul Complex.I).const_add (1 + t₀ * Complex.I))
  have hc : HasFDerivAt (fun z => U (planePoint t₀ z)) _ w := hU.hasFDerivAt.comp w he
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hc.differentiableAt, ?_⟩
  rw [hc.fderiv]
  show fderiv ℝ U (planePoint t₀ w) (Complex.equivRealProdCLM (Complex.I * Complex.I)) =
    Complex.I • fderiv ℝ U (planePoint t₀ w) (Complex.equivRealProdCLM (Complex.I * 1))
  rw [Complex.I_mul_I, mul_one, map_neg, map_neg,
    show Complex.equivRealProdCLM 1 = ((1 : ℝ), (0 : ℝ)) by simp,
    show Complex.equivRealProdCLM Complex.I = ((0 : ℝ), (1 : ℝ)) by simp, h, smul_eq_mul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Affine functions of a section.**  Where an affine function of a section solves the
Cauchy–Riemann equation weakly it is smooth and solves it. -/
theorem holomorphic_of_affine_equation (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hOs : O ⊆ strip) {A B : ℝ × ℝ → ℂ} (hA : ContDiffOn ℝ 1 A O)
    (hB : ContDiffOn ℝ 1 B O) (ξ : TR.StripSections 1 p)
    (h : ∀ᵐ x ∂volume.restrict O,
      A x * (scalarEquiv (CR.jet ξ x).2.1 + Complex.I * scalarEquiv (CR.jet ξ x).2.2) +
        (fderiv ℝ A x (1, 0) + Complex.I * fderiv ℝ A x (0, 1)) * scalarEquiv (CR.rep ξ x) +
        (fderiv ℝ B x (1, 0) + Complex.I * fderiv ℝ B x (0, 1)) = 0) :
    ContDiffOn ℝ ∞ (fun x => A x * scalarEquiv (CR.rep ξ x) + B x) O ∧ ∀ x ∈ O,
      fderiv ℝ (fun x => A x * scalarEquiv (CR.rep ξ x) + B x) x (0, 1) =
        Complex.I * fderiv ℝ (fun x => A x * scalarEquiv (CR.rep ξ x) + B x) x (1, 0) := by
  let Φ : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun z => A z.1 * scalarEquiv z.2 + B z.1
  have hΦ : ContDiffOn ℝ 1 Φ (O ×ˢ univ) :=
    ((hA.comp contDiffOn_fst fun z hz => hz.1).mul
      (scalarEquiv.contDiff.comp contDiff_snd).contDiffOn).add
        (hB.comp contDiffOn_fst fun z hz => hz.1)
  obtain ⟨hc, ⟨hs, ht⟩, hLp⟩ := hasWeakPartial_comp_section ξ hO hOs (hO.prod isOpen_univ) hΦ
    fun x hx => ⟨hx, mem_univ _⟩
  have hid : ∀ z : ℂ, wirtingerBar (id : ℂ → ℂ) z = 0 := fun z =>
    (wirtinger_of_differentiableAt differentiableAt_id).2
  have hstd : ∀ z w : ℂ, pulledStructure (id : ℂ → ℂ) z w = Complex.I * w := fun z =>
    pulledStructure_of_wirtingerBar_eq_zero (hid z)
  suffices hae : ∀ᵐ x ∂volume.restrict O,
      fderiv ℝ Φ (x, CR.rep ξ x) ((1, 0), (CR.jet ξ x).2.1) +
        deformedLead mulI (pulledStructure (id : ℂ → ℂ) (toC x))
          (fderiv ℝ Φ (x, CR.rep ξ x) ((0, 1), (CR.jet ξ x).2.2)) = 0 by
    obtain ⟨h1, h2⟩ := contDiffOn_of_deformed_equation (v := (id : ℂ → ℂ))
      (A := fun _ : ℝ × ℂ => mulI) hp hp' isOpen_univ contDiffOn_const
      (fun z _ w => by simp [← mul_assoc]) hO (fun x _ => contDiffAt_id)
      (fun x _ => .inr (.of_forall hid)) hc (fun x _ => mem_univ _)
      (fun K hK hKc => (hLp K hK hKc).1) (fun K hK hKc => (hLp K hK hKc).2) hs ht hae
    refine ⟨h1, fun x hx => ?_⟩
    have h3 := h2 x hx 1
    simpa [hstd, Complex.equivRealProdCLM_apply] using h3
  filter_upwards [h, ae_restrict_mem hO.measurableSet] with x hx hxO
  have hAd := ((hA x hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt one_ne_zero
  have hBd := ((hB x hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt one_ne_zero
  have hΦd : HasFDerivAt Φ _ (x, CR.rep ξ x) :=
    ((hAd.hasFDerivAt.comp (f := fun z : (ℝ × ℝ) × (Fin 1 → ℂ) => z.1) (x, CR.rep ξ x)
      hasFDerivAt_fst).mul (scalarEquiv.hasFDerivAt.comp (x, CR.rep ξ x) hasFDerivAt_snd)).add
      (hBd.hasFDerivAt.comp (f := fun z : (ℝ × ℝ) × (Fin 1 → ℂ) => z.1) (x, CR.rep ξ x)
        hasFDerivAt_fst)
  rw [deformedLead_of_standard _ (by simp [hstd]), hΦd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, smul_eq_mul,
    ContinuousLinearMap.id_apply, Function.comp_apply]
  linear_combination hx

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

namespace DoublePair

variable {D : DoublePair M t₀} {s : ℝ × ℝ} {η : Fin M.cover.size → TR.StripSections 1 p}

variable (D s η) in
/-- The equations of the charts of the two sheets in their discs. -/
def HasDiscEquations (b : P × M.data.Parameter) : Prop :=
  ∀ k, ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ D.radius),
    TR.jetExpr (M.lead (D.chart k)) (M.zero (D.chart k)) x (b, CR.jet (η (D.chart k)) x) +
      scalarEquiv.symm (D.sheetTerm s η k x) = 0

variable {b : P × M.data.Parameter} (hb : b ∈ M.domain) (h : D.HasDiscEquations s η b)
include hb h

/-- In scalars the equation of a sheet is that of Cauchy–Riemann with the term. -/
private theorem scalar_equation :
    ∀ k, ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ D.radius),
      scalarEquiv (CR.jet (η (D.chart k)) x).2.1 +
        Complex.I * scalarEquiv (CR.jet (η (D.chart k)) x).2.2 + D.sheetTerm s η k x = 0 := by
  intro k
  filter_upwards [h k, ae_restrict_mem (isOpen_openMergeRegion t₀ D.radius).measurableSet]
    with x hx hxO
  obtain ⟨el, ez⟩ := (D.spec k).lead_zero_eq hxO hb (CR.jet (η (D.chart k)) x).1
  have hj := congrArg scalarEquiv hx
  simp only [TR.jetExpr, el, ez, add_zero, map_add, map_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hj
  exact hj

/-- **The readings are holomorphic on the inner disc.** -/
theorem differentiableOn_reading (hp : 2 < p) (hp' : p ≠ ⊤) (k : Bool) :
    DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn) := by
  have hR : D.cut.rIn < D.radius := D.cut.rIn_lt_rOut.trans D.cut_lt
  have hd := D.spec k
  set O := openMergeRegion t₀ D.cut.rIn
  have hO : IsOpen O := isOpen_openMergeRegion t₀ D.cut.rIn
  have hsub : O ⊆ openMergeRegion t₀ D.radius := fun x hx => ⟨hx.1, hx.2.trans hR⟩
  have hOs : O ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hd.radius.2 (openMergeRegion_spec (hsub hx)).1
  have hgs : ContDiffOn ℝ 1 (fun x => D.holo k (edgeCoord t₀ x)) O := fun x hx =>
    (((hd.holomorphic.1.analyticAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (hx.2.trans hR)))).contDiffAt.restrict_scalars ℝ).comp x
        contDiff_edgeCoord.contDiffAt).contDiffWithinAt
  obtain ⟨h1, h2⟩ := holomorphic_of_affine_equation hp hp' hO hOs
    (A := fun _ => 1) contDiffOn_const hgs (η (D.chart k)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (scalar_equation hb h k),
        ae_restrict_mem hO.measurableSet] with x hx hxO
      have hflat : D.bump =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [hO.mem_nhds hxO] with y hy
        exact D.cut.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.2.le)
      have h0 : D.sheetTerm s η k x = 0 := by simp [sheetTerm, cutDerivative, hflat.fderiv_eq]
      have hg := equation_comp_edgeCoord (t₀ := t₀) (hd.holomorphic.1.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hxO.2.trans hR))))
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
        mul_zero, add_zero, zero_mul, one_mul]
      linear_combination hx - h0 + hg)
  have hmaps : MapsTo (planePoint t₀) (ball (0 : ℂ) D.cut.rIn ∩ {w | 0 ≤ w.im}) strip :=
    fun w hw => mem_strip_of_mem_mergeRegion hd.radius.2
      (planePoint_mem (R := D.radius) ⟨ball_subset_ball hR.le hw.1, hw.2⟩)
  refine differentiableOn_upperReflect isOpen_ball (fun z hz => by simpa using hz) ?_ ?_ ?_
  · exact (hd.holomorphic.1.continuousOn.mono fun w hw => ball_subset_ball hR.le hw.1).add
      (scalarEquiv.continuous.comp_continuousOn ((CR.continuousOn_rep _).comp
        (Complex.equivRealProdCLM.continuous.comp (continuous_eastPoint t₀)).continuousOn hmaps))
  · intro w hw
    have hx := planePoint_mem_open (t₀ := t₀) hw.1 hw.2
    refine ((differentiableAt_comp_planePoint
      ((h1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
        (h2 _ hx)).congr_of_eventuallyEq ?_).differentiableWithinAt
    refine Eventually.of_forall fun z => ?_
    simp only [one_mul, planePoint, edgeCoord_eastPoint, sectionValue]
    ring
  · intro w hw hi
    rw [Complex.add_im, hd.holomorphic.2 w (ball_subset_ball hR.le hw) hi, D.sectionValue_im hi,
      add_zero]

/-- **The corrected readings are holomorphic** away from the centre. -/
theorem differentiableAt_corrected (hp : 2 < p) (hp' : p ≠ ⊤) (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius) (hi : 0 < w.im) (hs₁ : |s.1| < ‖w‖ / 8)
    (hs₂ : |s.2| < ‖w‖ / 8) :
    DifferentiableAt ℂ (fun z => D.holo k z + D.sectionValue η k z + D.correction s η k z) w := by
  set O : Set (ℝ × ℝ) := openMergeRegion t₀ D.radius ∩
    {x | |s.1| < ‖edgeCoord t₀ x‖ / 8 ∧ |s.2| < ‖edgeCoord t₀ x‖ / 8}
  have hn : Continuous fun x => ‖edgeCoord t₀ x‖ / 8 :=
    ((contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm).div_const 8
  have hO : IsOpen O := (isOpen_openMergeRegion t₀ D.radius).inter
    ((isOpen_lt continuous_const hn).inter (isOpen_lt continuous_const hn))
  have hOs : O ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion (D.spec k).radius.2 (openMergeRegion_spec hx.1).1
  -- the small terms and the readings of the centre on the plane
  set m : ℂ → ℂ := sheetMixing s.1 s.2
  set k₁ : ℂ → ℂ := sheetCorrection (D.left + D.right - D.lower) D.left D.right s.1 s.2
  set k₂ : ℂ → ℂ := sheetCorrection D.lower D.right D.left s.1 s.2
  set c : ℂ := D.reading η true 0 - D.reading η false 0
  set G : ℝ × ℝ → ℂ := fun x => D.holo true (edgeCoord t₀ x) - D.holo false (edgeCoord t₀ x)
  set S : ℝ × ℝ → ℂ := fun x => D.holo true (edgeCoord t₀ x) + D.holo false (edgeCoord t₀ x)
  set A : ℝ × ℝ → ℂ := fun x => 1 + 2 * ((D.bump x : ℂ) * m (edgeCoord t₀ x))
  set B₁ : ℝ × ℝ → ℂ := fun x => (G x - c) * A x +
    ((D.bump x : ℂ) * k₁ (edgeCoord t₀ x) - (D.bump x : ℂ) * k₂ (edgeCoord t₀ x))
  set B₀ : ℝ × ℝ → ℂ := fun x => S x +
    ((D.bump x : ℂ) * k₁ (edgeCoord t₀ x) + (D.bump x : ℂ) * k₂ (edgeCoord t₀ x))
  set ζ₁ := η (D.chart true) - η (D.chart false) with hζ₁
  set ζ₀ := η (D.chart true) + η (D.chart false) with hζ₀
  have hedge : ContDiff ℝ 1 (edgeCoord t₀) := contDiff_edgeCoord
  have hk : ∀ κ a e, ∀ x ∈ O,
      DifferentiableAt ℂ (sheetCorrection κ a e s.1 s.2) (edgeCoord t₀ x) ∧
        DifferentiableAt ℂ (sheetMixing s.1 s.2) (edgeCoord t₀ x) :=
    fun κ a e x hx => differentiableAt_sheetCorrection hx.2.1 hx.2.2 κ a e
  have hholo : ∀ l, ∀ x ∈ O, DifferentiableAt ℂ (D.holo l) (edgeCoord t₀ x) := fun l x hx =>
    (D.spec l).holomorphic.1.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx.1.2))
  have hsm : ∀ {f : ℂ → ℂ}, (∀ x ∈ O, DifferentiableAt ℂ f (edgeCoord t₀ x)) →
      ContDiffOn ℝ 1 (fun x => f (edgeCoord t₀ x)) O := fun {f} hf => by
    intro x hx
    have hev : ∀ᶠ z in 𝓝 (edgeCoord t₀ x), DifferentiableAt ℂ f z := by
      have hmem : ∀ z, z ∈ (fun z => planePoint t₀ z) ⁻¹' O →
          DifferentiableAt ℂ f z := fun z hz => by
        have h' := hf _ hz
        simp only [planePoint, edgeCoord_eastPoint] at h'
        exact h'
      have hcont : Continuous fun z : ℂ => planePoint t₀ z :=
        Complex.equivRealProdCLM.continuous.comp (continuous_eastPoint t₀)
      exact mem_of_superset ((hO.preimage hcont).mem_nhds
        (by rw [mem_preimage, planePoint_edgeCoord]; exact hx)) hmem
    exact (((Complex.analyticAt_iff_eventually_differentiableAt.2 hev).contDiffAt.restrict_scalars
      ℝ).comp x hedge.contDiffAt).contDiffWithinAt
  have hφ : ContDiffOn ℝ 1 (fun x => (D.bump x : ℂ)) O :=
    (Complex.ofRealCLM.contDiff.comp (D.contDiff_bump.1.of_le (by simp))).contDiffOn
  have hkk : ∀ κ a e, ContDiffOn ℝ 1
      (fun x => (D.bump x : ℂ) * sheetCorrection κ a e s.1 s.2 (edgeCoord t₀ x)) O :=
    fun κ a e => hφ.mul (hsm fun x hx => (hk κ a e x hx).1)
  have hA : ContDiffOn ℝ 1 A O :=
    contDiffOn_const.add (contDiffOn_const.mul (hφ.mul (hsm fun x hx => (hk 0 0 0 x hx).2)))
  have hB₁ : ContDiffOn ℝ 1 B₁ O :=
    ((((hsm (hholo true)).sub (hsm (hholo false))).sub contDiffOn_const).mul hA).add
      ((hkk _ _ _).sub (hkk _ _ _))
  have hB₀ : ContDiffOn ℝ 1 B₀ O :=
    ((hsm (hholo true)).add (hsm (hholo false))).add ((hkk _ _ _).add (hkk _ _ _))
  -- their derivatives and the two equations
  have key : ∀ᵐ x ∂volume.restrict O,
      ((1 : ℂ) * (scalarEquiv (CR.jet ζ₀ x).2.1 + Complex.I * scalarEquiv (CR.jet ζ₀ x).2.2) +
          (fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℂ)) x (1, 0) +
            Complex.I * fderiv ℝ (fun _ : ℝ × ℝ => (1 : ℂ)) x (0, 1)) *
              scalarEquiv (CR.rep ζ₀ x) +
          (fderiv ℝ B₀ x (1, 0) + Complex.I * fderiv ℝ B₀ x (0, 1)) = 0) ∧
      A x * (scalarEquiv (CR.jet ζ₁ x).2.1 + Complex.I * scalarEquiv (CR.jet ζ₁ x).2.2) +
          (fderiv ℝ A x (1, 0) + Complex.I * fderiv ℝ A x (0, 1)) * scalarEquiv (CR.rep ζ₁ x) +
          (fderiv ℝ B₁ x (1, 0) + Complex.I * fderiv ℝ B₁ x (0, 1)) = 0 := by
    have hsub : O ⊆ openMergeRegion t₀ D.radius := inter_subset_left
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (scalar_equation hb h true),
      ae_restrict_of_ae_restrict_of_subset hsub (scalar_equation hb h false),
      ae_restrict_of_ae_restrict_of_subset hOs
        (Lp.coeFn_add (CR.jet (η (D.chart true))) (CR.jet (η (D.chart false)))),
      ae_restrict_of_ae_restrict_of_subset hOs
        (Lp.coeFn_sub (CR.jet (η (D.chart true))) (CR.jet (η (D.chart false)))),
      ae_restrict_mem hO.measurableSet] with x hxt hxf hadd hsub' hxO
    obtain ⟨hk₁, hm⟩ := hk (D.left + D.right - D.lower) D.left D.right x hxO
    obtain ⟨hk₂, -⟩ := hk D.lower D.right D.left x hxO
    have hφd : DifferentiableAt ℝ D.bump x := D.contDiff_bump.1.differentiable (by simp) x
    set dbar := fun F : ℝ × ℝ → ℂ => fderiv ℝ F x (1, 0) + Complex.I * fderiv ℝ F x (0, 1)
      with hdbar
    have hkd : ∀ {f : ℂ → ℂ}, DifferentiableAt ℂ f (edgeCoord t₀ x) →
        DifferentiableAt ℝ (fun y => (D.bump y : ℂ) * f (edgeCoord t₀ y)) x ∧
          dbar (fun y => (D.bump y : ℂ) * f (edgeCoord t₀ y)) =
            cutDerivative D.bump x * f (edgeCoord t₀ x) := fun {f} hf => by
      refine ⟨(Complex.ofRealCLM.differentiableAt.comp x hφd).mul
        ((hf.restrictScalars ℝ).comp x (hedge.differentiable one_ne_zero x)), ?_⟩
      simpa [dbar] using equation_cut_mul (F := fun _ => (1 : ℂ)) hφd hf (differentiableAt_const _)
    have hgd : ∀ l, DifferentiableAt ℝ (fun y => D.holo l (edgeCoord t₀ y)) x := fun l =>
      ((hholo l x hxO).restrictScalars ℝ).comp x (hedge.differentiable one_ne_zero x)
    have hg0 : ∀ l, dbar (fun y => D.holo l (edgeCoord t₀ y)) = 0 := fun l =>
      equation_comp_edgeCoord (hholo l x hxO)
    have hdA : dbar A = 2 * (cutDerivative D.bump x * m (edgeCoord t₀ x)) := by
      rw [← (hkd hm).2]
      have hA' : HasFDerivAt A _ x := ((hkd hm).1.hasFDerivAt.const_mul (2 : ℂ)).const_add (1 : ℂ)
      simp only [dbar, hA'.fderiv, smul_apply, smul_eq_mul]
      ring
    have hG : DifferentiableAt ℝ G x ∧ dbar G = 0 := by
      refine ⟨(hgd true).sub (hgd false), ?_⟩
      simp only [G, dbar, fderiv_fun_sub (hgd true) (hgd false), sub_apply]
      linear_combination hg0 true - hg0 false
    have hAd := ((hA x hxO).contDiffAt (hO.mem_nhds hxO)).differentiableAt one_ne_zero
    have hdB₁ : dbar B₁ = (G x - c) * dbar A + cutDerivative D.bump x *
        (k₁ (edgeCoord t₀ x) - k₂ (edgeCoord t₀ x)) := by
      have hB : HasFDerivAt B₁ _ x := ((hG.1.hasFDerivAt.sub_const c).mul hAd.hasFDerivAt).add
        ((hkd hk₁).1.hasFDerivAt.sub (hkd hk₂).1.hasFDerivAt)
      simp only [dbar, hB.fderiv, add_apply, sub_apply, smul_apply, smul_eq_mul]
      have hG2 := hG.2
      simp only [dbar] at hG2
      linear_combination A x * hG2 + (hkd hk₁).2 - (hkd hk₂).2
    have hdB₀ : dbar B₀ = cutDerivative D.bump x *
        (k₁ (edgeCoord t₀ x) + k₂ (edgeCoord t₀ x)) := by
      have hB : HasFDerivAt B₀ _ x := ((hgd true).hasFDerivAt.add (hgd false).hasFDerivAt).add
        ((hkd hk₁).1.hasFDerivAt.add (hkd hk₂).1.hasFDerivAt)
      simp only [dbar, hB.fderiv, add_apply]
      linear_combination hg0 true + hg0 false + (hkd hk₁).2 + (hkd hk₂).2
    have hne : A x ≠ 0 := fun h0 => by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [norm_one, norm_neg, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (D.contDiff_bump.2 x).1] at h1
      nlinarith [norm_sheetMixing_lt hxO.2.1 hxO.2.2, (D.contDiff_bump.2 x).1,
        (D.contDiff_bump.2 x).2, norm_nonneg (m (edgeCoord t₀ x))]
    have hxp : planePoint t₀ (edgeCoord t₀ x) = x := planePoint_edgeCoord t₀ x
    have him : 0 ≤ (edgeCoord t₀ x).im := edgeCoord_im_nonneg hxO.1.1.le
    have hΔ : D.readingDiff η (edgeCoord t₀ x) = G x + scalarEquiv (CR.rep ζ₁ x) - c := by
      simp only [readingDiff, reading, upperReflect_of_nonneg him, sectionValue, hxp, hζ₁, c, G,
        map_sub, Pi.sub_apply]
      ring
    simp only [sheetTerm, coupledShift, coupledGain, if_true, Bool.false_eq_true, if_false,
      hΔ] at hxt hxf
    have hsub1 : (CR.jet ζ₁ x) = CR.jet (η (D.chart true)) x - CR.jet (η (D.chart false)) x := by
      exact hsub'
    have hadd1 : (CR.jet ζ₀ x) = CR.jet (η (D.chart true)) x + CR.jet (η (D.chart false)) x := by
      exact hadd
    have hν' : 1 + (D.bump x : ℂ) * sheetMixing s.1 s.2 (edgeCoord t₀ x) * 2 ≠ 0 := by
      convert hne using 1
      simp only [A, m]
      ring
    field_simp at hxt hxf
    refine ⟨?_, ?_⟩
    · simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, add_zero, zero_mul,
        one_mul, hadd1, Prod.snd_add, Prod.fst_add, map_add]
      refine mul_left_cancel₀ hne ?_
      rw [mul_zero]
      linear_combination hxt + hxf + A x * hdB₀
    · simp only [hsub1, Prod.snd_sub, Prod.fst_sub, map_sub]
      linear_combination hxt - hxf + hdB₁ +
        (G x - c + scalarEquiv (CR.rep ζ₁ x)) * hdA
  obtain ⟨hs₀, he₀⟩ := holomorphic_of_affine_equation hp hp' hO hOs (A := fun _ => 1)
    contDiffOn_const hB₀ ζ₀ (key.mono fun x hx => hx.1)
  obtain ⟨hs₁', he₁⟩ := holomorphic_of_affine_equation hp hp' hO hOs hA hB₁ ζ₁
    (key.mono fun x hx => hx.2)
  have hx : planePoint t₀ w ∈ O :=
    ⟨planePoint_mem_open hw hi, by simp only [planePoint, edgeCoord_eastPoint]; exact hs₁,
      by simp only [planePoint, edgeCoord_eastPoint]; exact hs₂⟩
  have d₀ := differentiableAt_comp_planePoint
    ((hs₀.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) (he₀ _ hx)
  have d₁ := differentiableAt_comp_planePoint
    ((hs₁'.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)) (he₁ _ hx)
  have hev : ∀ᶠ z in 𝓝 w, 0 < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hi)
  cases k
  · refine (((d₀.sub d₁).sub_const c).div_const 2).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp only [A, B₀, B₁, S, G, bump, correction, readingDiff, reading,
      upperReflect_of_nonneg hz.le, sectionValue, planePoint, edgeCoord_eastPoint, hζ₀, hζ₁,
      map_add, map_sub, Pi.add_apply, Pi.sub_apply, Bool.false_eq_true, if_false, c, m, k₁, k₂]
    ring
  · refine (((d₀.add d₁).add_const c).div_const 2).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    simp only [A, B₀, B₁, S, G, bump, correction, readingDiff, reading,
      upperReflect_of_nonneg hz.le, sectionValue, planePoint, edgeCoord_eastPoint, hζ₀, hζ₁,
      map_add, map_sub, Pi.add_apply, Pi.sub_apply, if_true, c, m, k₁, k₂]
    ring

end DoublePair

end BorderedFloer.Strips.East

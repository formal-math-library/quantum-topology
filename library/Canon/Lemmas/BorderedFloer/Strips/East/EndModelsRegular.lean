/-
Zeros of the equation through a collision are holomorphic in the discs.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.InteriorRegularity
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakComposition

/-!
# The equation in the discs of a split level

The equation through a collision is that of the model with the correction terms of the discs
added to the terms of order zero.  Inside a disc nothing is deformed and the centre is
holomorphic, so the equation of a section says that its map, read in the chart at the puncture,
solves the Cauchy–Riemann equation weakly; so that map is holomorphic.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.term`, `BorderedFloer.Strips.East.LevelSplit.zero`: the
  terms of order zero.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.lead_zero_eq`: the coefficients in a disc.
* `BorderedFloer.Strips.East.LevelSplit.holomorphic_of_equation`: zeros are holomorphic there.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.East

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- A holomorphic function of the coordinate solves the Cauchy–Riemann equation. -/
theorem equation_comp_edgeCoord {t₀ : ℝ} {f : ℂ → ℂ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℂ f (edgeCoord t₀ x)) :
    fderiv ℝ (fun y => f (edgeCoord t₀ y)) x (1, 0) +
      Complex.I * fderiv ℝ (fun y => f (edgeCoord t₀ y)) x (0, 1) = 0 := by
  have hd : HasFDerivAt (fun y => f (edgeCoord t₀ y)) _ x :=
    hf.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_edgeCoord x)
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero]
  ring_nf
  simp

/-- The open part of a half disc. -/
def openMergeRegion (t₀ R : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 < 1 ∧ ‖edgeCoord t₀ x‖ < R}

/-- It is open. -/
theorem isOpen_openMergeRegion (t₀ R : ℝ) : IsOpen (openMergeRegion t₀ R) :=
  (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm continuous_const)

/-- It is in the half disc and the coordinate there has positive imaginary part. -/
theorem openMergeRegion_spec {t₀ R : ℝ} {x : ℝ × ℝ} (hx : x ∈ openMergeRegion t₀ R) :
    x ∈ mergeRegion t₀ R ∧ 0 < (edgeCoord t₀ x).im :=
  ⟨⟨hx.1.le, hx.2⟩, by simpa [edgeCoord] using hx.1⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}

/-- **The coefficients in a merge disc.**  Nothing is deformed and the centre is holomorphic. -/
theorem IsMergeDisc.lead_zero_eq {q : X} {i : Fin M.cover.size} {R θ a : ℝ} {g : ℂ → ℂ}
    (hd : IsMergeDisc M t₀ q i R θ a g) {x : ℝ × ℝ} (hx : x ∈ openMergeRegion t₀ R)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (w : Fin 1 → ℂ) :
    M.lead i x (b, w) = scalarEquiv.symm.toContinuousLinearMap.comp
        (mulI.comp scalarEquiv.toContinuousLinearMap) ∧
      M.zero i x (b, w) = 0 := by
  obtain ⟨hxm, him⟩ := openMergeRegion_spec hx
  have hne : ¬ Disjoint (M.cover.nbhd i) E :=
    not_disjoint_iff.2 ⟨q, hd.puncture.2.1, hd.puncture.1⟩
  have hpart : strip ∩ chartPart (M.cover.chart i) ∈ 𝓝 x :=
    mem_of_superset ((isOpen_openMergeRegion t₀ R).mem_nhds hx) fun y hy =>
      ⟨mem_strip_of_mem_mergeRegion hd.radius.2 (openMergeRegion_spec hy).1,
        (hd.part y (openMergeRegion_spec hy).1).1⟩
  have hstd : ∀ c ∈ M.params, standardLead (chartModel M.data M.disc M.scale i) c x =
      mulI := fun c hc => standardLead_of_holomorphic (hd.undeformed x hxm c hc)
  have h0 := hstd _ M.isOpen_params.2.2.2
  obtain ⟨e1, e2⟩ := extend_of_one
    (a := eastRaw (P := P) (chartModel M.data M.disc M.scale i))
    (b := fun y (z : (P × M.data.Parameter) × (Fin 1 → ℂ)) => scalarEquiv.symm
      (eastTerm (chartModel M.data M.disc M.scale i)
        (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
        (chartPart (M.cover.chart i)) z.1.2 y))
    (c₀ := M.base) (z := (b, w)) (hd.one x hxm).2.2 fun a => by
      simp [eastRaw, CurveModel.base, h0, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [CurveModel.lead, if_neg hne, eastLead, e1, eastRaw]
    simp only [hstd _ hb.2]
  · rw [CurveModel.zero, if_neg hne, eastZero, e2]
    refine (map_eq_zero_iff _ scalarEquiv.symm.injective).2 ?_
    rw [eastTerm]
    split_ifs with hA
    · rfl
    · refine mul_eq_zero_of_right _ ?_
      simp only [fderivWithin_of_mem_nhds hpart, hstd _ hb.2, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      set f : ℂ → ℂ := fun z => Complex.exp ((θ : ℂ) * Complex.I + g z) * upperPower a z
      have hf : DifferentiableAt ℂ f (edgeCoord t₀ x) :=
        ((differentiableAt_const _).add ((hd.holomorphic.1).differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx.2)))).cexp.mul
          (differentiableAt_upperPower _ him.le fun e => him.ne' (by simp [e]))
      have hev : (fun y => H.endChart (M.centre (chartPoint (M.cover.chart i) y))) =ᶠ[𝓝 x]
          fun y => f (edgeCoord t₀ y) := by
        filter_upwards [(isOpen_openMergeRegion t₀ R).mem_nhds hx] with y hy
        exact hd.value y (openMergeRegion_spec hy).1
      rw [hev.fderiv_eq]
      exact equation_comp_edgeCoord hf

namespace LevelSplit

variable (S : LevelSplit M t₀)

open scoped Classical in
/-- The term that the offsets `δ` add to the equation in the chart `i`. -/
def term (δ : Fin 2 → ℝ) (i : Fin M.cover.size) (x : ℝ × ℝ) : ℂ :=
  if h : ∃ q ∈ S.level, S.chart q = i then correctionTerm (S.exps h.choose) t₀ S.bump δ x else 0

/-- The terms of order zero with the offsets `δ`. -/
def zero (δ : Fin 2 → ℝ) (i : Fin M.cover.size) : TR.ZeroCoeff 1 (P × M.data.Parameter) :=
  fun x z => M.zero i x z + scalarEquiv.symm (S.term δ i x)

/-- Different punctures of the level have different charts. -/
theorem injOn_chart : InjOn S.chart S.level := fun _ hq _ hq' e =>
  M.cover.puncture_single (S.chart _) ⟨.inr hq.1, (S.isMergeDisc hq).puncture.2.1⟩
    ⟨.inr hq'.1, e ▸ (S.isMergeDisc hq').puncture.2.1⟩

/-- The term of a disc. -/
theorem term_of_mem {q : X} (hq : q ∈ S.level) (δ : Fin 2 → ℝ) (x : ℝ × ℝ) :
    S.term δ (S.chart q) x = correctionTerm (S.exps q) t₀ S.bump δ x := by
  classical
  have h : ∃ q' ∈ S.level, S.chart q' = S.chart q := ⟨q, hq, rfl⟩
  rw [term, dif_pos h, S.injOn_chart h.choose_spec.1 hq h.choose_spec.2]

/-- Without offsets there is no term. -/
theorem zero_zero (i : Fin M.cover.size) : S.zero 0 i = M.zero i := by
  classical
  funext x z
  rw [zero, term]
  split_ifs <;> simp [correctionTerm_zero]

/-- The term is carried by the rims. -/
theorem term_of_far (δ : Fin 2 → ℝ) (i : Fin M.cover.size) {x : ℝ × ℝ}
    (hx : S.cut.rOut < ‖edgeCoord t₀ x‖) : S.term δ i x = 0 := by
  classical
  rw [term]
  split_ifs
  · refine correctionTerm_of_eventuallyEq (c := 0) ?_
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.norm).mem_nhds hx] with y hy
    exact S.bump_spec.2.2 y (le_of_lt hy)
  · rfl

variable {q : X}

/-- **The coefficients in a disc.**  Nothing is deformed and the centre is holomorphic. -/
theorem lead_zero_eq (hq : q ∈ S.level) {x : ℝ × ℝ} (hx : x ∈ openMergeRegion t₀ S.radius)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) (w : Fin 1 → ℂ) :
    M.lead (S.chart q) x (b, w) = scalarEquiv.symm.toContinuousLinearMap.comp
        (mulI.comp scalarEquiv.toContinuousLinearMap) ∧
      M.zero (S.chart q) x (b, w) = 0 :=
  (S.isMergeDisc hq).lead_zero_eq hx hb w

/-- **The value in a disc** is smooth and solves the equation up to the term. -/
theorem equation_value (hq : q ∈ S.level) {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius)
    {x : ℝ × ℝ} (hx : x ∈ openMergeRegion t₀ S.radius) :
    ContDiffAt ℝ ∞ (S.value δ q) x ∧
      fderiv ℝ (S.value δ q) x (1, 0) + Complex.I * fderiv ℝ (S.value δ q) x (0, 1) =
        S.value δ q x * S.term δ (S.chart q) x := by
  have hd := S.isMergeDisc hq
  set f : ℂ → ℂ := fun z => Complex.exp ((S.angle q : ℂ) * Complex.I + S.holo q z)
  have hfd : DifferentiableOn ℂ f (ball 0 S.radius) :=
    ((differentiableOn_const _).add hd.holomorphic.1).cexp
  have hm : edgeCoord t₀ x ∈ ball (0 : ℂ) S.radius := mem_ball_zero_iff.2 hx.2
  have h1 : ContDiffAt ℝ ∞ (fun y => f (edgeCoord t₀ y)) x :=
    (((hfd.analyticAt (isOpen_ball.mem_nhds hm)).contDiffAt).restrict_scalars ℝ).comp x
      contDiff_edgeCoord.contDiffAt
  have he1 := equation_comp_edgeCoord (t₀ := t₀) (f := f)
    (hfd.differentiableAt (isOpen_ball.mem_nhds hm))
  obtain ⟨h2, he2⟩ := equation_mergedFactor (κ := S.exps q) S.innerRadius_spec.1 S.bump_spec.1
    S.bump_spec.2.1 hδ hx.1
  refine ⟨h1.mul h2, ?_⟩
  have hmul : HasFDerivAt (S.value δ q) _ x :=
    (h1.differentiableAt (by simp)).hasFDerivAt.mul (h2.differentiableAt (by simp)).hasFDerivAt
  rw [hmul.fderiv, S.term_of_mem hq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [value, show Complex.exp ((S.angle q : ℂ) * Complex.I + S.holo q (edgeCoord t₀ x)) =
    f (edgeCoord t₀ x) from rfl]
  linear_combination mergedFactor (S.exps q) t₀ S.innerRadius S.bump δ x * he1 +
    f (edgeCoord t₀ x) * he2

/-- **Zeros are holomorphic in the discs.**  Where the equation with offsets `δ` of a section
vanishes, the value times the exponential of the section is smooth and solves the Cauchy–Riemann
equation. -/
theorem holomorphic_of_equation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hq : q ∈ S.level) {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (ξ : TR.StripSections 1 p)
    (heq : ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ S.radius),
      TR.jetExpr (M.lead (S.chart q)) (S.zero δ (S.chart q)) x (b, CR.jet ξ x) = 0) :
    let U := fun x => S.value δ q x * Complex.exp (scalarEquiv (CR.rep ξ x))
    let O := openMergeRegion t₀ S.radius
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (Complex.I * w)) =
        Complex.I * fderiv ℝ U x (Complex.equivRealProdCLM w) := by
  intro U O
  have hd := S.isMergeDisc hq
  have hO : IsOpen O := isOpen_openMergeRegion t₀ S.radius
  have hOs : O ⊆ strip := fun x hx =>
    mem_strip_of_mem_mergeRegion hd.radius.2 (openMergeRegion_spec hx).1
  let Φ : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun z =>
    S.value δ q z.1 * Complex.exp (scalarEquiv z.2)
  have hΦ : ContDiffOn ℝ 1 Φ (O ×ˢ univ) := fun z hz =>
    ((((S.equation_value hq hδ hz.1).1.comp z contDiff_fst.contDiffAt).mul
      ((scalarEquiv.contDiff.comp contDiff_snd).contDiffAt.cexp)).of_le (by simp)).contDiffWithinAt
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
    exact ⟨h1, fun x hx w => by simpa [hstd] using h2 x hx w⟩
  filter_upwards [heq, ae_restrict_mem hO.measurableSet] with x hx hxO
  obtain ⟨hv, hve⟩ := S.equation_value hq hδ hxO
  obtain ⟨el, ez⟩ := S.lead_zero_eq hq hxO hb (CR.jet ξ x).1
  have hΦd : HasFDerivAt Φ _ (x, CR.rep ξ x) :=
    (((hv.differentiableAt (by simp)).hasFDerivAt (x := x)).comp
        (f := fun z : (ℝ × ℝ) × (Fin 1 → ℂ) => z.1) (x, CR.rep ξ x) hasFDerivAt_fst).mul
      ((scalarEquiv.hasFDerivAt.comp (x, CR.rep ξ x) hasFDerivAt_snd).cexp)
  have hj := congrArg scalarEquiv hx
  simp only [TR.jetExpr, zero, el, ez, zero_add, map_add, map_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      at hj
  rw [deformedLead_of_standard _ (by simp [hstd]), hΦd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
    smul_eq_mul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Function.comp_apply]
  linear_combination Complex.exp (scalarEquiv (CR.rep ξ x)) * hve +
    S.value δ q x * Complex.exp (scalarEquiv (CR.rep ξ x)) * hj

end LevelSplit

end BorderedFloer.Strips.East

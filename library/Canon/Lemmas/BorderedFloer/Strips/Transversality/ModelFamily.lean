/-
The coefficients of a model near a curve for an arbitrary path of endomorphisms.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Model
import Canon.Lemmas.BorderedFloer.Strips.Transversality.GluedContinuity

/-!
# The model in the path of structures

The coefficients of a model near a curve are affine in the path of structures once the reference
path of the cut-off is kept, so they make sense for every path of endomorphisms.  For smooth
families of paths they are smooth coefficients, for continuous families continuous families of
coefficients, with the terms of order zero fixed far up and down.

## Main definitions

* `BorderedFloer.Strips.CurveModel.pathLead`, `BorderedFloer.Strips.CurveModel.pathZero`: the
  coefficients.

## Main results

* `BorderedFloer.Strips.CurveModel.lead_eq_pathLead`: they extend those of the model.
* `BorderedFloer.Strips.CurveModel.isSmoothStripCoeff_family`: smooth families.
* `BorderedFloer.Strips.CurveModel.isContinuousStripFamily_path`: continuous families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

/-- Smooth coefficients composed with a smooth change of their parameters are smooth
coefficients. -/
theorem isSmoothStripCoeff_comp {d : ℕ} {Q Q' : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {U : Set Q} {ρ R : ℝ} {a : TR.LeadCoeff d Q}
    {b : TR.ZeroCoeff d Q} (h : TR.IsSmoothStripCoeff U ρ R a b) {φ : Q' → Q}
    (hφ : ContDiff ℝ ∞ φ) {U' : Set Q'} (hU' : IsOpen U') (hm : MapsTo φ U' U) :
    TR.IsSmoothStripCoeff U' ρ R (fun x z => a x (φ z.1, z.2)) fun x z => b x (φ z.1, z.2) := by
  have hσ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × Q' × (Fin d → ℂ) => (q.1, (φ q.2.1, q.2.2)) :=
    contDiff_fst.prodMk ((hφ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hσm : MapsTo (fun q : (ℝ × ℝ) × Q' × (Fin d → ℂ) => (q.1, (φ q.2.1, q.2.2)))
      (strip ×ˢ U' ×ˢ ball 0 ρ) (strip ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, hm hq.2.1, hq.2.2⟩
  exact ⟨hU', h.radius_pos, h.contDiffOn_lead.comp hσ.contDiffOn hσm,
    h.contDiffOn_zero.comp hσ.contDiffOn hσm,
    fun s hs t ht z hz => h.static_pos s hs t ht (φ z.1, z.2) ⟨hm hz.1, hz.2⟩,
    fun s hs t ht z hz => h.static_neg s hs t ht (φ z.1, z.2) ⟨hm hz.1, hz.2⟩,
    fun x hx hR c hc => h.end_zero x hx hR (φ c) (hm hc)⟩

/-- A function continuous in a parameter and a point of a compact set is uniformly continuous in
the parameter. -/
private theorem eventually_forall_norm_sub_le {ι Z E : Type*} [TopologicalSpace ι]
    [TopologicalSpace Z] [NormedAddCommGroup E] {C : Set Z} (hC : IsCompact C) {f : ι → Z → E}
    (hf : ContinuousOn (fun a : ι × Z => f a.1 a.2) (univ ×ˢ C)) (L : ι) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L' in 𝓝 L, ∀ z ∈ C, ‖f L' z - f L z‖ ≤ ε := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hc : Continuous fun a : ι × C => f a.1 a.2 :=
    hf.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun a => ⟨mem_univ _, a.2.2⟩
  have hev : ∀ z ∈ (univ : Set C), ∀ᶠ a : ι × C in 𝓝 (L, z), ‖f a.1 a.2 - f L a.2‖ < ε :=
    fun z _ => by
      have h : Continuous fun a : ι × C => ‖f a.1 a.2 - f L a.2‖ :=
        (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
      exact h.continuousAt.eventually (gt_mem_nhds (show ‖f L z - f L z‖ < ε by simpa using hε))
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun L' (z : C) => ‖f L' z - f L z‖ < ε) hev] with L' hL' z hz
  exact (hL' ⟨z, hz⟩ (mem_univ _)).le

/-- A vector less itself is short. -/
private theorem norm_sub_self_le {G : Type*} [NormedAddCommGroup G] (w : G) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖w - w‖ ≤ ε := by
  rw [sub_self, norm_zero]; exact hε

/-- A linear map less itself is short. -/
private theorem norm_clm_sub_self_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖T - T‖ ≤ ε := by
  rw [sub_self, norm_zero]; exact hε

/-- Composition on both sides is affine in the middle map. -/
private theorem clm_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L M a b : E →L[ℝ] E) (t : ℝ) :
    L.comp ((a + t • (b - a)).comp M) =
      L.comp (a.comp M) + t • (L.comp (b.comp M) - L.comp (a.comp M)) := by
  ext v
  simp

/-- The derivative in the second variable of a function smooth in two. -/
private theorem hasFDerivAt_section {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set (ℝ × ℝ)} {O : Set Y} (hO : IsOpen O)
    {f : ℝ × ℝ → Y → E} (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Y => f q.1 q.2) (S ×ˢ O))
    {x : ℝ × ℝ} (hx : x ∈ S) {y : Y} (hy : y ∈ O) :
    HasFDerivAt (f x) ((fderivWithin ℝ (fun q : (ℝ × ℝ) × Y => f q.1 q.2) (S ×ˢ O) (x, y)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Y)) y :=
  (((hf (x, y) ⟨hx, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp y
    (hasFDerivAt_prodMk_right x y).hasFDerivWithinAt
    fun w (hw : w ∈ O) => (⟨hx, hw⟩ : (x, w) ∈ S ×ˢ O)).hasFDerivAt (hO.mem_nhds hy)

/-- A smooth function of the values of a continuous family read through a smooth map is
continuous with its derivative in the second variable. -/
private theorem continuousOn_read_jet {ι : Type*} [TopologicalSpace ι] {Y E₁ E₂ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {T O : Set Y} (hO : IsOpen O) {v : ι → ℝ × ℝ → Y → E₁}
    (hv : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => v a.1 a.2.1 a.2.2) (univ ×ˢ S ×ˢ T))
    (hdv : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => fderiv ℝ (v a.1 a.2.1) a.2.2)
      (univ ×ˢ S ×ˢ T))
    (hd : ∀ i, ∀ x ∈ S, ∀ y ∈ T, DifferentiableAt ℝ (v i x) y) {φ : ℝ × ℝ → Y → Y}
    (hφ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Y => φ q.1 q.2) (S ×ˢ O))
    (hm : ∀ x ∈ S, ∀ y ∈ O, φ x y ∈ T) {G : ℝ × ℝ → E₁ × Y → E₂}
    (hG : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × E₁ × Y => G q.1 q.2) (S ×ˢ univ ×ˢ O)) :
    (∀ i, ∀ x ∈ S, ∀ y ∈ O, DifferentiableAt ℝ (fun y => G x (v i x (φ x y), y)) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => G a.2.1 (v a.1 a.2.1 (φ a.2.1 a.2.2), a.2.2))
        (univ ×ˢ S ×ˢ O) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × Y =>
          fderiv ℝ (fun y => G a.2.1 (v a.1 a.2.1 (φ a.2.1 y), y)) a.2.2)
        (univ ×ˢ S ×ˢ O) := by
  have hD : ∀ i, ∀ x ∈ S, ∀ y ∈ O, HasFDerivAt (fun y => G x (v i x (φ x y), y))
      (((fderivWithin ℝ (fun q : (ℝ × ℝ) × E₁ × Y => G q.1 q.2) (S ×ˢ univ ×ˢ O)
          (x, (v i x (φ x y), y))).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (E₁ × Y))).comp
        (((fderiv ℝ (v i x) (φ x y)).comp
          ((fderivWithin ℝ (fun q : (ℝ × ℝ) × Y => φ q.1 q.2) (S ×ˢ O) (x, y)).comp
            (ContinuousLinearMap.inr ℝ (ℝ × ℝ) Y))).prod (ContinuousLinearMap.id ℝ Y))) y :=
    fun i x hx y hy => (hasFDerivAt_section (f := G) (isOpen_univ.prod hO) hG hx
      (show (v i x (φ x y), y) ∈ univ ×ˢ O from ⟨mem_univ _, hy⟩)).comp
        (f := fun y => (v i x (φ x y), y)) y (((hd i x hx _ (hm x hx y hy)).hasFDerivAt.comp y
          (hasFDerivAt_section hO hφ hx hy)).prodMk (hasFDerivAt_id y))
  have hσ : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y => (a.1, (a.2.1, φ a.2.1 a.2.2)))
      (univ ×ˢ S ×ˢ O) :=
    continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk
      (hφ.continuousOn.comp continuousOn_snd fun a ha => ha.2))
  have hσm : MapsTo (fun a : ι × (ℝ × ℝ) × Y => (a.1, (a.2.1, φ a.2.1 a.2.2)))
      (univ ×ˢ S ×ˢ O) (univ ×ˢ S ×ˢ T) :=
    fun a ha => ⟨mem_univ _, ha.2.1, hm _ ha.2.1 _ ha.2.2⟩
  have hτ : ContinuousOn (fun a : ι × (ℝ × ℝ) × Y =>
      (a.2.1, (v a.1 a.2.1 (φ a.2.1 a.2.2), a.2.2))) (univ ×ˢ S ×ˢ O) :=
    (continuous_fst.comp continuous_snd).continuousOn.prodMk
      ((hv.comp hσ hσm).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  have hτm : MapsTo (fun a : ι × (ℝ × ℝ) × Y => (a.2.1, (v a.1 a.2.1 (φ a.2.1 a.2.2), a.2.2)))
      (univ ×ˢ S ×ˢ O) (S ×ˢ univ ×ˢ O) := fun a ha => ⟨ha.2.1, mem_univ _, ha.2.2⟩
  refine ⟨fun i x hx y hy => (hD i x hx y hy).differentiableAt, hG.continuousOn.comp hτ hτm,
    ContinuousOn.congr ?_ fun a ha => (hD a.1 _ ha.2.1 _ ha.2.2).fderiv⟩
  exact (((hG.continuousOn_fderivWithin (hS.prod ((isOpen_univ.prod hO).uniqueDiffOn))
    (by simp)).comp hτ hτm).clm_comp continuousOn_const).clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        (((hdv.comp hσ hσm).clm_comp ((((hφ.continuousOn_fderivWithin (hS.prod hO.uniqueDiffOn)
          (by simp)).comp continuousOn_snd fun a ha => ha.2)).clm_comp continuousOn_const)).prodMk
            continuousOn_const))

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {P B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

namespace FlatChartData

variable {c : OpenPartialHomeomorph H.Surface ℂ} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R)
include h

/-- Far up and down the term of order zero in fibre coordinates does not see the coefficient. -/
theorem pullZero_eq_of_static {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hR : R < |x.2|) {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (j j' : TR.LeadCoeff 1 Q) {z z' : Q × (Fin 1 → ℂ)}
    (hz : z.2 ∈ ball 0 ρ) (hzz : z'.2 = z.2) :
    pullZero (strip ∩ W) (fibreChart E A) j x z =
      pullZero (strip ∩ W) (fibreChart E A) j' x z' := by
  obtain ⟨a, hax⟩ : ∃ a, ∀ᶠ w in 𝓝[strip ∩ W] x, A w = a := by
    rcases lt_abs.1 hR with hx' | hx'
    · obtain ⟨a, -, ha⟩ := h.static_top
      refine ⟨a, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hx')] with w hw hw' using ha w hw hw'
    · obtain ⟨a, -, ha⟩ := h.static_bot
      refine ⟨a, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds (show x.2 < -R by linarith))]
        with w hw hw' using ha w hw hw'
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  set g : ℝ → (Fin 1 → ℂ) := fun s => scalarEquiv.symm (E a (frame s * scalarEquiv z.2))
  have hg : DifferentiableAt ℝ g x.1 := by
    have hd := (hE _ (fibreChart_mem hK hA hx hz)).2.1
    rw [hax.self_of_nhdsWithin hx] at hd
    exact scalarEquiv.symm.differentiableAt.comp x.1 (hd.comp x.1
      (((contDiff_frame.differentiable (by simp)) x.1).mul_const _))
  have hev : (fun w => fibreChart E A w z.2) =ᶠ[𝓝[strip ∩ W] x] g ∘ Prod.fst :=
    hax.mono fun u hu => by simp [fibreChart, g, hu]
  have h0 : fderivWithin ℝ (fun w => fibreChart E A w z.2) (strip ∩ W) x (0, 1) = 0 := by
    rw [hev.fderivWithin_eq_of_mem hx,
      (hg.hasFDerivAt.comp x hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin
        (h.uniqueDiffOn x hx)]
    simp
  simp only [pullZero, hzz, h0, map_zero]

/-- **Continuity in the path.**  For a continuous family of smooth paths the coefficients in fibre
coordinates are differentiable in the parameter and the value and continuous with these
derivatives. -/
theorem continuousOn_pulled {ι : Type*} [TopologicalSpace ι]
    {K : ι → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hK : Continuous K)
    (hsm : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (K i) x₀) (PathSpace.chartDomain ℂ x₀)) :
    ((∀ i, ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ ball 0 ρ, DifferentiableAt ℝ
        (pullLead (fibreChart E A) (deformedCoeff c (K i) F) x) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        pullLead (fibreChart E A) (deformedCoeff c (K a.1) F) a.2.1 a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        fderiv ℝ (pullLead (fibreChart E A) (deformedCoeff c (K a.1) F) a.2.1) a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ)) ∧
    (∀ i, ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ ball 0 ρ, DifferentiableAt ℝ
        (pullZero (strip ∩ W) (fibreChart E A) (deformedCoeff c (K i) F) x) y) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        pullZero (strip ∩ W) (fibreChart E A) (deformedCoeff c (K a.1) F) a.2.1 a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) ∧
      ContinuousOn (fun a : ι × (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
        fderiv ℝ (pullZero (strip ∩ W) (fibreChart E A) (deformedCoeff c (K a.1) F) a.2.1) a.2.2)
        (univ ×ˢ (strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) := by
  obtain ⟨hPs, hP⟩ := h.fibre_facts
  have hinv : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      (fderiv ℝ (fibreChart E A x) v).IsInvertible := fun x hx v hv => (hP x hx v hv).1
  have hS := h.uniqueDiffOn
  obtain ⟨hv, hdv⟩ := continuousOn_deformedCoeff_jet h.mem_maximalAtlas hK hsm h.smooth_model
    (W := strip ∩ W) h.isOpen_param.2.1 h.smooth_structure h.re_mem
  have hd : ∀ i, ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ (scalarEquiv ⁻¹' c.target),
      DifferentiableAt ℝ (deformedCoeff c (K i) F x) y := fun i x hx y hy => by
    have hc := (contDiffOn_deformedCoeff (E := ℝ) (P := fun _ => K i) (U₀ := univ)
      h.mem_maximalAtlas
      (fun x₀ => (hsm i x₀).comp contDiffOn_snd fun _ ha => ha.2) h.smooth_model
      (W := strip ∩ W) h.smooth_structure h.re_mem).comp
      (contDiff_fst.prodMk (((contDiff_const (c := (0 : ℝ))).prodMk
        (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))).contDiffOn
      (s := (strip ∩ W) ×ˢ (U₁ ×ˢ (scalarEquiv ⁻¹' c.target)))
      fun q hq => ⟨hq.1, ⟨mem_univ _, hq.2.1⟩, hq.2.2⟩
    exact (hasFDerivAt_section (f := deformedCoeff c (K i) F)
      (h.isOpen_param.2.1.prod (c.open_target.preimage scalarEquiv.continuous)) hc hx
        hy).differentiableAt
  have hφ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × B × (Fin 1 → ℂ) =>
      (q.2.1, fibreChart E A q.1 q.2.2)) ((strip ∩ W) ×ˢ U₁ ×ˢ ball 0 ρ) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (hPs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        fun q hq => ⟨hq.1, hq.2.2⟩)
  have hm : ∀ x ∈ strip ∩ W, ∀ y ∈ U₁ ×ˢ ball (0 : Fin 1 → ℂ) ρ,
      (y.1, fibreChart E A x y.2) ∈ U₁ ×ˢ (scalarEquiv ⁻¹' c.target) :=
    fun x hx y hy => ⟨hy.1, (hP x hx y.2 hy.2).2⟩
  set T := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)
  have hσ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × T × B × (Fin 1 → ℂ) => (q.1, (q.2.1, q.2.2.2)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have hσm : MapsTo (fun q : (ℝ × ℝ) × T × B × (Fin 1 → ℂ) => (q.1, (q.2.1, q.2.2.2)))
      ((strip ∩ W) ×ˢ univ ×ˢ U₁ ×ˢ ball 0 ρ) ((strip ∩ W) ×ˢ univ ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, mem_univ _, hq.2.2.2⟩
  have hj : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × T × (Fin 1 → ℂ) => q.2.1)
      ((strip ∩ W) ×ˢ univ ×ˢ univ) := (contDiff_fst.comp contDiff_snd).contDiffOn
  have hO : IsOpen (U₁ ×ˢ ball (0 : Fin 1 → ℂ) ρ) := h.isOpen_param.2.1.prod isOpen_ball
  exact ⟨continuousOn_read_jet (v := fun i x y => deformedCoeff c (K i) F x y) hS hO hv hdv hd
      (φ := fun x y => (y.1, fibreChart E A x y.2)) hφ hm
      (G := fun x q => pullLead (fibreChart E A) (fun _ z => z.1) x (q.1, q.2.2))
      ((contDiffOn_pullLead (Q := T) hS isOpen_ball hPs hinv (j := fun _ z => z.1)
        (U := univ) (T := univ) (fun _ _ _ _ => mem_univ _) hj).comp hσ.contDiffOn hσm),
    continuousOn_read_jet (v := fun i x y => deformedCoeff c (K i) F x y) hS hO hv hdv hd
      (φ := fun x y => (y.1, fibreChart E A x y.2)) hφ hm
      (G := fun x q => pullZero (strip ∩ W) (fibreChart E A) (fun _ z => z.1) x (q.1, q.2.2))
      ((contDiffOn_pullZero (Q := T) hS isOpen_ball hPs hinv (j := fun _ z => z.1)
        (U := univ) (T := univ) (fun _ _ _ _ => mem_univ _) hj).comp hσ.contDiffOn hσm)⟩

end FlatChartData

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

namespace CurveModel

variable {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

open scoped Classical in
/-- The leading coefficient of a chart for the path `K`, cut off about the path of the model. -/
def pathLead (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (i : Fin M.cover.size) :
    TR.LeadCoeff 1 M.data.Parameter := fun x z =>
  if Disjoint (M.cover.nbhd i) E then
    chartLead (M.cover.readingChart i) (fun L => L) (chartModel M.data M.disc M.scale i)
      (M.expMap i) (M.map i) (M.cutoff i) (J p₀, 0) x ((K, z.1), z.2)
  else eastLead (chartModel M.data M.disc M.scale i) (M.cutoff i) M.base x ((p₀, z.1), z.2)

open scoped Classical in
/-- The term of order zero of a chart for the path `K`. -/
def pathZero (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (i : Fin M.cover.size) :
    TR.ZeroCoeff 1 M.data.Parameter := fun x z =>
  if Disjoint (M.cover.nbhd i) E then
    chartZero (M.cover.readingChart i) (fun L => L) (chartModel M.data M.disc M.scale i)
      (M.expMap i) (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i) x ((K, z.1), z.2)
  else eastZero (chartModel M.data M.disc M.scale i)
    (fun x => H.endChart (M.centre (chartPoint (M.cover.chart i) x)))
    (chartPart (M.cover.chart i)) (M.cutoff i) x ((p₀, z.1), z.2)

/-- The leading coefficient of the model is that of the path of the family. -/
theorem lead_eq_pathLead (i : Fin M.cover.size) :
    M.lead i = fun x z => M.pathLead (J z.1.1) i x (z.1.2, z.2) := by
  unfold lead pathLead
  split_ifs <;> rfl

/-- So is the term of order zero. -/
theorem zero_eq_pathZero (i : Fin M.cover.size) :
    M.zero i = fun x z => M.pathZero (J z.1.1) i x (z.1.2, z.2) := by
  unfold zero pathZero
  split_ifs <;> rfl

/-- **Smooth families of paths give smooth coefficients.** -/
theorem isSmoothStripCoeff_family {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Jt : Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U : Set Q} (hU : IsOpen U) {e₀ : Q}
    (he₀ : e₀ ∈ U) (hsm : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : Q × (ℝ × ℂ) => coefficients (Jt q.1) x₀ q.2) (U ×ˢ PathSpace.chartDomain ℂ x₀))
    (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff (U ×ˢ M.params) M.radius (M.height + 1)
      (fun x z => M.pathLead (Jt z.1.1) i x (z.1.2, z.2))
      fun x z => M.pathZero (Jt z.1.1) i x (z.1.2, z.2) := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · have hd := M.flat_data i hi
    set J' : ℝ × Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface :=
      fun q s a => J p₀ s a + q.1 • (Jt q.2 s a - J p₀ s a) with hJ'
    have h0 : J' (0, e₀) = J p₀ := funext fun s => funext fun a => by simp [J']
    have h1 : ∀ e, J' (1, e) = Jt e := fun e => funext fun s => funext fun a => by simp [J']
    have hc : ∀ (q : ℝ × Q) (x₀ : H.Surface) (p : ℝ × ℂ), coefficients (J' q) x₀ p =
        coefficients (J p₀) x₀ p + q.1 • (coefficients (Jt q.2) x₀ p - coefficients (J p₀) x₀ p) :=
      fun q x₀ p => clm_comp_affine (E := ℂ) _ _ _ _ _
    have hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (coefficients (J p₀) x₀) (PathSpace.chartDomain ℂ x₀) :=
      fun x₀ => (hd.smooth_family x₀).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun p hp => ⟨M.isOpen_params.2.1, hp⟩
    have hd' : FlatChartData H (M.cover.readingChart i) V J' (univ ×ˢ U)
        (chartModel M.data M.disc M.scale i) M.params ((0, e₀), 0) (M.expMap i) M.radius
        (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i) M.height :=
      ⟨hd.flat, hd.oriented, fun x₀ => by
        simp only [hc]
        have hJs : ContDiffOn ℝ ∞ (fun a : (ℝ × Q) × (ℝ × ℂ) => coefficients (J p₀) x₀ a.2)
            ((univ ×ˢ U) ×ˢ PathSpace.chartDomain ℂ x₀) :=
          (hJ₀ x₀).comp contDiffOn_snd fun a ha => ha.2
        exact hJs.add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
          (((hsm x₀).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
            fun a ha => ⟨ha.1.2, ha.2⟩).sub hJs)),
        by rw [h0]; exact hd.split,
        ⟨isOpen_univ.prod hU, hd.isOpen_param.2.1, ⟨mem_univ _, he₀⟩, hd.isOpen_param.2.2.2⟩,
        hd.smooth_model, hd.smooth_structure, hd.re_mem, hd.holomorphic, hd.radius_pos,
        hd.isOpen_part, hd.smooth_map, hd.exponential, hd.cutoff, hd.cutoff_static,
        hd.static_top, hd.static_bot, hd.model_static⟩
    have hkey := isSmoothStripCoeff_comp hd'.isSmoothStripCoeff
      (φ := fun z : Q × M.data.Parameter => (((1 : ℝ), z.1), z.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd) (hU.prod hd.isOpen_param.2.1)
      fun z hz => ⟨⟨mem_univ _, hz.1⟩, hz.2⟩
    convert hkey using 1
    · funext x z
      simp only [pathLead, if_pos hi, chartLead, extendLead, pullLead, equationLead, h0, h1]
    · funext x z
      simp only [pathZero, if_pos hi, chartZero, extendZero, pullZero, equationLead, h1]
  · have hd := isSmoothStripCoeff_comp (M.isSmoothStripCoeff i)
      (φ := fun z : Q × M.data.Parameter => (p₀, z.2)) (contDiff_const.prodMk contDiff_snd)
      (hU.prod M.isOpen_params.2.2.1) fun z hz => ⟨M.isOpen_params.2.1, hz.2⟩
    simpa only [lead, zero, pathLead, pathZero, if_neg hi] using hd

/-- **A smooth path gives smooth coefficients.** -/
theorem isSmoothStripCoeff_path {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : ∀ x₀, ContDiffOn ℝ ∞ (coefficients K x₀) (PathSpace.chartDomain ℂ x₀))
    (i : Fin M.cover.size) :
    TR.IsSmoothStripCoeff M.params M.radius (M.height + 1) (M.pathLead K i) (M.pathZero K i) :=
  isSmoothStripCoeff_comp
    (M.isSmoothStripCoeff_family (Jt := fun _ : ℝ => K) isOpen_univ (mem_univ (0 : ℝ))
      (fun x₀ => (hK x₀).comp contDiffOn_snd fun _ h => h.2) i)
    (φ := fun b : M.data.Parameter => ((0 : ℝ), b)) (contDiff_const.prodMk contDiff_id)
    M.isOpen_params.2.2.1 fun _ hb => ⟨mem_univ _, hb⟩

/-- The data of a chart off east infinity along the reading of the centre. -/
theorem flatData {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) :
    FlatChartData H (M.cover.readingChart i) V J U₀ (chartModel M.data M.disc M.scale i) M.params
      (p₀, 0) (M.expMap i) M.radius (M.map i) (chartPart (M.cover.chart i)) (M.cutoff i) M.height :=
  M.flat_data i hi

/-- The coefficients of two paths differ by the cut-off times those in fibre coordinates. -/
theorem pathLead_sub {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E)
    (K K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (x : ℝ × ℝ)
    (y : M.data.Parameter × (Fin 1 → ℂ)) :
    (M.pathLead K' i x y - M.pathLead K i x y =
      M.cutoff i x • (pullLead (fibreChart (M.expMap i) (M.map i))
          (deformedCoeff (M.cover.readingChart i) K' (chartModel M.data M.disc M.scale i)) x y -
        pullLead (fibreChart (M.expMap i) (M.map i))
          (deformedCoeff (M.cover.readingChart i) K (chartModel M.data M.disc M.scale i)) x y)) ∧
    M.pathZero K' i x y - M.pathZero K i x y =
      M.cutoff i x • (pullZero (strip ∩ chartPart (M.cover.chart i))
          (fibreChart (M.expMap i) (M.map i))
          (deformedCoeff (M.cover.readingChart i) K' (chartModel M.data M.disc M.scale i)) x y -
        pullZero (strip ∩ chartPart (M.cover.chart i)) (fibreChart (M.expMap i) (M.map i))
          (deformedCoeff (M.cover.readingChart i) K (chartModel M.data M.disc M.scale i)) x y) := by
  simp only [pathLead, pathZero, if_pos hi, chartLead, chartZero, extendLead, extendZero,
    pullLead, pullZero, equationLead]
  constructor <;> module

variable {𝒥 : Type*} [TopologicalSpace 𝒥] {K : 𝒥 → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  (hKc : Continuous K)
  (hKs : ∀ J x₀, ContDiffOn ℝ ∞ (coefficients (K J) x₀) (PathSpace.chartDomain ℂ x₀))
include hKc hKs

omit [TopologicalSpace 𝒥] hKc in
/-- Far up and down nothing changes with the height, in the value or the derivative. -/
private theorem pathCoeff_static (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ strip)
    {R : ℝ} (hR : R = M.height + 1) (hxR : |R| < |x.2|) :
    ∃ x', x' ∈ strip ∧ |x'.2| ≤ |R| ∧ ∀ J, ∀ y ∈ M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius,
      M.pathLead (K J) i x y = M.pathLead (K J) i x' y ∧
      M.pathZero (K J) i x y = M.pathZero (K J) i x' y ∧
      fderiv ℝ (M.pathLead (K J) i x) y = fderiv ℝ (M.pathLead (K J) i x') y ∧
      fderiv ℝ (M.pathZero (K J) i x) y = fderiv ℝ (M.pathZero (K J) i x') y := by
  subst hR
  set R := M.height + 1
  have hopen : IsOpen (M.params ×ˢ ball (0 : Fin 1 → ℂ) M.radius) :=
    M.isOpen_params.2.2.1.prod isOpen_ball
  rcases lt_abs.1 hxR with h | h
  all_goals
    refine ⟨(x.1, if 0 < x.2 then R else -R), ⟨hx.1, trivial⟩, by split_ifs <;> simp, fun J => ?_⟩
  · rw [if_pos ((abs_nonneg R).trans_lt h)]
    have he := fun y hy => (M.isSmoothStripCoeff_path (hKs J) i).static_pos x.1 hx.1 x.2
      ((le_abs_self R).trans h.le) y hy
    exact fun y hy => ⟨(he y hy).1, (he y hy).2,
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).1),
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).2)⟩
  · rw [if_neg (by linarith [abs_nonneg R])]
    have he := fun y hy => (M.isSmoothStripCoeff_path (hKs J) i).static_neg x.1 hx.1 x.2
      (by linarith [le_abs_self R]) y hy
    exact fun y hy => ⟨(he y hy).1, (he y hy).2,
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).1),
      Filter.EventuallyEq.fderiv_eq
        (eventually_of_mem (hopen.mem_nhds hy) fun z hz => (he z hz).2)⟩

/-- The coefficients are uniformly continuous in the path on compact sets of parameters and
values. -/
private theorem eventually_pathCoeff (i : Fin M.cover.size) (hi : Disjoint (M.cover.nbhd i) E)
    (J : 𝒥) {C : Set (M.data.Parameter × (Fin 1 → ℂ))}
    (hC : C ⊆ M.params ×ˢ ball 0 M.radius) (hCc : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J' in 𝓝 J, ∀ x ∈ strip, ∀ y ∈ C,
      ‖M.pathLead (K J') i x y - M.pathLead (K J) i x y‖ ≤ ε ∧
      ‖M.pathZero (K J') i x y - M.pathZero (K J) i x y‖ ≤ ε ∧
      ‖fderiv ℝ (M.pathLead (K J') i x) y - fderiv ℝ (M.pathLead (K J) i x) y‖ ≤ ε ∧
      ‖fderiv ℝ (M.pathZero (K J') i x) y - fderiv ℝ (M.pathZero (K J) i x) y‖ ≤ ε := by
  have hd := M.flatData hi
  set R := M.height + 1
  set χ := M.cutoff i
  set X₀ : Set (ℝ × ℝ) := tsupport χ ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|)
  have hX₀ : IsCompact X₀ := (isCompact_Icc.prod isCompact_Icc).inter_left (isClosed_tsupport χ)
  have hX₀' : X₀ ⊆ strip ∩ chartPart (M.cover.chart i) := fun x hx =>
    ⟨⟨hx.2.1, trivial⟩, hd.cutoff.2.2 ⟨hx.1, ⟨hx.2.1, trivial⟩⟩⟩
  obtain ⟨⟨hL1, hL2, hL3⟩, hZ1, hZ2, hZ3⟩ := hd.continuousOn_pulled hKc hKs
  have hsub : (univ : Set 𝒥) ×ˢ (X₀ ×ˢ C) ⊆
      univ ×ˢ (strip ∩ chartPart (M.cover.chart i)) ×ˢ M.params ×ˢ ball 0 M.radius :=
    prod_mono Subset.rfl (prod_mono hX₀' hC)
  have hXC := hX₀.prod hCc
  set rL := fun J => pullLead (fibreChart (M.expMap i) (M.map i))
    (deformedCoeff (M.cover.readingChart i) (K J) (chartModel M.data M.disc M.scale i)) with hrL
  set rZ := fun J => pullZero (strip ∩ chartPart (M.cover.chart i))
    (fibreChart (M.expMap i) (M.map i))
    (deformedCoeff (M.cover.readingChart i) (K J) (chartModel M.data M.disc M.scale i)) with hrZ
  have e1 := eventually_forall_norm_sub_le hXC (f := fun J q => rL J q.1 q.2)
    (hL2.mono hsub) J hε
  have e2 := eventually_forall_norm_sub_le hXC (f := fun J q => rZ J q.1 q.2)
    (hZ2.mono hsub) J hε
  have e3 := eventually_forall_norm_sub_le hXC (f := fun J q => fderiv ℝ (rL J q.1) q.2)
    (hL3.mono hsub) J hε
  have e4 := eventually_forall_norm_sub_le hXC
    (f := fun J q => fderiv ℝ (rZ J q.1) q.2) (hZ3.mono hsub) J hε
  filter_upwards [e1, e2, e3, e4] with J' h1 h2 h3 h4 x₁ hx₁ y hy
  -- it suffices to look at bounded heights
  obtain ⟨x, hx, hbox, hsame⟩ : ∃ x, x ∈ strip ∧ |x.2| ≤ |R| ∧ ∀ J : 𝒥,
      M.pathLead (K J) i x₁ y = M.pathLead (K J) i x y ∧
      M.pathZero (K J) i x₁ y = M.pathZero (K J) i x y ∧
      fderiv ℝ (M.pathLead (K J) i x₁) y = fderiv ℝ (M.pathLead (K J) i x) y ∧
      fderiv ℝ (M.pathZero (K J) i x₁) y = fderiv ℝ (M.pathZero (K J) i x) y := by
    rcases le_or_gt |x₁.2| |R| with h | h
    · exact ⟨x₁, hx₁, h, fun J => ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨x', h5, h6, h7⟩ := M.pathCoeff_static hKs i hx₁ rfl h
      exact ⟨x', h5, h6, fun J => h7 J y (hC hy)⟩
  simp only [(hsame J').1, (hsame J').2.1, (hsame J').2.2.1, (hsame J').2.2.2, (hsame J).1,
    (hsame J).2.1, (hsame J).2.2.1, (hsame J).2.2.2]
  have hdiff : ∀ J, DifferentiableAt ℝ (M.pathLead (K J) i x) y ∧
      DifferentiableAt ℝ (M.pathZero (K J) i x) y := fun J =>
    ⟨(hasFDerivAt_section (M.isOpen_params.2.2.1.prod isOpen_ball)
        (M.isSmoothStripCoeff_path (hKs J) i).contDiffOn_lead hx (hC hy)).differentiableAt,
      (hasFDerivAt_section (M.isOpen_params.2.2.1.prod isOpen_ball)
        (M.isSmoothStripCoeff_path (hKs J) i).contDiffOn_zero hx (hC hy)).differentiableAt⟩
  have hl : M.pathLead (K J') i x - M.pathLead (K J) i x =
      fun w => χ x • (rL J' x w - rL J x w) :=
    funext fun w => (M.pathLead_sub hi (K J) (K J') x w).1
  have hz : M.pathZero (K J') i x - M.pathZero (K J) i x =
      fun w => χ x • (rZ J' x w - rZ J x w) :=
    funext fun w => (M.pathLead_sub hi (K J) (K J') x w).2
  rcases eq_or_ne (χ x) 0 with h0 | h0
  · have e1 : M.pathLead (K J') i x = M.pathLead (K J) i x := funext fun w =>
      sub_eq_zero.1 ((congrFun hl w).trans
        ((congrArg (fun t : ℝ => t • (rL J' x w - rL J x w)) h0).trans
          (zero_smul ℝ (rL J' x w - rL J x w))))
    have e2 : M.pathZero (K J') i x = M.pathZero (K J) i x := funext fun w =>
      sub_eq_zero.1 ((congrFun hz w).trans
        ((congrArg (fun t : ℝ => t • (rZ J' x w - rZ J x w)) h0).trans
          (zero_smul ℝ (rZ J' x w - rZ J x w))))
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact norm_clm_sub_self_le _ hε.le | exact norm_sub_self_le _ hε.le
  rw [show M.pathLead (K J') i x y - M.pathLead (K J) i x y = _ from congrFun hl y,
    show M.pathZero (K J') i x y - M.pathZero (K J) i x y = _ from congrFun hz y,
    ← fderiv_sub (hdiff J').1 (hdiff J).1, ← fderiv_sub (hdiff J').2 (hdiff J).2, hl, hz]
  have hxX : x ∈ X₀ := ⟨subset_tsupport _ h0, hx.1, abs_le.1 hbox⟩
  have hb : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {w : G},
      ‖w‖ ≤ ε → ‖χ x • w‖ ≤ ε := fun hw => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd.cutoff.2.1 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hd.cutoff.2.1 x).2).trans hw
  have hdl := fun J => hL1 J x (hX₀' hxX) y (hC hy)
  have hdz := fun J => hZ1 J x (hX₀' hxX) y (hC hy)
  refine ⟨hb (h1 (x, y) ⟨hxX, hy⟩), hb (h2 (x, y) ⟨hxX, hy⟩), ?_, ?_⟩
  · rw [fderiv_fun_const_smul ((hdl J').fun_sub (hdl J)), fderiv_fun_sub (hdl J') (hdl J)]
    exact hb (h3 (x, y) ⟨hxX, hy⟩)
  · rw [fderiv_fun_const_smul ((hdz J').fun_sub (hdz J)), fderiv_fun_sub (hdz J') (hdz J)]
    exact hb (h4 (x, y) ⟨hxX, hy⟩)

/-- **Continuous families of paths give continuous families of coefficients.** -/
theorem isContinuousStripFamily_path :
    IsContinuousStripFamily (univ : Set 𝒥) M.params (fun _ => M.radius) (fun _ => M.height + 1)
      (M.height + 1) (fun J i => M.pathLead (K J) i) fun J i => M.pathZero (K J) i where
  smooth J _ i := M.isSmoothStripCoeff_path (hKs J) i
  fixed J _ J' _ i x hx hT y hy := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · rw [← sub_eq_zero, (M.pathLead_sub hi (K J) (K J') x y).2]
      rcases eq_or_ne (M.cutoff i x) 0 with h0 | h0
      · simp [h0]
      · have hd := M.flatData hi
        rw [hd.pullZero_eq_of_static (j := deformedCoeff (M.cover.readingChart i) (K J')
            (chartModel M.data M.disc M.scale i)) (z := y) (z' := y)
          ⟨hx, hd.cutoff.2.2 ⟨subset_tsupport _ h0, hx⟩⟩ (by linarith) _ hy.2 rfl, sub_self,
          smul_zero]
    · simp only [pathZero, if_neg hi]
  tendsto J _ i C hC hCc ε hε := by
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · exact M.eventually_pathCoeff hKc hKs i hi J hC hCc hε
    · refine Eventually.of_forall fun J' x _ y _ => ?_
      have h1 : M.pathLead (K J') i x = M.pathLead (K J) i x :=
        funext fun y => by simp only [pathLead, if_neg hi]
      have h2 : M.pathZero (K J') i x = M.pathZero (K J) i x :=
        funext fun y => by simp only [pathZero, if_neg hi]
      rw [h1, h2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        first | exact norm_clm_sub_self_le _ hε.le | exact norm_sub_self_le _ hε.le

end CurveModel

end BorderedFloer.Strips

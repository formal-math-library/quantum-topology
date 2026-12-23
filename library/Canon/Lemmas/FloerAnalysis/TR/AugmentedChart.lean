/-
Finitely many directions make the parametrised equation onto at a disc.
-/
import Canon.Lemmas.FloerAnalysis.TR.ChartDerivative
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# The parametrised equation at a disc

At a non-constant disc, a section `ξ` of a chart family, the linearised equation sends the
sections of class `C¹` with compact support in the open strip to a Cauchy-Riemann expression in
them, and in the directions of finitely many perturbations of the paths it has the perturbation
terms as columns.

## Main results

* `FloerAnalysis.TR.contDiffOn_rep`: the section is smooth in the open strip.
* `FloerAnalysis.TR.exists_testOperator`: the linearisation on test sections.
* `FloerAnalysis.TR.fderiv_stripMap_parameter`: its columns in the parameters.
* `FloerAnalysis.TR.exists_directions`: at a disc of a pointed diagram finitely many directions
  make the derivative in the parameters and the section onto, in every family containing them.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer (strip)

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Almost every point of the strip is interior. -/
theorem ae_mem_openStrip : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict strip, q ∈ openStrip := by
  rw [← restrict_openStrip]
  exact ae_restrict_mem isOpen_openStrip.measurableSet

theorem openStrip_subset_strip : openStrip ⊆ strip :=
  fun _ hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A point of the open strip with the value of a section there is in the source of the chart
family. -/
theorem IsDiscChart.rep_mem_source {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    {u : C(closedBall (0 : ℂ) 1, X)} (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip) :
    (q, CR.rep ξ q) ∈ V := by
  obtain ⟨⟨r, hr, hb⟩, -⟩ := hsec
  exact h.subset_source ⟨hq, mem_ball_zero_iff.2 ((hb q).trans_lt hr)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of a disc is smooth in the open strip when the disc is. -/
theorem contDiffOn_rep {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p}
    {u : C(closedBall (0 : ℂ) 1, X)} (hsec : IsSectionOf Φ ρ ξ u)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) openStrip) :
    ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := by
  have hmem : ∀ q ∈ openStrip, (q, stripForm u q) ∈ W ∧ Ψ (q, stripForm u q) = CR.rep ξ q :=
    fun q hq => by
      rw [hsec.2 q (openStrip_subset_strip hq)]
      exact h.left_inv _ (h.rep_mem_source hsec (openStrip_subset_strip hq))
  refine contMDiffOn_iff_contDiffOn.1 ((h.contMDiffOn_inverse.comp
    ((contMDiffOn_id.prodMk hs)) fun q hq => (hmem q hq).1).congr fun q hq => (hmem q hq).2.symm)

/-- The jet of a section that is of class `C¹` in the open strip is its classical jet there. -/
theorem jet_ae_eq_fderiv {ξ : StripSections d p}
    (hξ : ContDiffOn ℝ 1 (CR.rep ξ) openStrip) :
    ⇑(CR.jet ξ) =ᵐ[volume.restrict strip] fun q =>
      (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) := by
  rw [← restrict_openStrip]
  refine (ae_restrict_iff' isOpen_openStrip.measurableSet).2 (ae_iff.2 ?_)
  refine measure_null_of_locally_null _ fun z hz => ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  obtain ⟨r, hr, hsub⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_openStrip.mem_nhds hz.1)
  set B := ball z r
  have hBS : B ⊆ strip := fun q hq => openStrip_subset_strip (hsub (ball_subset_closedBall hq))
  have hBo : interior B = B := isOpen_ball.interior_eq
  have hle : volume.restrict B ≤ (volume : Measure (ℝ × ℝ)).restrict strip :=
    Measure.restrict_mono hBS le_rfl
  obtain ⟨⟨hs, ht⟩, -⟩ := ξ.2
  have he : (fun q => (CR.jet ξ q).1) =ᵐ[volume.restrict B] CR.rep ξ :=
    ae_mono hle (CR.rep_ae_eq ξ)
  have hm := (Lp.memLp (CR.jet ξ)).mono_measure hle
  have key : ∀ (v : ℝ × ℝ) (L : Jet d →L[ℝ] (Fin d → ℂ)),
      HasWeakPartial strip v (fun q => (CR.jet ξ q).1) (fun q => L (CR.jet ξ q)) →
      (fun q => L (CR.jet ξ q)) =ᵐ[volume.restrict B] fun q => fderiv ℝ (CR.rep ξ) q v := by
    intro v L hL
    have hd : MemLp (fun q => fderiv ℝ (CR.rep ξ) q v) p (volume.restrict B) := by
      have hc : ContinuousOn (fun q => fderiv ℝ (CR.rep ξ) q v) (closedBall z r) :=
        ((hξ.continuousOn_fderiv_of_isOpen isOpen_openStrip le_rfl).clm_apply
          continuousOn_const).mono hsub
      obtain ⟨C, hC⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn hc
      have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict B) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      exact MemLp.of_bound ((hc.mono ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball) C ((ae_restrict_mem measurableSet_ball).mono fun q hq =>
          hC q (ball_subset_closedBall hq))
    have h := ((hL.mono hBS).congr he EventuallyEq.rfl).ae_eq
      (hasWeakPartial_fderiv (hξ.mono (by rw [hBo]; exact ball_subset_closedBall.trans hsub)))
      (L.comp_memLp' hm) hd
    rwa [hBo] at h
  have h₁ := key (1, 0) ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hs
  have h₂ := key (0, 1) ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) ht
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z hr), ?_⟩
  have hall : ∀ᵐ q ∂volume.restrict B, CR.jet ξ q =
      (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) := by
    filter_upwards [he, h₁, h₂] with q e₀ e₁ e₂
    exact Prod.ext e₀ (Prod.ext e₁ e₂)
  have hnull : volume ({q | ¬ (CR.jet ξ q = (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0),
      fderiv ℝ (CR.rep ξ) q (0, 1)))} ∩ B) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_ball]
    exact ae_iff.1 hall
  refine measure_mono_null ?_ hnull
  rintro q ⟨hq, hqB⟩
  exact ⟨fun h => hq fun _ => h, hqB⟩

/-- A map of class `C¹` with compact support in the open strip is a section with the classical
jet. -/
theorem exists_testSection (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ openStrip) :
    ∃ η : StripSections d p, ⇑(CR.jet η) =ᵐ[volume.restrict strip]
      fun q => (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)) := by
  have hw : ∀ q ∈ strip, fderivWithin ℝ f strip q = fderiv ℝ f q := fun q hq =>
    (hf.differentiable one_ne_zero q).fderivWithin (uniqueDiffOn_strip q hq)
  obtain ⟨C₀, h₀⟩ :=
    (hc.norm.mul_left (f := fun q : ℝ × ℝ => Real.exp |q.2|)).exists_bound_of_continuous
    ((by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp |q.2|).mul hf.continuous.norm)
  obtain ⟨C₁, h₁⟩ :=
    ((hc.fderiv ℝ).norm.mul_left (f := fun q : ℝ × ℝ => Real.exp |q.2|)).exists_bound_of_continuous
      ((by fun_prop : Continuous fun q : ℝ × ℝ => Real.exp |q.2|).mul
        (hf.continuous_fderiv one_ne_zero).norm)
  have hbd : ∀ (q : ℝ × ℝ) (r C : ℝ), 0 ≤ r → ‖Real.exp |q.2| * r‖ ≤ C →
      r ≤ C * Real.exp (-1 * |q.2|) := fun q r C hr h => by
    rw [Real.norm_of_nonneg (by positivity)] at h
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h
  obtain ⟨η, hη⟩ := exists_section_of_decay (p := p) hp' (f := f) hf.contDiffOn
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (K := max C₀ C₁) (k := 1)
    (fun t => ⟨by simp [image_eq_zero_of_notMem_tsupport (x := ((0 : ℝ), t))
        fun h => lt_irrefl (0 : ℝ) (hs h).1.1],
      by simp [image_eq_zero_of_notMem_tsupport (x := ((1 : ℝ), t))
        fun h => lt_irrefl (1 : ℝ) (hs h).1.2]⟩)
    one_pos fun q hq =>
      ⟨hbd q _ _ (norm_nonneg _) ((h₀ q).trans (le_max_left _ _)), by
        rw [hw q hq]; exact hbd q _ _ (norm_nonneg _) ((h₁ q).trans (le_max_right _ _))⟩
  refine ⟨η, hη.trans ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with q hq
  simp only [classicalJet, hw q hq]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R : ℝ}
  {a : LeadCoeff d P} {b : ZeroCoeff d P} {ξ : StripSections d p}

/-- On the open strip the expression is smooth jointly in the point, the parameter and the jet. -/
theorem contDiffOn_jetExpr (h : IsStripCoeff U ρ R a b) :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × Jet d) => jetExpr a b z.1 z.2)
      (openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))) := by
  set S : Set ((ℝ × ℝ) × (P × Jet d)) := openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))
  set π : (ℝ × ℝ) × (P × Jet d) → (ℝ × ℝ) × P × (Fin d → ℂ) := fun z => (z.1, z.2.1, z.2.2.1)
  have hm : MapsTo π S (strip ×ˢ U ×ˢ ball 0 ρ) := fun z hz =>
    ⟨openStrip_subset_strip hz.1, hz.2.1, hz.2.2.1⟩
  have hpr : ContDiffOn ℝ ∞ π S :=
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn
  have h₁ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × Jet d) => z.2.2.2.1) S :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have h₂ : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × (P × Jet d) => z.2.2.2.2) S :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  have ha : ContDiffOn ℝ ∞ (fun z => a (π z).1 (π z).2) S :=
    h.contDiffOn_lead.comp (f := π) hpr hm
  have hb : ContDiffOn ℝ ∞ (fun z => b (π z).1 (π z).2) S :=
    h.contDiffOn_zero.comp (f := π) hpr hm
  exact ((h₁.add (ha.clm_apply h₂)).add hb).congr fun z _ => rfl

/-- At a point of the open strip the expression is differentiable in the parameter and the jet. -/
theorem differentiableAt_jetExpr (h : IsStripCoeff U ρ R a b) {q : ℝ × ℝ} (hq : q ∈ openStrip)
    {z : P × Jet d} (hz : z.1 ∈ U) (hz' : z.2.1 ∈ ball 0 ρ) :
    DifferentiableAt ℝ (jetExpr a b q) z := by
  have hO : IsOpen (openStrip ×ˢ (U ×ˢ (ball (0 : Fin d → ℂ) ρ ×ˢ
      (univ : Set ((Fin d → ℂ) × (Fin d → ℂ)))))) :=
    isOpen_openStrip.prod (h.isOpen.prod (isOpen_ball.prod isOpen_univ))
  have hmem : (q, z) ∈ openStrip ×ˢ (U ×ˢ (ball (0 : Fin d → ℂ) ρ ×ˢ
      (univ : Set ((Fin d → ℂ) × (Fin d → ℂ))))) := ⟨hq, hz, hz', mem_univ _⟩
  have h1 : DifferentiableAt ℝ (fun w : (ℝ × ℝ) × (P × Jet d) => jetExpr a b w.1 w.2) (q, z) :=
    ((contDiffOn_jetExpr h).contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  exact h1.comp (f := fun w : P × Jet d => (q, w)) z
    ((differentiableAt_const q).prodMk differentiableAt_id)

/-- On test sections the derivative of the equation at a section that is smooth in the open strip
is a Cauchy-Riemann expression with the leading coefficient along the section. -/
theorem exists_testOperator (hp' : p ≠ ⊤) (h : IsStripCoeff U ρ R a b) (h0 : (0 : P) ∈ U)
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) (hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball 0 ρ)
    (hform : ∀ w : P × StripSections d p, fderiv ℝ (stripMap a b) (0, ξ) w =ᵐ[volume.restrict strip]
      fun q => fderiv ℝ (jetExpr a b q) (0, CR.jet ξ q) (w.1, CR.jet w.2 q)) :
    ∃ B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContinuousOn B openStrip ∧
      ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ openStrip →
        ∀ hm : MemLp (fun q => fderiv ℝ f q (1, 0) +
          a q (0, CR.rep ξ q) (fderiv ℝ f q (0, 1)) + B q (f q)) p (volume.restrict strip),
          hm.toLp _ ∈ ((fderiv ℝ (stripMap a b) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ P (StripSections d p))).range := by
  set G : (ℝ × ℝ) × (P × Jet d) → Fin d → ℂ := fun z => jetExpr a b z.1 z.2 with hG
  set j : ℝ × ℝ → Jet d := fun q =>
    (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) with hj
  set ι : (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × (P × Jet d) :=
    (0 : (Fin d → ℂ) →L[ℝ] ℝ × ℝ).prod ((0 : (Fin d → ℂ) →L[ℝ] P).prod
      (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))
  have hξ1 : ContDiffOn ℝ 1 (CR.rep ξ) openStrip := hξ.of_le (by simp)
  set O : Set ((ℝ × ℝ) × (P × Jet d)) := openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ)) with hOdef
  have hO : IsOpen O := isOpen_openStrip.prod (h.isOpen.prod (isOpen_ball.prod isOpen_univ))
  have hGs : ContDiffOn ℝ ∞ G O := contDiffOn_jetExpr h
  have hzO : ∀ q ∈ openStrip, (q, ((0 : P), j q)) ∈ O := fun q hq =>
    ⟨hq, h0, hρ q hq, mem_univ _⟩
  refine ⟨fun q => (fderiv ℝ G (q, (0, j q))).comp ι, ?_, fun f hf hc hs hm => ?_⟩
  · have hjc : ContinuousOn j openStrip := by
      have hd := hξ1.continuousOn_fderiv_of_isOpen isOpen_openStrip le_rfl
      exact hξ1.continuousOn.prodMk
        ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const))
    exact (((hGs.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      (continuousOn_id.prodMk (continuousOn_const.prodMk hjc)) hzO).clm_comp continuousOn_const)
  obtain ⟨η, hη⟩ := exists_testSection (p := p) hp' hf hc hs
  refine ⟨η, Lp.ext ((hform (0, η)).trans (EventuallyEq.trans ?_ hm.coeFn_toLp.symm))⟩
  filter_upwards [jet_ae_eq_fderiv hξ1, hη, ae_mem_openStrip] with q e₁ e₂ hq
  rw [e₁, e₂]
  have hL : HasFDerivAt (jetExpr a b q) ((fderiv ℝ G (q, (0, j q))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × Jet d))) (0, j q) :=
    ((hGs.contDiffAt (hO.mem_nhds (hzO q hq))).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right q _)
  have hjet : ∀ w : (Fin d → ℂ) × (Fin d → ℂ),
      fderiv ℝ (jetExpr a b q) (0, j q) (0, (0, w)) = w.1 + a q (0, CR.rep ξ q) w.2 := by
    intro w
    have h2 : HasFDerivAt (fun w : (Fin d → ℂ) × (Fin d → ℂ) =>
        jetExpr a b q (0, (CR.rep ξ q, w))) (ContinuousLinearMap.fst ℝ _ _ +
          (a q (0, CR.rep ξ q)).comp (ContinuousLinearMap.snd ℝ _ _)) (j q).2 :=
      ((hasFDerivAt_fst.fun_add
        ((a q (0, CR.rep ξ q)).hasFDerivAt.comp (j q).2 hasFDerivAt_snd)).add_const
          (b q (0, CR.rep ξ q))).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have h3 := hL.comp (j q).2 ((hasFDerivAt_prodMk_right (0 : P) (j q)).comp _
      (hasFDerivAt_prodMk_right (CR.rep ξ q) (j q).2))
    rw [hL.fderiv]
    exact DFunLike.congr_fun (h3.unique h2) w
  have hsplit : ((0 : P), (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1))) =
      (0, ((0 : Fin d → ℂ), (fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)))) + (0, (f q, 0)) := by
    simp
  rw [hsplit, map_add, hjet, hL.fderiv]
  rfl

/-- The columns of the derivative in the parameters of a family whose coefficients have the
derivative `Σ a_i [Y_i, J]`: combinations of the perturbation terms. -/
theorem fderiv_stripMap_parameter {m : ℕ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Y : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Jt : EuclideanSpace ℝ (Fin m) → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (h : IsStripCoeff U ρ R (chartLead Φ Jt) (chartZero Φ Jt)) (h0 : 0 ∈ U) {u : ℝ × ℝ → X}
    (hder : ∀ q ∈ openStrip, ∀ a : EuclideanSpace ℝ (Fin m), HasDerivAt
      (fun r : ℝ => HeegaardFloer.PathCoefficients.coefficients (Jt (r • a)) (u q)
        (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q)))
      (∑ i, a i • ((HeegaardFloer.PathCoefficients.coefficients (Y i) (u q)
          (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
        (HeegaardFloer.PathCoefficients.coefficients J (u q)
          (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))) -
        (HeegaardFloer.PathCoefficients.coefficients J (u q)
          (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))).comp
        (HeegaardFloer.PathCoefficients.coefficients (Y i) (u q)
          (q.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (u q) (u q))))) 0)
    (hΦ : ∀ q ∈ openStrip,
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, CR.rep ξ q))
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) (hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = u q)
    (hform : ∀ w : EuclideanSpace ℝ (Fin m) × StripSections d p,
      fderiv ℝ (stripMap (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) w =ᵐ[volume.restrict strip]
        fun q => fderiv ℝ (jetExpr (chartLead Φ Jt) (chartZero Φ Jt) q) (0, CR.jet ξ q)
          (w.1, CR.jet w.2 q))
    (a : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (stripMap (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) (a, 0) =ᵐ[volume.restrict strip]
      fun q => ∑ i, a i • chartPerturbation Φ J (Y i) u (CR.rep ξ) q := by
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  refine (hform (a, 0)).trans ?_
  filter_upwards [jet_ae_eq_fderiv (hξ.of_le (by simp)),
    Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      ((volume : Measure (ℝ × ℝ)).restrict strip), ae_mem_openStrip] with q e₁ e₂ hq
  have hfun : ∀ r : ℝ, e.symm (r • e a) = r • a := fun r => by
    rw [← map_smul, e.symm_apply_apply]
  have h1 := hasDerivAt_jetExpr_conjugate (J := J) (Y := Y) (Jt := fun c => Jt (e.symm c))
    (a := e a) (u := u) (x := q) (ξ := CR.rep ξ) (by
      simp only [hfun]
      exact hder q hq a) (hΦ q hq)
    ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu)
  set z : EuclideanSpace ℝ (Fin m) × Jet d :=
    (0, (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)))
  have h2 : HasDerivAt (fun r : ℝ => ((r • a, z.2) : EuclideanSpace ℝ (Fin m) × Jet d))
      (a, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have h3 := (differentiableAt_jetExpr h hq (z := z) h0 (hρ q hq)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h2 (by simp [z])
  rw [e₁, show (CR.jet (0 : StripSections d p)) q = 0 from e₂]
  have hsimp : ∀ r : ℝ, jetExpr (chartLead Φ fun c => Jt (e.symm c))
      (chartZero Φ fun c => Jt (e.symm c)) q (r • e a, z.2) =
      jetExpr (chartLead Φ Jt) (chartZero Φ Jt) q (r • a, z.2) := fun r => by
    simp only [jetExpr, chartLead, chartZero, hfun]
  exact h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => (hsimp r).symm))

section Diagram

variable {D : PointedDiagram} {A : AnalyticData D}

open HeegaardFloer.PathCoefficients (coefficients)

/-- At a non-constant disc finitely many directions, zero at the times in a closed set without
`1 / 2`, complete the range of the linearisation. -/
theorem exists_directions_span {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator}
    {J : A.PathsOf} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) (hne : ∃ z z', u z ≠ u z')
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hfred : (linearisation Φ J.1 ξ).IsFredholm) {S : Set ℝ} (hS : IsClosed S)
    (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ (n : ℕ) (Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      (∀ i, A.IsDirection (Y i) ∧ ∀ s ∈ S, ∀ q, Y i s q = 0) ∧
      ∃ hm : ∀ i, MemLp (chartPerturbation Φ J.1 (Y i) (stripForm u) (CR.rep ξ)) p
          (volume.restrict strip),
        ∀ η, ∃ ξ', ∃ c : Fin n → ℝ,
          linearisation Φ J.1 ξ ξ' + ∑ i, c i • (hm i).toLp _ = η := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x.1 y.1 :=
    IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (openStrip_subset_strip hq)
  have hΦs : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ
      (q, CR.rep ξ q) := fun q hq =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq))
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  have hnc : ∃ q ∈ openStrip, stripForm u q ≠ x.1 := by
    refine IsOpenStripSolution.exists_ne_of_nonconstant ?_
    obtain ⟨z, z', h⟩ := hne
    by_cases hz : u z = x.1
    · exact ⟨z', fun h' => h (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  set C : Set (SymmetricProductSpace D.Surface D.d) := closure A.nearDiagonal
  have hxC : x.1 ∉ C := fun h => disjoint_left.1 A.disjoint_closure h (Or.inl x.2.1)
  have hoff : ∃ q ∈ openStrip, q.1 ∉ S ∧ stripForm u q ∉ C := by
    obtain ⟨T, hT⟩ := hs.bot Cᶜ (isClosed_closure.isOpen_compl.mem_nhds hxC)
    exact ⟨(1 / 2, -T), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, hhalf,
      hT _ ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩ (by simp)⟩
  -- the equation of the path alone
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const hΦ P₀ J
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := D.d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  obtain ⟨B, hB, hker⟩ := exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => fderiv_stripMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => chartLead Φ (fun _ : P₀ => J.1) q (0, CR.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨openStrip_subset_strip hq, mem_univ _, hρ q hq⟩).of_le (by simp)
  obtain ⟨n, Y, hYs, hYC, hm, hspan⟩ := exists_finite_perturbations hs hnc hΦs
    (fun q hq => hΦ.isInvertible _ (hV q hq)) huq hξ.continuousOn isClosed_closure hS hoff
    hfred.isClosed_range hfred.finite_coker fun l hl hpert =>
      eq_zero_of_cokernel hp.le hp' hlead
        (fun q hq v => hab.sq_lead q (openStrip_subset_strip hq) ((0 : P₀), CR.rep ξ q)
          ⟨mem_univ _, hρ q hq⟩ v) hB
        (fun f hf hc hts hm => hl _ (hker f hf hc hts hm)) hpert
  refine ⟨n, Y, fun i => ⟨⟨hYs i, fun s q hq => hYC i s q (.inr (subset_closure hq))⟩,
    fun s hs q => hYC i s q (.inl hs)⟩, hm, fun η => ?_⟩
  obtain ⟨g, ⟨ξ', hξ'⟩, c, hc⟩ := hspan η
  exact ⟨ξ', c, by rw [← hc, ← hξ']; rfl⟩

/-- The parametrised equation of a family of paths is onto when, with the linearisation at the
path, the perturbation terms of some of its directions span. -/
theorem surjective_fderiv_family {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator} {J : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u) {n m : ℕ}
    {Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    {Y' : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hY' : ∀ i, ∃ j, Y' j = Y i)
    (hm : ∀ i, MemLp (chartPerturbation Φ J.1 (Y i) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip))
    (hspan : ∀ η, ∃ ξ', ∃ c : Fin n → ℝ,
      linearisation Φ J.1 ξ ξ' + ∑ i, c i • (hm i).toLp _ = η)
    {U : Set (EuclideanSpace ℝ (Fin m))} {F : EuclideanSpace ℝ (Fin m) → A.PathsOf} (hU : IsOpen U)
    (h0 : 0 ∈ U) (hF0 : F 0 = J)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (F b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hder : ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (q : ℝ × (Fin D.d → ℂ)),
      q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
      ∀ a : EuclideanSpace ℝ (Fin m),
        HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ q)
          (∑ i, a i • ((coefficients (Y' i) x₀ q).comp (coefficients J.1 x₀ q) -
            (coefficients J.1 x₀ q).comp (coefficients (Y' i) x₀ q))) 0) :
    Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        (0, ξ)) := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x.1 y.1 :=
    IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (openStrip_subset_strip hq)
  have hΦs : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ
      (q, CR.rep ξ q) := fun q hq =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq))
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  intro η
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const hΦ P₀ J
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := D.d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  set Jt : EuclideanSpace ℝ (Fin m) → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) := fun c => (F c).1
  have habF := isStripCoeff_of_paths hΦ hU F hsm
  have hdomF : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := D.d) (p := p) U ρ :=
    ⟨h0, r, hr, hb⟩
  set T := fderiv ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) with hT
  have hdiffF : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) :=
    ((contDiffOn_stripMap hp hp' habF).contDiffAt
      ((isOpen_stripDomain hp hp' hU ρ).mem_nhds hdomF)).differentiableAt (by simp)
  have hdiff₀ : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ fun _ : P₀ => Jt 0)
      (chartZero Φ fun _ : P₀ => Jt 0)) ((0 : P₀), ξ) := by
    rw [show Jt 0 = J.1 from congrArg Subtype.val hF0]
    exact ((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt (by simp)
  have hslice := fderiv_slice Φ Jt 0 ξ hdiffF hdiff₀
  rw [show Jt 0 = J.1 from congrArg Subtype.val hF0] at hslice
  choose j hj using hY'
  have hcol : ∀ i, T (EuclideanSpace.single (j i) 1, 0) = (hm i).toLp _ := fun i => by
    refine Lp.ext ((fderiv_stripMap_parameter (J := J.1) (Y := Y') (u := stripForm u) habF h0
      (fun q hq a => hder _ _ ⟨Ioo_subset_Icc_self hq.1, mem_extChartAt_target _⟩ a)
      (fun q hq => (hΦs q hq).mdifferentiableAt (by simp)) hξ hρ huq
      (fun w => fderiv_stripMap_ae hp hp' habF hdomF w) _).trans
        (EventuallyEq.trans (Eventually.of_forall fun q => ?_) (hm i).coeFn_toLp.symm))
    simp [ite_smul, hj i]
  obtain ⟨ξ', c, hc⟩ := hspan η
  refine ⟨(∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin m) × StripSections D.d p) =
      (0, ξ') + ∑ i, c i • (EuclideanSpace.single (j i) (1 : ℝ), (0 : StripSections D.d p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hcol i])
  exact DFunLike.congr_fun hslice ξ'

/-- At a non-constant disc of a nearly symmetric path, a section of a chart family with Fredholm
linearisation, finitely many directions make the parametrised equation onto: the derivative is
onto for every family whose directions contain them.  They can be taken zero at the times in a
given closed set without `1 / 2`. -/
theorem exists_directions {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {J : A.PathsOf} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) (hne : ∃ z z', u z ≠ u z')
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hfred : (linearisation Φ J.1 ξ).IsFredholm) {S : Set ℝ} (hS : IsClosed S)
    (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ (n : ℕ) (Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      (∀ i, A.IsDirection (Y i) ∧ ∀ s ∈ S, ∀ q, Y i s q = 0) ∧
      ∀ {m : ℕ} (Y' : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d)), (∀ i, ∃ j, Y' j = Y i) →
        ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → A.PathsOf),
          IsOpen U → 0 ∈ U → F 0 = J →
          (∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
            (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
              coefficients (F b.1).1 x₀ b.2)
            (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) →
          (∀ (x₀ : SymmetricProductSpace D.Surface D.d) (q : ℝ × (Fin D.d → ℂ)),
            q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
            ∀ a : EuclideanSpace ℝ (Fin m),
              HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ q)
                (∑ i, a i • ((coefficients (Y' i) x₀ q).comp (coefficients J.1 x₀ q) -
                  (coefficients J.1 x₀ q).comp (coefficients (Y' i) x₀ q))) 0) →
          Function.Surjective (fderiv ℝ
            (stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1)) (0, ξ)) := by
  obtain ⟨n, Y, hY, hm, hspan⟩ := exists_directions_span hp hp' hu hne hΦ hsec hfred hS hhalf
  exact ⟨n, Y, hY, fun {m} Y' hY' U F hU h0 hF0 hsm hder =>
    surjective_fderiv_family hp hp' hu hΦ hsec hY' hm hspan hU h0 hF0 hsm hder⟩

end Diagram

end FloerAnalysis.TR

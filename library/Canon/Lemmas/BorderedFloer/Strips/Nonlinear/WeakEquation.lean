/-
The equation of the map of a family of sections in the reading charts.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.EndDecay
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.InteriorRegularity
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakComposition
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroCriterion

/-!
# The weak equation of the map of a family

Read in the chart of the surface, the point of a section is continuous on an open part inside the
strip and off east infinity where the cut-off of the coefficients is one, and has weak derivatives
there.  These satisfy the equation of a curve on the deformed source exactly where the equation of
the section in the coordinates of the model vanishes.  So where that vanishes the point is smooth
and solves the equation classically; this applies to the map of a family where the cut-off
function of the chart is not zero.

## Main definitions

* `BorderedFloer.Strips.CurveModel.weightPart`: the open part of the strip in question.

## Main results

* `BorderedFloer.Strips.CurveModel.weak_equation_of_section`: the weak equation.
* `BorderedFloer.Strips.CurveModel.contDiffOn_of_section_equation`: local zeros are smooth.
* `BorderedFloer.Strips.CurveModel.contDiffOn_of_equation`: zeros are smooth inside.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- A regular model is regular or holomorphic near every point. -/
theorem regular_chartModel {b : M.data.Parameter} (hb : M.data.IsRegular b)
    (i : Fin M.cover.size) (w : ℂ) :
    ‖wirtingerBar (chartModel M.data M.disc M.scale i b) w‖ <
        ‖wirtinger (chartModel M.data M.disc M.scale i b) w‖ ∨
      ∀ᶠ z in 𝓝 w, wirtingerBar (chartModel M.data M.disc M.scale i b) z = 0 := by
  unfold chartModel
  split_ifs with h
  · set l := h.choose
    by_cases hw : 4 * (M.scale l : ℂ) * (w - 1 / 2) ∈ ball (0 : ℂ) (M.data.cut l).rIn
    · refine .inr ?_
      filter_upwards [(isOpen_ball.preimage (by fun_prop :
        Continuous fun z : ℂ => 4 * (M.scale l : ℂ) * (z - 1 / 2))).mem_nhds hw] with z hz
      exact (wirtinger_of_differentiableAt
        (M.data.differentiableAt_discModel_inner l (M.scale l) b hz)).2
    · exact .inl (M.data.norm_wirtingerBar_discModel_lt (M.disc_chart l).2.2.1.ne' hb hw)
  · exact .inl (M.data.regular_shiftModel hb w)

/-- The part under a chart inside the strip and off east infinity where the cut-off function of
the chart is not zero. -/
def weightPart (i : Fin M.cover.size) : Set (ℝ × ℝ) :=
  M.offEast i ∩ {x | M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0}

/-- That part is open. -/
theorem isOpen_weightPart (i : Fin M.cover.size) : IsOpen (M.weightPart i) :=
  (((M.cover.psi i).contMDiff.continuous.comp_continuousOn
    ((M.cover.chart i).continuousOn_invFun.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn
      fun _ hx => M.mem_target (M.of_mem_offEast hx).1)).isOpen_inter_preimage
    (M.isOpen_offEast i) isOpen_ne)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The weak equation of a section.**  On an open part under a chart where the cut-off of the
coefficients is one, the point of a small section is continuous in the reading chart with weak
derivatives, which solve the equation of a curve exactly where that of the section vanishes. -/
theorem weak_equation_of_section {b : P × M.data.Parameter} (hb : b ∈ M.domain)
    {i : Fin M.cover.size} (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOi : O ⊆ M.offEast i) (hχ : ∀ x ∈ O, M.cutoff i x = 1)
    (hre : ∀ x ∈ O, (M.data.deform b.2 (chartPoint (M.cover.chart i) x)).re ∈ Icc (0 : ℝ) 1)
    (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius) :
    let U := fun x =>
      M.cover.readingChart i (M.point i (chartPoint (M.cover.chart i) x) (CR.rep ξ x))
    let F := chartModel M.data M.disc M.scale i b.2
    ContinuousOn U O ∧ (∀ x ∈ O, U x ∈ (M.cover.readingChart i).target) ∧
      ∃ gs gt : ℝ × ℝ → ℂ, HasWeakPartial O (1, 0) U gs ∧ HasWeakPartial O (0, 1) U gt ∧
        (∀ K ⊆ O, IsCompact K →
          MemLp gs p (volume.restrict K) ∧ MemLp gt p (volume.restrict K)) ∧
        ∀ᵐ x ∂volume.restrict O,
          (gs x + deformedLead (chartCoeff (M.cover.readingChart i)
              (fun _ => J b.1 (F (toC x)).re) (0, U x)) (pulledStructure F (toC x)) (gt x) = 0 ↔
            TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0) := by
  intro U F
  let Φ : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun z => scalarEquiv (M.fibre i z.1 z.2)
  let P₀ : (ℝ × ℝ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z => M.fibre i z.1 z.2
  have hOs : O ⊆ strip := fun x hx => (M.of_mem_offEast (hOi hx)).1.1
  have hball : ∀ x ∈ O, CR.rep ξ x ∈ ball (0 : Fin 1 → ℂ) M.radius := fun x hx =>
    mem_ball_zero_iff.2 (hξ x hx)
  have hU : ∀ x, U x = Φ (x, CR.rep ξ x) := fun x => (M.scalarEquiv_fibre i x _).symm
  have hΦ : ContDiffOn ℝ 1 Φ (M.offEast i ×ˢ ball 0 M.radius) :=
    (scalarEquiv.contDiff.comp_contDiffOn (M.fibre_facts i).1).of_le (by simp)
  obtain ⟨hc, ⟨hs, ht⟩, hLp⟩ := hasWeakPartial_comp_section ξ hO hOs
    ((M.isOpen_offEast i).prod isOpen_ball) hΦ fun x hx => ⟨hOi hx, hball x hx⟩
  rw [← funext hU] at hc hs ht
  refine ⟨hc, fun x hx => hU x ▸ ((M.fibre_facts i).2 x (hOi hx) _ (hball x hx)).2,
    _, _, hs, ht, hLp, ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hOs le_rfl) (CR.rep_ae_eq ξ),
    ae_restrict_mem hO.measurableSet] with x hj hx
  set j := CR.jet ξ x
  have hv₀ : j.1 ∈ ball (0 : Fin 1 → ℂ) M.radius := hj ▸ hball x hx
  obtain ⟨h1, h2⟩ := M.lead_zero_eq (z := (b, j.1)) (hOi hx) (hχ x hx) hb (hre x hx) hv₀
  let jl := equationLead (M.cover.readingChart i) J (chartModel M.data M.disc M.scale i)
  have hexpr : TR.jetExpr (M.lead i) (M.zero i) x (b, j) =
      TR.jetExpr (pullLead (M.fibre i) jl) (pullZero (M.offEast i) (M.fibre i) jl) x (b, j) := by
    simp only [TR.jetExpr, jl, h1, h2]
  have hfd : fderiv ℝ Φ (x, j.1) =
      scalarEquiv.toContinuousLinearMap.comp (fderiv ℝ P₀ (x, j.1)) :=
    scalarEquiv.comp_fderiv
  have key := congrArg scalarEquiv (fderiv_jetExpr (M.isOpen_offEast i) isOpen_ball
    (M.fibre_facts i).1 (fun y hy w hw => ((M.fibre_facts i).2 y hy w hw).1) jl (hOi hx) hv₀ b)
  have hinj : Function.Injective (fderiv ℝ (M.fibre i x) j.1) := by
    obtain ⟨e, he⟩ := ((M.fibre_facts i).2 x (hOi hx) _ hv₀).1
    rw [← he]
    exact e.injective
  rw [hexpr, ← map_eq_zero_iff _ hinj, ← map_eq_zero_iff _ scalarEquiv.injective, ← key, hU x,
    ← hj, hfd]
  simp [jl, F, Φ, P₀, equationLead, deformedCoeff]

/-- **Zeros of the local equation are smooth.**  For a regular deformation whose projection is
inside the strip on such a part, where the equation of a small section vanishes its point is smooth
in the reading chart and solves the equation of a curve. -/
theorem contDiffOn_of_section_equation (hp : 2 < p) (hp' : p ≠ ⊤) {b : P × M.data.Parameter}
    (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2) {i : Fin M.cover.size}
    (ξ : TR.StripSections 1 p) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.offEast i)
    (hχ : ∀ x ∈ O, M.cutoff i x = 1)
    (hre : ∀ x ∈ O, (M.data.deform b.2 (chartPoint (M.cover.chart i) x)).re ∈ Ioo (0 : ℝ) 1)
    (hξ : ∀ x ∈ O, ‖CR.rep ξ x‖ < M.radius)
    (heq : ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x (b, CR.jet ξ x) = 0) :
    let U := fun x =>
      M.cover.readingChart i (M.point i (chartPoint (M.cover.chart i) x) (CR.rep ξ x))
    let F := chartModel M.data M.disc M.scale i b.2
    ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
      fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure F (toC x) w)) =
        chartCoeff (M.cover.readingChart i) (fun _ => J b.1 (F (toC x)).re) (0, U x)
          (fderiv ℝ U x (Complex.equivRealProdCLM w)) := by
  obtain ⟨hc, hmem, gs, gt, hs, ht, hLp, hiff⟩ :=
    M.weak_equation_of_section hb ξ hO hOi hχ (fun x hx => Ioo_subset_Icc_self (hre x hx)) hξ
  intro U F
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let c := M.cover.readingChart i
  have hmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    c.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hJ := (M.split _ hb.1).1
  refine contDiffOn_of_deformed_equation hp hp' (v := F)
    (A := fun q : ℝ × ℂ => chartCoeff c (fun _ => J b.1 q.1) (0, q.2))
    (W := Ioo (0 : ℝ) 1 ×ˢ c.target) (isOpen_Ioo.prod c.open_target)
    ((CurveBootstrap.contDiffOn_chartPath hmax hJ).mono
      (prod_mono Ioo_subset_Icc_self Subset.rfl))
    (fun q hq => chartCoeff_sq hmax hq.2 fun w => hJ.1 q.1 (Ioo_subset_Icc_self hq.1) _ w)
    hO (fun x _ => (M.contDiff_chartModel i b.2).contDiffAt)
    (fun x _ => M.regular_chartModel hreg i _) hc (fun x hx => ⟨?_, hmem x hx⟩)
    (fun K hK hKc => (hLp K hK hKc).1) (fun K hK hKc => (hLp K hK hKc).2) hs ht ?_
  · obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast (hOi hx)
    have hF : F (toC x) = M.data.deform b.2 (chartPoint (M.cover.chart i) x) := by
      rw [← (M.chartPoint_mem hxs).2]
      exact M.model_coord b.2 hq
    rw [hF]
    exact hre x hx
  · filter_upwards [hiff, heq] with x h1 h2
    exact h1.2 h2

variable [BorderedRiemannSurface X] [CompactSpace X]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A point under a chart inside the strip is an interior point of the source. -/
theorem chartPoint_notMem_boundary (hv : IsStripMap v Pm Pp) {i : Fin M.cover.size} {x : ℝ × ℝ}
    (hx : x ∈ M.offEast i) : chartPoint (M.cover.chart i) x ∉ (𝓡∂ 2).boundary X := fun hb => by
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx
  have hqP := disjoint_left.1 (M.cover.disjoint_source i) hq
  have he := (M.chartPoint_mem hxs).2
  rw [M.cover.coord_eq i ⟨_, M.cover.mem_nbhd hq, hb⟩ hq] at he
  obtain ⟨h0, h1⟩ := mem_interior_strip_iff.1 hx.1.1
  have hre : (v (chartPoint (M.cover.chart i) x)).re = (toC x).re := by rw [he]
  rcases hv.boundary _ hb hqP with h | h <;> linarith

variable (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The map in a chart.**  For readings below a change radius, where the cut-off function of a
chart is not zero the map of a family is the point of its reading, and the cut-off of the
coefficients is one. -/
theorem readingChart_curve_eq (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c)
    (i : Fin M.cover.size) {x : ℝ × ℝ} (hx : x ∈ M.weightPart i) :
    M.cutoff i x = 1 ∧
      M.curve η (chartPoint (M.cover.chart i) x) = M.point i (chartPoint (M.cover.chart i) x)
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) := by
  have hL := M.isFrame hbd hv
  have hsmall : ∀ l, ∀ q ∈ (M.cover.chart l).source, M.cover.psi l q ≠ 0 →
      ‖M.cover.patch (M.cover.frameChange M.centre) η l q‖ < δ := fun l q hq hψ => by
    rw [← M.patch_eq_rep hv hp' hL η hq (subset_tsupport _ hψ)]
    exact (hη l _).trans_lt hc
  obtain ⟨hxs, hq, -⟩ := M.of_mem_offEast hx.1
  have hp₀ := M.patch_eq_rep hv hp' hL η hq (subset_tsupport _ hx.2)
  rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply] at hp₀
  exact ⟨(M.cutoff_eq_one hxs hx.2).1, by rw [hδ.curve_eq hv hbd hsmall i hq, ← hp₀]⟩

/-- **Zeros are smooth inside.**  For readings below a change radius and a regular deformation
whose projection sends the interior inside the strip, on an open part under a chart where the
equation of a family vanishes and the cut-off function is not zero the map of the family is smooth
in the reading chart and solves the equation of a curve. -/
theorem contDiffOn_of_equation (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hc : c < δ) {b : P × M.data.Parameter} (hb : b ∈ M.domain) (hreg : M.data.IsRegular b.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b.2 q).re ∈ Ioo (0 : ℝ) 1)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c)
    (i : Fin M.cover.size) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.weightPart i)
    (heq : ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x
      (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) = 0) :
        let U := fun x => M.cover.readingChart i (M.curve η (chartPoint (M.cover.chart i) x))
        let F := chartModel M.data M.disc M.scale i b.2
        ContDiffOn ℝ ∞ U O ∧ ∀ x ∈ O, ∀ w : ℂ,
          fderiv ℝ U x (Complex.equivRealProdCLM (pulledStructure F (toC x) w)) =
            chartCoeff (M.cover.readingChart i) (fun _ => J b.1 (F (toC x)).re) (0, U x)
              (fderiv ℝ U x (Complex.equivRealProdCLM w)) := by
  have hcurve := fun x hx => M.readingChart_curve_eq hv hbd hp' hδ hc hη i (x := x) (hOi hx)
  intro U F
  let r := combine (M.cover.reading hv (M.isFrame hbd hv)) p η i
  have hU : EqOn U (fun x => M.cover.readingChart i
      (M.point i (chartPoint (M.cover.chart i) x) (CR.rep r x))) O := fun x hx =>
    congrArg (M.cover.readingChart i) (hcurve x hx).2
  obtain ⟨hs, he⟩ := M.contDiffOn_of_section_equation hp hp' hb hreg r hO (fun x hx => (hOi hx).1)
    (fun x hx => (hcurve x hx).1)
    (fun x hx => hre _ (M.chartPoint_notMem_boundary hv (hOi hx).1))
    (fun x _ => ((hη i x).trans_lt hc).trans_le hδ.le_radius) heq
  refine ⟨hs.congr hU, fun x hx w => ?_⟩
  rw [(hU.eventuallyEq_of_mem (hO.mem_nhds hx)).fderiv_eq, hU hx]
  exact he x hx w

end CurveModel

end BorderedFloer.Strips

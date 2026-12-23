/-
Zeros of a model near the curve give curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLift
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedEast
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakEquation

/-!
# Zeros of a model as perturbations

Parameters and families at which the equations of a model hold, tending to the reference and to a
family of the curve, have maps that form a perturbation of the curve: these are continuous, have
the punctures and the boundary conditions, solve the equation on the deformed sources and near
east infinity are the curve times the exponential of something small.

## Main definitions

* `BorderedFloer.Strips.CurveModel.SolvesEquations`: the equations of the charts hold.

## Main results

* `BorderedFloer.Strips.CurveModel.solvesAt_curve`: where the equation of a chart holds the map
  solves that of a curve.
* `BorderedFloer.Strips.CurveModel.holomorphic_curve`: zeros solve the equation of a curve.
* `BorderedFloer.Strips.CurveModel.isPerturbationFamily_curve`: converging families.
* `BorderedFloer.Strips.CurveModel.isExpNear_curve`: nearby families near east infinity.
* `BorderedFloer.Strips.CurveModel.exists_isPerturbation`: converging zeros are perturbations.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear EuclideanHalfSpace DiscBranchedCover

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- In every chart the equation holds almost everywhere where the cut-off function is not
zero. -/
def SolvesEquations
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict strip, toC x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.lead i) (M.zero i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- An interior point off east infinity where the cut-off function of a chart is not zero lies in
the part of that chart. -/
theorem mem_weightPart_coord {i : Fin M.cover.size} {q : X} (hi : q ∈ (M.cover.chart i).source)
    (hnb : q ∉ (𝓡∂ 2).boundary X) (hqE : q ∉ E) (hψ : M.cover.psi i q ≠ 0) :
    Complex.equivRealProdCLM ((M.cover.chart i).toFun q) ∈ M.weightPart i := by
  let C := M.cover.chart i
  have hcp : chartPoint C (Complex.equivRealProdCLM (C.toFun q)) = q := M.chartPoint_coord hi
  refine ⟨⟨⟨?_, (M.coord_mem hi).2⟩, show chartPoint C _ ∉ E from hcp.symm ▸ hqE⟩,
    show M.cover.psi i (chartPoint C _) ≠ 0 from hcp.symm ▸ hψ⟩
  rw [mem_interior_strip_iff, show toC (Complex.equivRealProdCLM (C.toFun q)) = C.toFun q from
    ContinuousLinearEquiv.symm_apply_apply _ _]
  exact not_not.1 fun h => hnb ((C.mem_boundary_iff _ hi).2 h)

/-- **The punctures and the boundary conditions** of the map of a family with readings below a
change radius. -/
theorem curve_facts (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c) :
    (∀ q, M.curve η q = H.puncture ↔ q ∈ E) ∧
      ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
        ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨
          ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet) := by
  refine ⟨fun q => ?_, fun q hq => ?_⟩
  · by_cases hqP : q ∈ Pm ∪ Pp
    · rw [M.curve_of_puncture η hqP, ← M.centre_of_puncture hqP, M.isCentre.eq_puncture_iff]
    obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero hqP
    obtain ⟨he, hle⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc hη i hi
    rw [he]
    exact ⟨fun h => by_contra fun hqE =>
        M.point_ne_puncture hi hqE ((hle hψ).trans_le hδ.le_radius) h,
      fun hqE => M.point_of_east hi hqE _⟩
  · obtain ⟨hb, hn⟩ := hq
    obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero fun h => hn (.inl h)
    obtain ⟨he, hle⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc hη i hi
    have hco : (M.cover.chart i).toFun q = v q :=
      M.cover.coord_eq i ⟨q, M.cover.mem_nbhd hi, hb⟩ hi
    have hw := M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hi (subset_tsupport _ hψ)
    set w := M.cover.patch (M.cover.frameChange M.centre) η i q
    have hreal : (scalarEquiv w).im = 0 := by
      have hmem : w ∈ CR.realSubspace 1 := by
        rw [← hw, hco]
        rcases hv.boundary q hb (fun h => hn (.inl h)) with h | h
        · rw [show Complex.equivRealProdCLM (v q) = ((0 : ℝ), (v q).im) from Prod.ext h rfl]
          exact CR.rep_mem_left (F₀ := fun _ => CR.realSubspace 1)
            (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) _
        · rw [show Complex.equivRealProdCLM (v q) = ((1 : ℝ), (v q).im) from Prod.ext h rfl]
          exact CR.rep_mem_right (F₁ := fun _ => CR.realSubspace 1)
            (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) _
      exact CR.mem_realSubspace.1 hmem 0
    have hwr : ‖w‖ < M.radius := (hle hψ).trans_le hδ.le_radius
    rw [he]
    by_cases hE' : Disjoint (M.cover.nbhd i) E
    · obtain ⟨-, -, -, -, hA, hB⟩ := M.expMap_spec i hE' q hi _
        (mem_ball_zero_iff.2 ((M.norm_factor_mul hE' q w).trans_lt hwr))
      rw [point, if_pos hE']
      rcases hbd q ⟨hb, hn⟩ with ⟨hre, hu⟩ | ⟨hre, hu⟩
      · refine .inl ⟨hre, hA (M.isCentre.mem_alpha q hu) ?_⟩
        rw [SourceCover.readingFactor, if_pos hE', hco, hre, frame_one, one_mul, hreal]
      · refine .inr ⟨hre, hB (M.isCentre.mem_beta q hu) ?_⟩
        rw [SourceCover.readingFactor, if_pos hE', hco, hre, frame_zero, Complex.I_mul_re, hreal,
          neg_zero]
    · have hn' := M.cover.mem_nbhd hi
      obtain ⟨hs, -⟩ := M.norm_endChart_centre hE' hn'
      have hcu : M.centre q = u q :=
        M.isCentre.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hE') hn'
      rw [hcu] at hs
      rcases hbd q ⟨hb, hn⟩ with ⟨hre, hu⟩ | ⟨-, hu⟩
      · refine .inl ⟨hre, ?_⟩
        have hne : u q ≠ H.puncture := hcu ▸ M.centre_ne_puncture fun h => hn (.inr h)
        obtain ⟨a, ha⟩ := EastInfinity.exists_angle_of_mem_curves hs hne (.inl hu)
        obtain ⟨ht, -⟩ := M.east_value hE' hn' hwr
        rw [point, if_neg hE']
        refine .inr (mem_iUnion.2 ⟨Z.matching a, CurveOccupancy.mem_arc_of_polar
          (p := a) (H.endChart.map_target ht) ?_⟩)
        rw [H.endChart.right_inv ht, hcu, norm_mul, Complex.norm_exp, Complex.ofReal_mul,
          Complex.ofReal_exp]
        conv_lhs => rw [ha, show scalarEquiv w = (((scalarEquiv w).re : ℝ) : ℂ) from
          Complex.ext rfl (by simp [hreal])]
        ring
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        exact absurd hs (disjoint_left.1 (H.circle_spec.1 j).2 hj)

/-- **Where a zero solves the equation of a curve.**  For readings below a change radius and a
regular parameter with a projection over the strip, where on an open part under a chart the
equation of a family holds the map of the family is smooth and solves the equation of a curve on
the deformed source. -/
theorem solvesAt_curve (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : z.1 ∈ M.domain) (hreg : M.data.IsRegular z.1.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    {i : Fin M.cover.size} {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOi : O ⊆ M.weightPart i)
    (heq : ∀ᵐ x ∂volume.restrict O, TR.jetExpr (M.lead i) (M.zero i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0)
    {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqO : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) ∈ O) :
    SolvesAt H M.data (J z.1.1) z.1.2 (M.curve z.2) q := by
  intro e he a₀ ha₀ ht hpe
  subst hpe
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let C := M.cover.chart i
  let φ := M.cover.readingChart i
  have hcp : ∀ q ∈ C.source, chartPoint C (Complex.equivRealProdCLM (C.toFun q)) = q :=
    fun q hq => M.chartPoint_coord hq
  have hψ : M.cover.psi i (param e a₀) ≠ 0 := by
    have h := (hOi hqO).2
    rwa [mem_ofPred_eq, M.chartPoint_coord hq] at h
  have hval : ∀ q ∈ C.source, M.cover.psi i q ≠ 0 → M.curve z.2 q ∈ φ.source := fun q hq hq' => by
    obtain ⟨he', hle⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc hη i hq
    exact he' ▸ M.point_mem hq ((hle hq').trans_le hδ.le_radius)
  obtain ⟨hsm, heqn⟩ := M.contDiffOn_of_equation hv hbd hp hp' hδ hc hz hreg hre hη i hO hOi heq
  refine M.equation_param_of_reading (φ.mem_maximalAtlas_of_contMDiffOn
    (M.cover.contMDiffOn_readingChart i).1 (M.cover.contMDiffOn_readingChart i).2) he ha₀ ht hq
    z.1.2 (U := fun x => φ (M.curve z.2 (chartPoint C x))) ?_
    (hsm.contDiffAt (hO.mem_nhds hqO)) ?_ (heqn _ hqO)
  · filter_upwards [C.open_source.mem_nhds hq,
      (M.cover.psi i).contMDiff.continuous.continuousAt.eventually_ne hψ] with r hr hr'
    rw [hcp r hr, φ.left_inv (hval r hr hr')]
  · rw [hcp _ hq]
    exact φ.map_source (hval _ hq hψ)

/-- **Zeros solve the equation of a curve.**  For readings below a change radius and a regular
parameter with a projection over the strip, the map of a zero is smooth inside and solves the
equation of a curve on the deformed source, in the charts of the fixed one. -/
theorem holomorphic_curve (hE : E ⊆ (𝓡∂ 2).boundary X) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : z.1 ∈ M.domain) (hreg : M.data.IsRegular z.1.2)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform z.1.2 q).re ∈ Ioo (0 : ℝ) 1)
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x‖ ≤ c)
    (hzero : M.SolvesEquations hv hbd z) :
    ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
        let s := {a : ℂ | 0 < a.im ∧ ofComplex a ∈ e.target}
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (M.curve z.2 ∘ param e) s ∧ ∀ a ∈ s, ∀ w : ℂ,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.curve z.2 ∘ param e) a
              (pulledStructure (fun a => M.data.deform z.1.2 (param e a)) a w) =
            J z.1.1 (M.data.deform z.1.2 (param e a)).re (M.curve z.2 (param e a))
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.curve z.2 ∘ param e) a w) := by
  intro e he s
  suffices key : ∀ a ∈ s, SolvesAt H M.data (J z.1.1) z.1.2 (M.curve z.2) (param e a) from
    ⟨fun a ha => (key a ha e he a ha.1 ha.2 rfl).1.contMDiffWithinAt,
      fun a ha => (key a ha e he a ha.1 ha.2 rfl).2⟩
  intro a₀ ha₀
  have hnb : param e a₀ ∉ (𝓡∂ 2).boundary X := fun h => ha₀.1.ne' <| by
    have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨ha₀.1.le, ha₀.2⟩)).2 h
    rwa [coord_param e ⟨ha₀.1.le, ha₀.2⟩] at h1
  obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero fun h => hnb (hv.subset_boundary h)
  refine M.solvesAt_curve hv hbd hp hp' hδ hc hz hreg hre hη (M.isOpen_weightPart i) Subset.rfl ?_
    hi (M.mem_weightPart_coord hi hnb (fun h => hnb (hE h)) hψ)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun x hx => (M.of_mem_offEast hx.1).1.1) (hzero i),
    ae_restrict_mem (M.isOpen_weightPart i).measurableSet] with x h hx
  exact h (M.mem_target (M.of_mem_offEast hx.1).1) hx.2

/-- **Families near that of the curve are exponentially near it** at east infinity. -/
theorem isExpNear_curve (hdisj : Disjoint (Pm ∪ Pp) E) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) {η : ℕ → Fin M.cover.size → TR.StripSections 1 p}
    (hη : Tendsto η atTop (𝓝 η₀))
    (hle : ∀ n i x,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (η n) i) x‖ ≤ c) :
    IsExpNear H E u (fun n => M.curve (η n)) := by
  intro q hq ε hε
  have hqP : q ∉ Pm ∪ Pp := fun h => disjoint_left.1 hdisj h hq
  obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero hqP
  have hi' : ¬ Disjoint (M.cover.nbhd i) E := not_disjoint_iff.2 ⟨q, M.cover.mem_nbhd hi, hq⟩
  let L := fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
    M.cover.patch (M.cover.frameChange M.centre) a.1 i a.2
  have hL : ContinuousAt L (η₀, q) :=
    (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' i).continuousAt
      ((isOpen_univ.prod (M.cover.chart i).open_source).mem_nhds ⟨mem_univ _, hi⟩)
  have hd : Tendsto (fun a : ℕ × X =>
      scalarEquiv (L (η a.1, a.2)) - scalarEquiv (L (η₀, a.2))) (atTop ×ˢ 𝓝 q) (𝓝 0) := by
    have h := ((scalarEquiv.continuous.tendsto _).comp
      (hL.tendsto.comp ((hη.comp tendsto_fst).prodMk_nhds tendsto_snd))).sub
      ((scalarEquiv.continuous.tendsto _).comp
        (hL.tendsto.comp ((tendsto_const_nhds (x := η₀)).prodMk_nhds
          (tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 q) (𝓝 q)))))
    simpa using h
  have hsmall : ∀ᶠ r in 𝓝 q, M.cover.psi i r ≠ 0 :=
    (M.cover.psi i).contMDiff.continuous.continuousAt.eventually_ne hψ
  filter_upwards [hd.eventually (Metric.ball_mem_nhds 0 hε), tendsto_snd.eventually
    ((eventually_mem_set.2 ((M.cover.chart i).open_source.mem_nhds hi)).and hsmall)]
    with a hw ⟨has, hψa⟩
  obtain ⟨he, hle'⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc (hle a.1) i has
  obtain ⟨he₀, hle₀⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc hη₀ i has
  have hn := M.cover.mem_nbhd has
  obtain ⟨ht, -⟩ := M.east_value hi' hn ((hle' hψa).trans_le hδ.le_radius)
  obtain ⟨ht₀, -⟩ := M.east_value hi' hn ((hle₀ hψa).trans_le hδ.le_radius)
  refine ⟨_, mem_ball_zero_iff.1 hw, ?_, ?_⟩
  · rw [he, point, if_neg hi']
    exact H.endChart.map_target ht
  · rw [← congrFun hu a.2, he₀, he, point, if_neg hi', point, if_neg hi',
      H.endChart.right_inv ht, H.endChart.right_inv ht₀, mul_assoc, ← Complex.exp_add]
    simp [L]

/-- **Converging families are families of perturbations** of the curve: families with readings
below a change radius that tend to a family of the curve have continuous maps with its punctures
and boundary conditions, tending to it. -/
theorem isPerturbationFamily_curve (hE : E ⊆ (𝓡∂ 2).boundary X) (hV : V ∈ 𝓝 H.puncture)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    {z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hmem : ∀ n, (z n).1.1 ∈ U₀)
    (hle : ∀ n i x,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (z n).2 i) x‖ ≤ c)
    (hz : Tendsto (fun n => ((z n).1.2, (z n).2)) atTop (𝓝 (0, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀))) :
    IsPerturbationFamily H M.data V (J p₀) u Pm Pp (fun _ => E) (fun n => J (z n).1.1)
      (fun n => (z n).1.2) (fun n => M.curve (z n).2) where
  split := ⟨hV, M.split p₀ M.isOpen_params.2.1, fun n => M.split _ (hmem n)⟩
  tendsto_structure := hJ
  tendsto_param := (continuous_fst.tendsto _).comp hz
  tendsto q := by
    have h := (M.continuousAt_curve hv hbd hp hp' hδ hc hη₀ q).tendsto.comp
      ((((continuous_snd.tendsto _).comp hz).comp tendsto_fst).prodMk_nhds
        (tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 q) (𝓝 q)))
    rwa [hu] at h
  continuous n := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (x := q) (f := fun r => ((z n).2, r))
      (M.continuousAt_curve hv hbd hp hp' hδ hc (hle n) q)
      (continuous_const.prodMk continuous_id).continuousAt
  eq_of_puncture n q hq := M.curve_of_puncture _ hq
  eq_puncture_iff n := (M.curve_facts hv hbd hp' hδ hc (hle n)).1
  subset_boundary _ := hE
  boundary n := (M.curve_facts hv hbd hp' hδ hc (hle n)).2

/-- **Converging zeros are perturbations** of the curve, near east infinity the curve times the
exponential of something small. -/
theorem exists_isPerturbation (hE : E ⊆ (𝓡∂ 2).boundary X) (hdisj : Disjoint (Pm ∪ Pp) E)
    (hV : V ∈ 𝓝 H.puncture) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    (z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))
    (hmem : ∀ᶠ n in atTop, (z n).1.1 ∈ U₀)
    (hz : Tendsto (fun n => ((z n).1.2, (z n).2)) atTop (𝓝 (0, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀)))
    (hzero : ∀ n, M.SolvesEquations hv hbd (z n)) :
        ∃ N, IsPerturbation H M.data V (J p₀) u Pm Pp (fun _ => E)
            (fun n => J (z (n + N)).1.1) (fun n => (z (n + N)).1.2)
            (fun n => M.curve (z (n + N)).2) ∧
          IsExpNear H E u (fun n => M.curve (z (n + N)).2) := by
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hlim : Tendsto (fun n => (z n).2) atTop (𝓝 η₀) := (continuous_snd.tendsto _).comp hz
  have hb : Tendsto (fun n => (z n).1.2) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hz
  have hdom : ∀ᶠ n in atTop, (z n).1 ∈ M.domain :=
    hmem.and (hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hlim.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
        fun i x => (hη₀ i x).trans (le_max_left c 0))).and
      (hdom.and
        (hb.eventually (M.data.eventually_regular.and
          (M.data.eventually_re_deform_mem_Ioo hv)))))
  replace hN := fun n => hN (n + N) (Nat.le_add_left N n)
  have hle : ∀ n i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv))
      p (z (n + N)).2 i) x‖ ≤ c' := fun n i x => (hN n).1 i x
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hη₀' : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c' :=
    fun i x => ((hη₀ i x).trans (le_max_left c 0)).trans hc'.le
  refine ⟨N, {
    toIsPerturbationFamily := M.isPerturbationFamily_curve hv hbd hE hV hp hp' hδ hc'δ hη₀' hu
      (fun n => (hN n).2.1.1) hle (hz.comp hshift) (hJ.comp hshift)
    holomorphic := fun n => M.holomorphic_curve hv hbd hE hp hp' hδ hc'δ (hN n).2.1 (hN n).2.2.1
      (hN n).2.2.2 (hle n) (hzero _) }, ?_⟩
  exact M.isExpNear_curve hv hbd hdisj hp hp' hδ hc'δ hη₀' hu (hlim.comp hshift) hle

end BorderedFloer.Strips.CurveModel

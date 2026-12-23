/-
Nearby curves as nearby zeros of the equations of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CloseInSections
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.GluedZero
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.LiftEquation
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySection

/-!
# Nearby curves are nearby zeros

In a model at a curve the section of the curve is a zero of the equation of its structures.
Curves for structures tending to these, whose projections are deformations by parameters tending
to zero and whose values converge to the curve, are eventually the maps of zeros of the equations
of their structures, and these zeros converge to that of the curve in the norm of the sections.

## Main results

* `BorderedFloer.Strips.CurveModel.gluedMap_curveSection_eq_zero`: the zero of the curve.
* `BorderedFloer.Strips.CurveModel.exists_nearby_zeros`: the zeros of nearby curves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Where the weight of a chart does not vanish the reading of a family is its value in the frame
of the chart. -/
theorem rep_weightPart (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp : p ≠ ⊤)
    (η : Fin M.cover.size → TR.StripSections 1 p) {i : Fin M.cover.size} {z : ℝ × ℝ}
    (hz : z ∈ M.weightPart i) :
    let q := chartPoint (M.cover.chart i) z
    q ∈ (M.cover.chart i).source ∧ q ∉ E ∧
      CR.rep (combine (M.cover.reading hv hL) p η i) z =
        M.cover.patch (M.cover.frameChange M.centre) η i q := by
  obtain ⟨hzs, hq, hqE⟩ := M.of_mem_offEast hz.1
  refine ⟨hq, hqE, ?_⟩
  rw [← M.patch_eq_rep hv hp hL η hq (subset_tsupport _ hz.2), (M.chartPoint_mem hzs).2,
    ContinuousLinearEquiv.apply_symm_apply]

/-- A section whose readings vanish vanishes. -/
theorem eq_zero_of_reading (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp2 : 2 < p) (hp : p ≠ ⊤)
    (η : (M.cover.system hv hL).sections p)
    (h0 : combine (M.cover.reading hv hL) p η.1 = 0) : η = 0 :=
  Subtype.ext <| funext fun j => by
    rw [← GluingSystem.pullSection_reading hp2 hp (M.cover.isProduct_reading hv hL) η j, h0,
      Pi.zero_apply, map_zero]
    rfl

/-- **The curve is a zero.**  The glued equation of the structures of the curve vanishes at its
section in a model in whose flat charts the exponential maps invert the readings of the curve. -/
theorem gluedMap_curveSection_eq_zero (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hexp : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
      M.expMap i (M.cover.readingChart i (M.centre q))
        (flatDifference M.system (M.cover.readingChart i) (M.centre q) (u q)) =
          M.cover.readingChart i (u q))
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') (ξ : Fin M.cover.size → TR.StripSections 1 p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∉ E →
      M.cover.patch (M.cover.frameChange M.centre) ξ i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius) :
    gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.gluing h.isStripMap hL') (M.pathLead Js) (M.pathZero Js) (0, ξ) = 0 := by
  have hv := h.isStripMap
  have hL := M.isFrame h.boundary hv
  refine M.cover.gluedMap_eq_zero_of_forall hv hL hL' hp2 hp
    (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure ⟨_, hJ⟩)) hdom fun i => ?_
  refine (M.ae_jetExpr_eq_zero_of_lift (u' := u) (Φ := id) hv hJ h
    M.data.eventually_regular.self_of_nhds
    ((M.data.eventually_exists_adapted hv).self_of_nhds.imp fun _ hC => hC.1) isOpen_univ
    continuousOn_id Function.injective_id.injOn (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)
    (fun _ _ => Iff.rfl)
    (fun r _ _ => by rw [M.data.deform_zero]; rfl)
    h.boundary (h.punctures.1.subset subset_union_right) M.isOpen_params.2.2.2 ξ i
    fun z hz _ => ?_).mono fun z hz h1 h2 => hz h1 h2 (mem_univ _)
  obtain ⟨hq, hqE, hrep⟩ := M.rep_weightPart hv hL hp ξ hz
  obtain ⟨-, c, hc, hle⟩ := hdom.2 i
  refine ⟨(hle z).trans_lt hc, ?_⟩
  rw [hrep, hξ i _ hq hqE, id_eq]
  exact M.point_reading hq hqE (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hq))
    (fun he => hqE ((h.eq_puncture_iff _).1 he)) fun hi => hexp i hi _ (M.cover.mem_nbhd hq)

variable {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter}
  {Φ : ∀ n, X → Xn n}

/-- **Nearby curves are nearby zeros.**  Curves for structures tending to those of the curve,
whose projections are deformations by parameters tending to zero and whose values converge to it,
are eventually the maps of zeros of the equations of their structures.  If the derivative in the
sections at the zero `ξ` of the curve has finite-dimensional kernel and closed range, these zeros
tend to it with their parameters in the norm of the sections. -/
theorem exists_nearby_zeros (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJlim : Tendsto (fun n => (⟨_, hJn n⟩ : H.structuresSplitOver V)) atTop (𝓝 ⟨_, hJ⟩))
    (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
      Φ n '' E = En n ∧ (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') (M.pathLead Js) (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D)) :
    ∃ η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, M.curve (η n).1 = (fun q => un n (Φ n q)) ∧
        gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
          (M.cover.gluing h.isStripMap hL') (M.pathLead (Jn n)) (M.pathZero (Jn n))
          (b n, (η n).1) = 0) ∧
      Tendsto (fun n => (b n, η n)) atTop (𝓝 (0, ξ)) := by
  have hv := h.isStripMap
  have hL := M.isFrame h.boundary hv
  obtain ⟨η, hη, hsup⟩ := M.exists_nearby_sections h hV hJ hsep hE hJn hn hb hΦ hlim hδ hη₀ hclose
    hp2 hp ξ hξ
  have hsup' : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
      ‖CR.rep (combine (M.cover.reading hv hL) p ((η n).1 - ξ.1) i) z‖ ≤ m :=
    fun m hm => (hsup m hm).mono fun n hn' i => (hn' i).2
  obtain ⟨c, hc, hle⟩ := eventually_readings_le hdom hsup'
  have hzero : ∀ᶠ n in atTop,
      gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') (M.pathLead (Jn n))
        (M.pathZero (Jn n)) (b n, (η n).1) = 0 := by
    filter_upwards [hη, hle, hΦ, hb.eventually M.data.eventually_regular,
      hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2)]
      with n hn' hlen ⟨hh, hm, hP, hEn, hside, hvn⟩ hreg hada hbn
    refine M.cover.gluedMap_eq_zero_of_forall hv hL hL' hp2 hp
      (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure ⟨_, hJn n⟩))
      (mem_gluedDomain_of_bound hbn hc hlen) fun i => ?_
    refine (M.ae_jetExpr_eq_zero_of_lift hv (hJn n) (hn n) hreg (hada.imp fun _ hC => hC.1)
      isOpen_univ hh.continuous.continuousOn hh.injective.injOn
      (fun r _ => ⟨hm ▸ hh.injective.mem_set_image, hP ▸ hh.injective.mem_set_image⟩)
      (fun r _ => hside r) (fun r _ => hvn r) h.boundary
      (h.punctures.1.subset subset_union_right) hbn _ i fun z hz _ => ?_).mono
        fun z hz h1 h2 => hz h1 h2 (mem_univ _)
    obtain ⟨hq, hqE, hrep⟩ := M.rep_weightPart hv hL hp (η n).1 hz
    refine ⟨(hlen i z).trans_lt (hc i), ?_⟩
    rw [hrep]
    exact ((hn'.2 i _ hq).2 hqE).2
  refine ⟨η, hη.and hzero |>.mono fun n hn' => ⟨hn'.1.1, hn'.2⟩, hb.prodMk_nhds ?_⟩
  exact M.isContinuousStripFamily_structures.tendsto_sections_of_gluedMap_eq_zero hp2 hp
    isOpen_univ M.isOpen_params.2.2.1 (M.eq_zero_of_reading hv hL hp2 hp) (J₀ := ⟨_, hJ⟩)
    (mem_univ _) hdom
    (M.gluedMap_curveSection_eq_zero h hJ (fun i hi q hq => by
      obtain ⟨hs, -, hz⟩ := hclose i hi q (subset_closure hq)
      have h4 := (hz _ (by rw [sub_self, norm_zero]; exact hη₀)).2.2.2
      rwa [(M.cover.readingChart i).left_inv hs] at h4) hp2 hp hL' ξ.1
      (fun i q hq _ => hξ i q hq) hdom)
    D hD hrange hJlim hb hsup' hzero

end BorderedFloer.Strips.CurveModel

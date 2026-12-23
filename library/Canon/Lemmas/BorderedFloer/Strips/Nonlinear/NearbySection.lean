/-
Nearby curves as small sections of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySmooth
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbyValues

/-!
# Nearby curves as sections

A map of the source with the smoothness, punctures, boundary values and decay at the ends of a
curve, whose values stay in the charts of a model, is the map of a section: its readings are
smooth, also across the punctures at east infinity, real on the edges and decay exponentially at
the ends.  Where it is a curve moved by an injective continuous map over a deformed projection it
has these properties.  Late terms of a sequence of such maps converging to the curve of the model
so give sections, whose readings tend to those of the curve uniformly.

## Main definitions

* `BorderedFloer.Strips.IsCurveLikeAt`: the properties of a curve at one point of the source.

## Main results

* `BorderedFloer.Strips.CurveModel.contDiffOn_east_reading`: smoothness across east infinity.
* `BorderedFloer.Strips.IsSimpleCurve.isCurveLikeAt_of_lift`: moved curves.
* `BorderedFloer.Strips.CurveModel.exists_section_of_map`: one map.
* `BorderedFloer.Strips.CurveModel.exists_nearby_sections_of_maps`: late terms of maps.
* `BorderedFloer.Strips.CurveModel.exists_nearby_sections`: late terms of curves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Two points near the puncture on rays of arcs whose quotient turns by less than the gap lie on
one ray. -/
theorem FlatSystem.log_quotient_im (e : FlatSystem H) {a z : H.Surface}
    (ha : a ∈ H.endChart.source) (hz : z ∈ H.endChart.source) (han : a ≠ H.puncture)
    (hzn : z ≠ H.puncture) (haA : a ∈ H.alphaSet ∪ H.betaSet) (hzA : z ∈ H.alphaSet ∪ H.betaSet)
    (h : |(Complex.log (H.endChart z / H.endChart a)).im| < e.gap) :
    (Complex.log (H.endChart z / H.endChart a)).im = 0 := by
  obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves hz hzn hzA
  obtain ⟨q, hq⟩ := EastInfinity.exists_angle_of_mem_curves ha han haA
  have hne := FlatSystem.endChart_ne_zero ha han
  have hne' := FlatSystem.endChart_ne_zero hz hzn
  set L := Complex.log (H.endChart z / H.endChart a)
  have hL : Complex.exp L = Complex.exp
      ((Real.log ‖H.endChart z‖ - Real.log ‖H.endChart a‖ : ℝ) +
        ((H.angle p - H.angle q : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_log (div_ne_zero hne' hne), Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_sub, Real.exp_log (norm_pos_iff.2 hne'), Real.exp_log (norm_pos_iff.2 hne)]
    conv_lhs => rw [hp, hq]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hL
  have him : L.im = H.angle p - H.angle q + m * (2 * Real.pi) := by simp [hm]
  rw [him] at h ⊢
  exact e.gap_spec p q m h

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- At the point `q` the map `f` has the properties of a curve over `v` with the punctures
`Pm`, `Pp` and `E`: it is smooth off them, takes the puncture exactly at those at east infinity,
keeps to the curves on the edges and decays exponentially at the ends. -/
structure IsCurveLikeAt (v : X → ℂ) (Pm Pp E : Set X) (f : X → H.Surface) (q : X) : Prop where
  /-- It is smooth off the punctures. -/
  smooth : q ∉ Pm ∪ Pp ∪ E → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f q
  /-- It takes the puncture at east infinity alone. -/
  puncture : f q = H.puncture ↔ q ∈ E
  /-- On the edges it is on the curves. -/
  boundary : q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E) →
    ((v q).re = 1 ∧ f q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ f q ∈ H.betaSet)
  /-- At the ends it is continuous. -/
  continuousAt : q ∈ Pm ∪ Pp → ContinuousAt f q
  /-- At the ends it decays exponentially with its differential. -/
  decay : q ∈ Pm ∪ Pp → ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) →
    EqOn c.toFun v c.source → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    (∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ StripCover.closedStrip, R < ε * w.im →
      w ∈ c.target ∧ c.invFun w ∈ N) →
    ((ε = 1 → q ∈ Pp) ∧ (ε = -1 → q ∈ Pm)) →
    ∀ b' : OpenPartialHomeomorph H.Surface ℂ, IsFlatChart H b' → f q ∈ b'.source →
    let g := fun a : ℝ × ℝ => b' (f (c.invFun (Complex.equivRealProdCLM.symm a)))
    b' (f q) = 0 ∧ ∃ R : ℝ, ∃ δ > 0, ∃ K : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      f (c.invFun (Complex.equivRealProdCLM.symm a)) ∈ b'.source ∧
        DifferentiableWithinAt ℝ g HeegaardFloer.strip a ∧
        ‖g a‖ ≤ K * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ g HeegaardFloer.strip a‖ ≤ K * Real.exp (-δ * |a.2|)

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {J' : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm' Pp' E' : Set X'} {u' : X' → H.Surface}
  {v' : X' → ℂ} {Φ : X → X'}

/-- **Moved curves.**  On an open part a curve moved by an injective continuous map over a
deformed projection has the properties of a curve over the projection. -/
theorem IsSimpleCurve.isCurveLikeAt_of_lift [BorderedRiemannSurface X] [CompactSpace X]
    (h' : IsSimpleCurve H J' x' y' ρ' Pm' Pp' E' u' v')
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hv : IsStripMap v Pm Pp) (D : DeformationData v ι κ) {b : D.Parameter}
    (hadapt : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {O : Set X} (hO : IsOpen O) (hΦ : ContinuousOn Φ O) (hinj : InjOn Φ O)
    (hends : ∀ r ∈ O, (Φ r ∈ Pm' ↔ r ∈ Pm) ∧ (Φ r ∈ Pp' ↔ r ∈ Pp))
    (hEiff : ∀ r ∈ O, Φ r ∈ E' ↔ r ∈ E)
    (hside : ∀ r ∈ O, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ O, r ∉ Pm ∪ Pp → v' (Φ r) = D.deform b r) {f : X → H.Surface}
    (hf : ∀ r ∈ O, f r = u' (Φ r)) {q : X} (hq : q ∈ O) :
    IsCurveLikeAt v Pm Pp E f q := by
  have := h'.source.1
  have := h'.source.2
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hev : f =ᶠ[𝓝 q] fun r => u' (Φ r) := eventually_of_mem (hO.mem_nhds hq) hf
  have hnot : q ∉ Pm ∪ Pp ∪ E → Φ q ∉ Pm' ∪ Pp' ∪ E' := fun ha h1 =>
    ha (h1.imp (fun h2 => h2.imp (hends q hq).1.1 (hends q hq).2.1) (hEiff q hq).1)
  refine ⟨fun ha => ((h'.contMDiffAt_surface hJ' (hnot ha)).comp q
    (D.contMDiffAt_of_lift hv h'.isStripMap hadapt hO hΦ hinj hends hside hvΦ hq
      fun h1 => ha (.inl h1))).congr_of_eventuallyEq hev, ?_, fun hb => ?_, fun _ => ?_,
    fun hqP c hc hcv ε hε hhigh hsd b' hb' hqb => ?_⟩
  · rw [hf q hq, h'.eq_puncture_iff]
    exact hEiff q hq
  · have hnP : q ∉ Pm ∪ Pp := fun h1 => hb.2 (.inl h1)
    have hre : (v' (Φ q)).re = (v q).re := by
      rw [hvΦ q hq hnP, D.deform_of_mem_boundary b hb.1, re_heightShift]
    rw [hf q hq, ← hre]
    exact h'.boundary (Φ q) ⟨(hside q hq).2 hb.1, hnot hb.2⟩
  · exact ((h'.continuous.1.continuousAt).comp (hΦ.continuousAt (hO.mem_nhds hq))).congr
      hev.symm
  · obtain ⟨h0, R, δ, hδ, K, hK⟩ := h'.exists_transport_bounds D hJ' hv hO hΦ hinj hends hvΦ hf
      hq hqP c hc hcv hε hhigh hsd hb' hqb
    exact ⟨h0, R, δ, hδ, K, fun a ha haR => ⟨(hK a ha haR).2.1,
      (hK a ha haR).2.2.1.differentiableWithinAt (by simp), (hK a ha haR).2.2.2⟩⟩

namespace CurveModel

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) [CompactSpace X] [BorderedRiemannSurface X]

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- **Small readings at east infinity are logarithms** of quotients in the slit plane, turning by
less than the gap. -/
theorem east_reading_log {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {q : X}
    (hq : q ∈ M.cover.nbhd i) (hqE : q ∉ E) {z : H.Surface} (hz : z ∈ H.endChart.source)
    (hzn : z ≠ H.puncture)
    (hlt : ‖M.cover.fibreReading M.system M.centre i q z‖ < M.radius) :
    let w := H.endChart z / H.endChart (M.centre q)
    M.centre q = u q ∧ u q ∈ H.endChart.source ∧ H.endChart (M.centre q) ≠ 0 ∧
      M.cover.fibreReading M.system M.centre i q z = scalarEquiv.symm (Complex.log w) ∧
      w ∈ Complex.slitPlane ∧ |(Complex.log w).im| < M.system.gap := by
  have hne := not_disjoint_iff_nonempty_inter.1 hi
  have hc0 := M.isCentre.eqOn_east i hne hq
  have hus := (M.cover.image_east i hne hq).1
  have hc := FlatSystem.endChart_ne_zero (hc0 ▸ hus) (M.centre_ne_puncture hqE)
  have hread := M.east_spec.2.2.2.2 i hi q hq (M.centre_ne_puncture hqE) z
  rw [hread, norm_scalarEquiv_symm] at hlt
  have him := (Complex.abs_im_le_norm _).trans_lt hlt
  refine ⟨hc0, hus, hc, hread, Complex.mem_slitPlane_iff_arg.2 ⟨fun ha => ?_, div_ne_zero
    (FlatSystem.endChart_ne_zero hz hzn) hc⟩, him.trans M.east_spec.1⟩
  rw [Complex.log_im, ha, abs_of_pos Real.pi_pos] at him
  exact (him.trans M.east_spec.2.1).false

omit [CompactSpace X] in
open scoped Classical in
/-- **Readings at east infinity are smooth**, continued across the punctures by holomorphic
functions of the coordinate. -/
theorem contDiffOn_east_reading (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    {i : Fin M.cover.size} (hi : ¬ Disjoint (M.cover.nbhd i) E) {f : X → H.Surface}
    (hf : ∀ a ∈ (M.cover.chart i).source, a ∉ E → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f a ∧
      f a ∈ H.endChart.source ∧ f a ≠ H.puncture ∧
      ‖M.cover.fibreReading M.system M.centre i a (f a)‖ < M.radius)
    {r : X → ℝ} {d : X → ℂ → ℂ}
    (hnearE : ∀ q ∈ E, q ∈ M.cover.nbhd i → 0 < r q ∧ DifferentiableOn ℂ (d q) (ball 0 (r q)) ∧
      ∀ a ∈ (M.cover.chart i).source, ‖levelCoord v (v q) a‖ < r q → a ≠ q →
        M.cover.fibreReading M.system M.centre i a (f a) =
          scalarEquiv.symm (d q (levelCoord v (v q) a))) :
    ContDiffOn ℝ ∞ (fun a => if (M.cover.chart i).invFun (toC a) ∈ E then
        scalarEquiv.symm (d ((M.cover.chart i).invFun (toC a)) 0)
      else M.cover.fibreReading M.system M.centre i ((M.cover.chart i).invFun (toC a))
        (f ((M.cover.chart i).invFun (toC a)))) (toC ⁻¹' (M.cover.chart i).target) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hv := h.isStripMap
  set g : X → Fin 1 → ℂ := fun q => if q ∈ E then scalarEquiv.symm (d q 0)
    else M.cover.fibreReading M.system M.centre i q (f q) with hg
  set c := M.cover.chart i
  set π := fun a : ℝ × ℝ => c.invFun (toC a)
  have hπ : ∀ a ∈ toC ⁻¹' c.target, π a ∈ c.source := fun a ha => c.map_target' ha
  intro a ha
  have hπs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ π (toC ⁻¹' c.target) a :=
    ((contMDiffOn_stripChart_symm hv c (M.cover.disjoint_source i)).comp
      toC.contDiff.contMDiff.contMDiffOn fun a ha => ha) a ha
  have hπc : Tendsto π (𝓝[toC ⁻¹' c.target] a) (𝓝 (π a)) := hπs.continuousWithinAt.tendsto
  by_cases hqE : π a ∈ E
  · set q := π a with hq_def
    have hqn := M.cover.mem_nbhd (hπ a ha)
    obtain ⟨hr, hd, hform⟩ := hnearE q hqE hqn
    have hco : EqOn c.toFun v c.source :=
      M.cover.coord_eq i ⟨q, hqn, h.punctures.2.1 (.inr hqE)⟩
    set ζ : ℝ × ℝ → ℂ := fun b => -Complex.I * (toC b - v q)
    have hζ : ∀ b ∈ toC ⁻¹' c.target, levelCoord v (v q) (π b) = ζ b := fun b hb => by
      rw [levelCoord, ← hco (hπ b hb), c.right_inv' hb]
    have hζ0 : ζ a = 0 := by rw [← hζ a ha, ← hq_def, levelCoord, sub_self, mul_zero]
    have hζs : ContDiff ℝ ∞ ζ := contDiff_const.mul (toC.contDiff.sub contDiff_const)
    have hev : ∀ᶠ b in 𝓝[toC ⁻¹' c.target] a,
        g (π b) = scalarEquiv.symm (d q (ζ b)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hζs.continuous.norm.continuousAt.eventually_lt continuousAt_const
          (show ‖ζ a‖ < r q by rw [hζ0, norm_zero]; exact hr))] with b hb hlt
      by_cases hbE : π b ∈ E
      · have he : π b = q := M.cover.puncture_single i ⟨.inr hbE, M.cover.mem_nbhd (hπ b hb)⟩
          ⟨.inr hqE, hqn⟩
        rw [← hζ b hb, he, levelCoord, sub_self, mul_zero, hg]
        exact if_pos hqE
      · rw [← hζ b hb]
        simp only [hg, if_neg hbE]
        exact hform _ (hπ b hb) (by rwa [hζ b hb]) fun he => hbE (he ▸ hqE)
    have hds : ContDiffAt ℝ ∞ (d q) (ζ a) :=
      ((hd.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (by
        rw [hζ0]
        exact mem_ball_self hr))).restrict_scalars ℝ
    exact (scalarEquiv.symm.contDiff.contDiffAt.comp a
      (hds.comp a hζs.contDiffAt)).contDiffWithinAt.congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin ha)
  · have hbE : ∀ᶠ b in 𝓝[toC ⁻¹' c.target] a, π b ∉ E :=
      hπc.eventually ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.mem_nhds
        hqE)
    obtain ⟨hfa, hs, hn0, hlt⟩ := hf _ (hπ a ha) hqE
    obtain ⟨-, hus, hc, -, hsl, -⟩ :=
      M.east_reading_log hi (M.cover.mem_nbhd (hπ a ha)) hqE hs hn0 hlt
    have hchart : ∀ {w : X → H.Surface}, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ w (π a) →
        w (π a) ∈ H.endChart.source →
        ContDiffWithinAt ℝ ∞ (fun b => H.endChart (w (π b))) (toC ⁻¹' c.target) a :=
      fun hw hws => contMDiffWithinAt_iff_contDiffWithinAt.1
        ((((contMDiffOn_endChart H).1.contMDiffAt
          (H.endChart.open_source.mem_nhds hws)).comp _ hw).comp_contMDiffWithinAt a hπs)
    have hquot := (hchart hfa hs).mul
      ((hchart (M.isCentre.smooth _ hqE) (by
        rw [M.isCentre.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi)
          (M.cover.mem_nbhd (hπ a ha))]
        exact hus)).inv hc)
    have hev : ∀ᶠ b in 𝓝[toC ⁻¹' c.target] a, g (π b) = scalarEquiv.symm
        (Complex.log (H.endChart (f (π b)) * (H.endChart (M.centre (π b)))⁻¹)) := by
      filter_upwards [hbE, self_mem_nhdsWithin] with b hb hbt
      simp only [hg, if_neg hb]
      obtain ⟨-, hs', hn', hlt'⟩ := hf _ (hπ b hbt) hb
      exact (M.east_reading_log hi (M.cover.mem_nbhd (hπ b hbt)) hb hs' hn' hlt').2.2.2.1
    rw [div_eq_mul_inv] at hsl
    have hlog : ContDiffAt ℝ ∞ (fun z => scalarEquiv.symm (Complex.log z))
        (H.endChart (f (π a)) * (H.endChart (M.centre (π a)))⁻¹) :=
      scalarEquiv.symm.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hsl).restrict_scalars ℝ)
    refine ContDiffWithinAt.congr_of_eventuallyEq ?_ hev (hev.self_of_nhdsWithin ha)
    exact ContDiffAt.comp_contDiffWithinAt (g := fun z => scalarEquiv.symm (Complex.log z))
      (f := fun b => H.endChart (f (π b)) * (H.endChart (M.centre (π b)))⁻¹) a hlog hquot

open scoped Classical in
/-- **A map as a section.**  A map with the properties of a curve whose values are in the charts,
inverted by the exponential maps and with small logarithms at east infinity, and near each
puncture there read by holomorphic functions, is the map of the section with these readings. -/
theorem exists_section_of_map (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {f : X → H.Surface} (hf : ∀ q, IsCurveLikeAt v Pm Pp E f q)
    (hflat : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
      let c := M.cover.readingChart i
      f q ∈ c.source ∧ (M.centre q, f q) ∈ M.system.domain ∧
        M.expMap i (c (M.centre q)) (flatDifference M.system c (M.centre q) (f q)) = c (f q))
    (heast : ∀ i, ¬ Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i, q ∉ E →
      f q ∈ H.endChart.source ∧
        ‖M.cover.fibreReading M.system M.centre i q (f q)‖ < M.radius)
    {r : X → ℝ} {d : X → ℂ → ℂ}
    (hnearE : ∀ i, ∀ q ∈ E, q ∈ M.cover.nbhd i → 0 < r q ∧
      DifferentiableOn ℂ (d q) (ball 0 (r q)) ∧
      (∀ z ∈ ball (0 : ℂ) (r q), z.im = 0 → (d q z).im = 0) ∧
      ∀ a ∈ (M.cover.chart i).source, ‖levelCoord v (v q) a‖ < r q → a ≠ q →
        M.cover.fibreReading M.system M.centre i a (f a) =
          scalarEquiv.symm (d q (levelCoord v (v q) a)))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤) :
    ∃ η : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      M.curve η.1 = f ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) η.1 i q =
          if q ∈ E then scalarEquiv.symm (d q 0)
          else M.cover.fibreReading M.system M.centre i q (f q) := by
  have hv := h.isStripMap
  have hnE : ∀ a, a ∉ E → f a ≠ H.puncture := fun a ha he => ha ((hf a).puncture.1 he)
  have hsmooth : ∀ a ∉ Pm ∪ Pp ∪ E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f a :=
    fun a ha => (hf a).smooth ha
  set g : Fin M.cover.size → X → Fin 1 → ℂ := fun i q =>
    if q ∈ E then scalarEquiv.symm (d q 0)
    else M.cover.fibreReading M.system M.centre i q (f q) with hg
  have hflatg : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
      g i q = M.cover.fibreReading M.system M.centre i q (f q) := fun i hi q hq =>
    if_neg (disjoint_left.1 hi hq)
  obtain ⟨η, hη⟩ := M.cover.exists_section_of_fields hv (M.isFrame h.boundary hv) (g := g)
    (fun i j q hqi hqj => by
      by_cases hqE : q ∈ E
      · obtain rfl := M.cover.puncture_unique q (.inr hqE) i j (M.cover.mem_nbhd hqi)
          (M.cover.mem_nbhd hqj)
        simp
      · simp only [hg, if_neg hqE]
        exact SourceCover.frameChange_fibreReading (M.mapsTo_centre i (M.cover.mem_nbhd hqi))
          (M.mapsTo_centre j (M.cover.mem_nbhd hqj)) (M.centre_ne_puncture hqE) _)
    (fun i => by
      set c := M.cover.chart i
      set π := fun a : ℝ × ℝ => c.invFun (toC a)
      have hπ : ∀ a ∈ toC ⁻¹' c.target, π a ∈ c.source := fun a ha => c.map_target' ha
      have hfree : ∀ q ∈ c.source, q ∉ E → q ∉ Pm ∪ Pp ∪ E := fun q hq hqE h1 =>
        h1.elim (disjoint_left.1 (M.cover.disjoint_source i) hq) hqE
      by_cases hi : Disjoint (M.cover.nbhd i) E
      · refine (M.isCentre.contDiffOn_reading_of (e := M.system) hv hi
          (fun q hq => hsmooth q (hfree q hq (disjoint_left.1 hi (M.cover.mem_nbhd hq))))
          fun q hq => ⟨M.mapsTo_centre i hq, (hflat i hi q hq).2.1⟩).congr fun a ha => ?_
        exact hflatg i hi _ (M.cover.mem_nbhd (hπ a ha))
      exact M.contDiffOn_east_reading h hi (f := f)
        (fun q hq hqE => ⟨hsmooth q (hfree q hq hqE),
          (heast i hi q (M.cover.mem_nbhd hq) hqE).1, hnE q hqE,
          (heast i hi q (M.cover.mem_nbhd hq) hqE).2⟩)
        fun q hq hqi => ⟨(hnearE i q hq hqi).1, (hnearE i q hq hqi).2.1,
          (hnearE i q hq hqi).2.2.2⟩)
    (fun i q hq hb => by
      have hn := M.cover.mem_nbhd hq
      by_cases hqE : q ∈ E
      · obtain ⟨hr, -, hreal, -⟩ := hnearE i q hqE hn
        simp only [hg, if_pos hqE]
        intro l
        rw [scalarEquiv_symm_apply]
        exact hreal 0 (mem_ball_self hr) Complex.zero_im
      have hnP : q ∉ Pm ∪ Pp := disjoint_left.1 (M.cover.disjoint_source i) hq
      have hfree : q ∉ Pm ∪ Pp ∪ E := fun h1 => h1.elim hnP hqE
      have hsets : ((v q).re = 1 ∧ u q ∈ H.alphaSet ∧ f q ∈ H.alphaSet) ∨
          ((v q).re = 0 ∧ u q ∈ H.betaSet ∧ f q ∈ H.betaSet) := by
        rcases h.boundary q ⟨hb, hfree⟩ with h1 | h1 <;>
          rcases (hf q).boundary ⟨hb, hfree⟩ with h2 | h2
        · exact .inl ⟨h1.1, h1.2, h2.2⟩
        · exact absurd (h1.1.symm.trans h2.1) one_ne_zero
        · exact absurd (h1.1.symm.trans h2.1) zero_ne_one
        · exact .inr ⟨h1.1, h1.2, h2.2⟩
      simp only [hg, if_neg hqE]
      by_cases hi : Disjoint (M.cover.nbhd i) E
      · refine SourceCover.fibreReading_real hb hq (M.mapsTo_centre i hn) (hflat i hi q hn).2.1 ?_
        exact hsets.imp (fun h1 => ⟨h1.1, M.isCentre.mem_alpha q h1.2.1, h1.2.2⟩)
          fun h1 => ⟨h1.1, M.isCentre.mem_beta q h1.2.1, h1.2.2⟩
      · obtain ⟨hc0, hus, -, hread, -, hgap⟩ := M.east_reading_log hi hn hqE
          (heast i hi q hn hqE).1 (hnE q hqE) (heast i hi q hn hqE).2
        rw [hc0] at hgap hread
        have hA : u q ∈ H.alphaSet ∪ H.betaSet ∧ f q ∈ H.alphaSet ∪ H.betaSet :=
          hsets.elim (fun h1 => ⟨.inl h1.2.1, .inl h1.2.2⟩) fun h1 => ⟨.inr h1.2.1, .inr h1.2.2⟩
        intro l
        rw [hread, scalarEquiv_symm_apply]
        exact M.system.log_quotient_im hus (heast i hi q hn hqE).1
          (fun he => hqE ((h.eq_puncture_iff q).1 he)) (hnE q hqE) hA.1 hA.2 hgap)
    (fun i q hq hqi => by
      set c := M.cover.chart i
      have hi : Disjoint (M.cover.nbhd i) E := disjoint_left.2 fun a ha haE => by
        obtain rfl : a = q := M.cover.puncture_single i ⟨.inr haE, ha⟩ ⟨.inl hq, hqi⟩
        exact disjoint_left.1 h.punctures.2.2.2 hq haE
      have hbc := M.cover.isFlatChart_readingChart hi
      have hcv := M.cover.coord_eq i ⟨q, hqi, hv.subset_boundary hq⟩
      have hus := M.cover.mapsTo_readingChart i hqi
      obtain ⟨ε, hε, hsd, hhigh, hfar⟩ := M.cover.exists_end_side hv hq hqi
      obtain ⟨hb0, R₁, δ, hδ, K, hK⟩ := (hf q).decay hq c (M.cover.disjoint_source i) hcv ε hε
        hhigh hsd _ hbc (hflat i hi q hqi).1
      obtain ⟨hb0', -⟩ := h.exists_reading_bounds hJ hq c (M.cover.disjoint_source i) hcv hε hhigh
        hbc hus
      have hfq : f q = u q :=
        (M.cover.readingChart i).injOn (hflat i hi q hqi).1 hus (hb0.trans hb0'.symm)
      obtain ⟨R₂, δ', hδ', D, hD⟩ := M.isCentre.exists_reading_bounds_of (e := M.system)
        (f := f) hi hq hqi hfq ((hf q).continuousAt hq) hb0' hhigh ⟨R₁, δ, hδ, K, hK⟩
      obtain ⟨R, hR⟩ := hfar R₂
      refine ⟨δ', hδ', R, D, fun a ha haR hT => ?_⟩
      obtain ⟨-, -, h1, h2⟩ := hD a ha (hR a hT haR)
      have heq : ∀ b, toC b ∈ c.target → g i (c.invFun (toC b)) =
          M.cover.fibreReading M.system M.centre i (c.invFun (toC b))
            (f (c.invFun (toC b))) := fun b hb =>
        hflatg i hi _ (M.cover.mem_nbhd (c.map_target' hb))
      have hnear : toC ⁻¹' c.target ∈ 𝓝[HeegaardFloer.strip] a := by
        refine mem_of_superset (inter_mem_nhdsWithin _ ((c.open_region.preimage
          toC.continuous).mem_nhds (c.target_eq.subset hT).1)) fun b hb => ?_
        exact c.target_eq.symm.subset ⟨hb.2, by
          simpa [StripCover.closedStrip, Complex.equivRealProdCLM_symm_apply] using hb.1.1⟩
      have hev : (fun b => g i (c.invFun (toC b))) =ᶠ[𝓝[HeegaardFloer.strip] a] fun b =>
          M.cover.fibreReading M.system M.centre i (c.invFun (toC b))
            (f (c.invFun (toC b))) := eventually_of_mem hnear heq
      rw [heq a hT, hev.fderivWithin_eq_of_mem ha]
      exact ⟨h1, h2⟩) hp2 hp
  refine ⟨η, M.curve_eq_of_patch η.1 (fun q hq => ?_) (fun q => ?_)
    (fun i q hq hqE => (hη i q hq).2.trans (if_neg hqE)) (fun i q hq => ?_)
    (fun i hi q hq => (hflat i hi q (M.cover.mem_nbhd hq)).2.2), fun i q hq => (hη i q hq).2⟩
  · obtain ⟨i, hqi⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ q))
    have hi : Disjoint (M.cover.nbhd i) E := disjoint_left.2 fun a ha haE => by
      obtain rfl : a = q := M.cover.puncture_single i ⟨.inr haE, ha⟩ ⟨.inl hq, hqi⟩
      exact disjoint_left.1 h.punctures.2.2.2 hq haE
    have hcv := M.cover.coord_eq i ⟨q, hqi, hv.subset_boundary hq⟩
    have hus := M.cover.mapsTo_readingChart i hqi
    have hbc := M.cover.isFlatChart_readingChart hi
    obtain ⟨ε, hε, hsd, hhigh, -⟩ := M.cover.exists_end_side hv hq hqi
    exact (M.cover.readingChart i).injOn (hflat i hi q hqi).1 hus
      (((hf q).decay hq (M.cover.chart i) (M.cover.disjoint_source i) hcv ε hε hhigh hsd _ hbc
        (hflat i hi q hqi).1).1.trans
        (h.exists_reading_bounds hJ hq (M.cover.chart i) (M.cover.disjoint_source i) hcv hε hhigh
          hbc hus).1.symm)
  · exact (hf q).puncture
  · have hn := M.cover.mem_nbhd hq
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · exact (hflat i hi q hn).1
    · rw [M.cover.readingChart_east hi]
      by_cases hqE : q ∈ E
      · rw [show f q = H.puncture from (hf q).puncture.2 hqE]
        exact H.endChart_spec.1
      · exact (heast i hi q hn hqE).1

end CurveModel

namespace CurveModel

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) [CompactSpace X] [BorderedRiemannSurface X]
  {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter}
  {Φ : ∀ n, X → Xn n}

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- In every chart a reading stands for the point read. -/
theorem point_reading {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source)
    (hqE : q ∉ E) {z : H.Surface} (hz : z ∈ (M.cover.readingChart i).source)
    (hzn : z ≠ H.puncture)
    (hexp : Disjoint (M.cover.nbhd i) E → M.expMap i (M.cover.readingChart i (M.centre q))
      (flatDifference M.system (M.cover.readingChart i) (M.centre q) z) =
        M.cover.readingChart i z) :
    M.point i q (M.cover.fibreReading M.system M.centre i q z) = z := by
  by_cases hi : Disjoint (M.cover.nbhd i) E
  · exact M.point_of_expMap hi hq hqE hz (hexp hi)
  · obtain ⟨_, -, h⟩ := M.point_fibreReading i
    exact h q hq hqE z hz hzn fun hd => absurd hd hi

/-- **Late maps as sections.**  Maps with the properties of curves converging to the curve of the
model, with holomorphic readings at its punctures, are eventually the maps of sections with their
readings, which stand for them, and these tend uniformly to those of the section `ξ` of the curve,
also in the readings of the system. -/
theorem exists_nearby_sections_of_maps (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {f : ℕ → X → H.Surface} (hf : ∀ᶠ n in atTop, ∀ q, IsCurveLikeAt v Pm Pp E (f n) q)
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
    (hdf : ∀ j, ∀ q ∈ E, q ∈ M.cover.nbhd j → M.HasEastReadings f j q)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤)
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q)) :
    ∃ η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, M.curve (η n).1 = f n ∧
        ∀ i, ∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q‖ < δ ∧
          (q ∉ E → M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q =
              M.cover.fibreReading M.system M.centre i q (f n q) ∧
            M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q) = f n q)) ∧
      ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
        (∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q -
            M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ m) ∧
        ∀ z ∈ HeegaardFloer.strip,
          ‖CR.rep (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
            ((η n).1 - ξ.1) i) z‖ ≤ m := by
  classical
  have hv := h.isStripMap
  have hnearE : ∀ q, ∃ (r : ℝ) (d : ℕ → ℂ → ℂ), q ∈ E → 0 < r ∧
      TendstoUniformlyOn d 0 atTop (closedBall 0 r) ∧ ∀ i, q ∈ M.cover.nbhd i →
        ∀ᶠ n in atTop, DifferentiableOn ℂ (d n) (ball 0 r) ∧
          (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (d n z).im = 0) ∧
          ∀ a ∈ (M.cover.chart i).source, ‖levelCoord v (v q) a‖ < r →
            f n a ∈ H.endChart.source ∧ (a ≠ q →
              M.cover.fibreReading M.system M.centre i a (f n a) =
                scalarEquiv.symm (d n (levelCoord v (v q) a))) := fun q => by
    by_cases hq : q ∈ E
    · obtain ⟨i, hqi⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ q))
      obtain ⟨r, hr, d, hd, hform⟩ := hdf i q hq hqi
      refine ⟨r, d, fun _ => ⟨hr, hd, fun j hqj => ?_⟩⟩
      obtain rfl := M.cover.puncture_unique q (.inr hq) i j hqi hqj
      exact hform
    · exact ⟨0, fun _ => 0, fun hq' => absurd hq' hq⟩
  choose r d hd using hnearE
  let g : ℕ → Fin M.cover.size → X → Fin 1 → ℂ := fun n i q =>
    if q ∈ E then scalarEquiv.symm (d q n 0)
    else M.cover.fibreReading M.system M.centre i q (f n q)
  have hfin : E.Finite := h.punctures.1.subset subset_union_right
  -- the readings are uniformly close to those of the curve, and small
  have hvalues : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖g n i q‖ < δ ∧ ‖g n i q - M.cover.fibreReading M.system M.centre i q (u q)‖ ≤ m :=
    fun m hm => eventually_all.2 fun i => by
      by_cases hi : Disjoint (M.cover.nbhd i) E
      · filter_upwards [M.eventually_flat_values (f := f) h.continuous.1 hlim hη₀ hi (hclose i hi)
          hm]
          with n hn' q hq
        simp only [g, if_neg (disjoint_left.1 hi (M.cover.mem_nbhd hq))]
        exact (hn' q (M.cover.mem_nbhd hq)).2.2.2
      have hm' : 0 < min m (δ / 2) := lt_min hm (half_pos hδ)
      have h0 : ∀ᶠ n in atTop, ∀ q ∈ E, ‖d q n 0‖ ≤ min m (δ / 2) :=
        hfin.eventually_all.2 fun q hq =>
          (Metric.tendstoUniformlyOn_iff.1 (hd q hq).2.1 _ hm').mono fun n hn' => by
            simpa using (hn' 0 (mem_closedBall_self (hd q hq).1.le)).le
      filter_upwards [M.eventually_east_values h hlim hdf hi hm', h0]
        with n hn' h0 q hq
      have hle : ‖g n i q‖ ≤ min m (δ / 2) := by
        by_cases hqE : q ∈ E
        · simp only [g, if_pos hqE, norm_scalarEquiv_symm]
          exact h0 q hqE
        · simp only [g, if_neg hqE]
          exact (hn' q (M.cover.mem_nbhd hq) hqE).2
      rw [M.isCentre.reading_east hi (M.cover.mem_nbhd hq), sub_zero]
      exact ⟨hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)),
        hle.trans (min_le_left _ _)⟩
  have hflat : ∀ᶠ n in atTop, ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
        let c := M.cover.readingChart i
        f n q ∈ c.source ∧ (M.centre q, f n q) ∈ M.system.domain ∧
          M.expMap i (c (M.centre q)) (flatDifference M.system c (M.centre q) (f n q)) =
            c (f n q) := eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
      (M.eventually_flat_values (f := f) h.continuous.1 hlim hη₀ hi (hclose i hi) one_pos).mono
        fun n hn' q hq => ⟨(hn' q hq).1, (hn' q hq).2.1, (hn' q hq).2.2.1⟩
  have heast : ∀ᶠ n in atTop, ∀ i, ¬ Disjoint (M.cover.nbhd i) E → ∀ q ∈ M.cover.nbhd i,
        q ∉ E → f n q ∈ H.endChart.source ∧
          ‖M.cover.fibreReading M.system M.centre i q (f n q)‖ < M.radius :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
        (M.eventually_east_values h hlim hdf hi (half_pos M.radius_pos)).mono
          fun n hn' q hq hqE => ⟨(hn' q hq hqE).1,
            (hn' q hq hqE).2.trans_lt (half_lt_self M.radius_pos)⟩
  have hgood : ∀ᶠ n in atTop, ∃ η :
      (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      M.curve η.1 = f n ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) η.1 i q = g n i q := by
    have hpun := eventually_all.2 fun i => hfin.eventually_all.2 fun q hq =>
      eventually_imp_distrib_left.2 ((hd q hq).2.2 i)
    filter_upwards [hf, hflat, heast, hpun] with n hfn hfl hea hpu
    exact M.exists_section_of_map h hJ hfn hfl hea (r := r) (d := fun q => d q n)
      (fun i q hq hqi => ⟨(hd q hq).1, (hpu i q hq hqi).1, (hpu i q hq hqi).2.1,
        fun a ha hlt => ((hpu i q hq hqi).2.2 a ha hlt).2⟩) hp2 hp
  let η := fun n => if hh : ∃ η :
      (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      M.curve η.1 = f n ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) η.1 i q = g n i q then hh.choose else ξ
  have hη : ∀ᶠ n in atTop, M.curve (η n).1 = f n ∧ ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q = g n i q :=
    hgood.mono fun n hh => by
      simp only [η, dif_pos hh]
      exact hh.choose_spec
  have hdiff : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q -
        M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ m := fun m hm => by
    filter_upwards [hη, hvalues m hm] with n hn' hval i q hq
    rw [hn'.2 i q hq, hξ i q hq]
    exact (hval i q hq).2
  refine ⟨η, ?_, fun m hm => eventually_all.2 fun i => ?_⟩
  · filter_upwards [hη, hvalues 1 one_pos, hflat, heast, hf] with n hn' hval hfl hea hfn
    refine ⟨hn'.1, fun i q hq => ⟨by rw [hn'.2 i q hq]; exact (hval i q hq).1, fun hqE => ?_⟩⟩
    have hread := (hn'.2 i q hq).trans (if_neg hqE)
    refine ⟨hread, ?_⟩
    rw [hread]
    have hqi := M.cover.mem_nbhd hq
    refine M.point_reading hq hqE ?_ (fun he => hqE ((hfn q).puncture.1 he))
      fun hi => (hfl i hi q hqi).2.2
    by_cases hi : Disjoint (M.cover.nbhd i) E
    · exact (hfl i hi q hqi).1
    · rw [M.cover.readingChart_east hi]
      exact (hea i hi q hqi hqE).1
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (M.cover.plateau i).contMDiff.continuous.continuousOn
  filter_upwards [hdiff m hm, hdiff (m / (|B| + 1)) (by positivity)] with n h1 h2
  refine ⟨h1 i, fun z hz => ?_⟩
  have hL := M.isFrame h.boundary hv
  by_cases hT : toC z ∈ (M.cover.chart i).target
  · let q := (M.cover.chart i).invFun (toC z)
    have hq : q ∈ (M.cover.chart i).source := (M.cover.chart i).map_target' hT
    have hzq : z = Complex.equivRealProdCLM ((M.cover.chart i).toFun q) := by
      rw [(M.cover.chart i).right_inv' hT, toC, ContinuousLinearEquiv.apply_symm_apply]
    have hsub : M.cover.patch (M.cover.frameChange M.centre) ((η n).1 - ξ.1) i q =
        M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q -
          M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q := by
      simp only [SourceCover.patch, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [hzq, M.cover.rep_reading hv hL hp _ i hq, hsub, norm_smul]
    refine (mul_le_mul ((hB q (mem_univ q)).trans (le_abs_self B)) (h2 i q hq) (norm_nonneg _)
      (abs_nonneg B)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg B]
  · rw [rep_combine hp _ _ _ hz, Finset.sum_eq_zero fun j _ => ?_, norm_zero]
    · exact hm.le
    · show (M.cover.transfer hv hL M.cover.isWeight_plateau
        M.cover.isWeight_plateau i j).mult z _ = _
      rw [M.cover.transfer_mult hv hL M.cover.isWeight_plateau M.cover.isWeight_plateau i j hz,
        chartField_of_notMem _ _ hT]
      rfl

/-- **Late curves as sections.**  Curves whose projections are deformations of that of the curve
by parameters tending to zero and whose values converge to it are eventually the maps of sections
with their readings, and these tend uniformly to those of the section `ξ` of the curve, also in
the readings of the system. -/
theorem exists_nearby_sections (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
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
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p) (hp : p ≠ ⊤)
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q)) :
    ∃ η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, M.curve (η n).1 = (fun q => un n (Φ n q)) ∧
        ∀ i, ∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q‖ < δ ∧
          (q ∉ E → M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q =
              M.cover.fibreReading M.system M.centre i q (un n (Φ n q)) ∧
            M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q) =
              un n (Φ n q))) ∧
      ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
        (∀ q ∈ (M.cover.chart i).source,
          ‖M.cover.patch (M.cover.frameChange M.centre) (η n).1 i q -
            M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ m) ∧
        ∀ z ∈ HeegaardFloer.strip,
          ‖CR.rep (combine (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p
            ((η n).1 - ξ.1) i) z‖ ≤ m := by
  have hiff : ∀ {n} {S : Set X} {T : Set (Xn n)}, IsHomeomorph (Φ n) → Φ n '' S = T →
      ∀ r, Φ n r ∈ T ↔ r ∈ S := fun hh hST r => hST ▸ hh.injective.mem_set_image
  refine M.exists_nearby_sections_of_maps h hJ (f := fun n q => un n (Φ n q)) ?_ hlim
    (fun j q hq hqj => M.exists_east_values (b := b) h hV hJ hsep hE hJn hn isOpen_univ ?_
      (fun r _ => hlim r) hq (mem_univ q) hqj
      (Eventually.of_forall fun _ _ _ => rfl)) hδ hη₀ hclose hp2 hp ξ hξ
  · filter_upwards [hΦ, hb.eventually (M.data.eventually_exists_adapted h.isStripMap)]
      with n ⟨hh, hm, hP, hEn, hside, hvn⟩ hada q
    exact (hn n).isCurveLikeAt_of_lift (hJn n) h.isStripMap M.data (hada.imp fun C hC => hC.1)
      isOpen_univ hh.continuous.continuousOn hh.injective.injOn
      (fun r _ => ⟨hiff hh hm r, hiff hh hP r⟩) (fun r _ => hiff hh hEn r) (fun r _ => hside r)
      (fun r _ => hvn r) (fun _ _ => rfl) (mem_univ q)
  · filter_upwards [hΦ] with n ⟨hh, hm, hP, hEn, _, hvn⟩
    exact ⟨hh.continuous.continuousOn, hh.injective.injOn, fun A _ hA => hh.isOpenMap A hA,
      fun r _ => ⟨hiff hh hm r, hiff hh hP r, hiff hh hEn r, hvn r⟩⟩

end CurveModel

end BorderedFloer.Strips

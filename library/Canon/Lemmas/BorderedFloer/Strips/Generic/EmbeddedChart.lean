/-
The piece of zeros that gives charts of the space of curves at an embedded curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.ChartInjective
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedPiece
import Canon.Lemmas.BorderedFloer.Strips.Generic.NearbyCurves
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PathZeros

/-!
# Charts at an embedded curve

In a model at an embedded curve, with the values glued along the section of the curve, the small
zeros of the equations of nearby structures are embedded curves of its class and give all those
near it, continuously and injectively.  So, where directions of perturbation complete the
derivative there, a piece of zeros gives, wherever all of it is regular, every property that
follows at a regular zero from the lifting of nearby curves and from a chart of the space of
tautological maps of the class in `ℝ^m`, for `m` the index at the centre plus the number of
parameters.

## Main results

* `BorderedFloer.Strips.exists_centre_east`: every height has a puncture over it.
* `BorderedFloer.Strips.CurveModel.exists_embeddedPiece`: the piece at an embedded curve.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]

/-- **Every height has a puncture.**  If as many increasing heights as there are sets of chords
contain the heights of all the punctures at east infinity, each is the height of one. -/
theorem exists_centre_east {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {c : Fin ρs.length → ℂ}
    (hE : ∀ q ∈ E, ∃ l, c l = v q) (l : Fin ρs.length) : ∃ q ∈ E, v q = c l := by
  obtain ⟨t, lab, ht, hlab, hch⟩ := hc.chords
  have hex : ∀ m : Fin ρs.length, ∃ q : E, (lab q).1 = m := fun m => by
    obtain ⟨r, hr⟩ := hc.nonempty_chords ρs[(m : ℕ)] (List.getElem_mem _)
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (m, r) ∈ {l | l.2 ∈ ρs[(l.1 : ℕ)]} from hr)
    exact ⟨q, by rw [hq]⟩
  choose q hq using hex
  choose f hf using fun m => hE (q m) (q m).2
  have hinj : Injective f := fun m m' h => by
    have h1 := hf m
    rw [h, hf m', (hch (q m)).1, (hch (q m')).1, hq, hq] at h1
    exact (ht.injective (by simpa using congrArg Complex.im h1)).symm
  obtain ⟨m, hm⟩ := (Finite.injective_iff_surjective.1 hinj) l
  exact ⟨q m, (q m).2, by rw [← hm, hf]⟩

/-- Nearby zeros in balls give nearby zeros with a further property. -/
private theorem cover_of_ball {W A : Type*} [PseudoMetricSpace W] [TopologicalSpace A] {w₀ : W}
    {a₀ : A} {S : Set W} (hS : S ∈ 𝓝 w₀) {P : A → Prop} {Q Q' : W → A → Prop}
    (h : ∀ r > (0 : ℝ), ∀ᶠ a in 𝓝 a₀, P a → ∃ z ∈ ball w₀ r, Q z a)
    (h' : ∀ z ∈ S, ∀ a, Q z a → Q' z a) :
    ∀ r > (0 : ℝ), ∀ᶠ a in 𝓝 a₀, P a → ∃ z ∈ closedBall w₀ r, Q' z a := fun r hr => by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine (h (min r r₁) (lt_min hr hr₁)).mono fun a ha hP => ?_
  obtain ⟨z, hz, hQ⟩ := ha hP
  exact ⟨z, ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz),
    h' z (hball (ball_subset_ball (min_le_right _ _) hz)) a hQ⟩

namespace CurveModel

open Linear

variable [CompactSpace X] [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin ρs.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ P] in
/-- **Nearby zeros are curves of the class.**  For structures near that of an embedded curve, the
tautological maps of the zeros near the section of the curve are those of curves of its class. -/
theorem eventually_mem_tautMaps_of_solves
    (hc : H.IsEmbeddedCurve (J p₀ : H.StructureFamily) x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hV : V ∈ 𝓝 H.puncture)
    (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u) (hp2 : 2 < p) (hp : p ≠ ⊤)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p η₀ i) a‖ ≤ c)
    (hu : M.curve η₀ = u) {O : Set (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))}
    (hO : O ∈ 𝓝 ((0 : M.data.Parameter), η₀))
    {Φ : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hΦ : ∀ z ∈ O, IsTautological H Pm Pp (M.curve z.2) (M.data.deform z.1) (Φ z))
    (hΦc : ContinuousOn Φ O) :
    ∀ᶠ a : H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) in
      𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, (0, η₀)),
      M.SolvesPathEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary a.1.1 a.2 →
        Φ a.2 ∈ tautMaps H (a.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs := by
  have hv := (isSimpleCurve_of_isCurve hc).isStripMap
  have h0 : IsTautological H Pm Pp u v (Φ (0, η₀)) := by
    simpa only [hu, DeformationData.deform_zero] using hΦ _ (mem_of_mem_nhds hO)
  have hlim : Tendsto Φ (𝓝 ((0 : M.data.Parameter), η₀)) (𝓝 w) := by
    have h := (hΦc.continuousAt hO).tendsto
    rwa [h0.unique hw] at h
  have hdomain := (isSimpleCurve_of_isCurve hc).eventually_isDomain hw
    (M.split p₀ M.isOpen_params.2.1) hn
  filter_upwards [M.eventually_isCurve_path hv hc.boundary hV hR hp2 hp hδ hcδ hη₀ hu,
    (continuous_snd.tendsto _).eventually (hlim.eventually hdomain),
    (continuous_snd.tendsto _).eventually hO,
    ((continuous_fst.comp continuous_snd).tendsto _).eventually
      (M.data.eventually_exists_adapted hv)] with a hcur hdo hOa had hsol
  have htaut := hΦ _ hOa
  obtain ⟨C, hC, -⟩ := had
  have hC' := hcur hsol C hC
  exact ⟨X, inferInstance, C, Pm, Pp, E, _, _, hC',
    hdo X a.1.1 x y ρs Pm Pp E _ _ (isSimpleCurve_of_isCurve hC') a.1.2 htaut, htaut⟩

omit [FiniteDimensional ℝ P] in
/-- The derivative in the sections at a family, seen in the families. -/
private theorem coe_structureDeriv_comp_inr (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L') (hp2 : 2 < p) (hp : p ≠ ⊤) (K : H.structuresSplitOver V)
    {ξ : (M.cover.system hv hL).sections p}
    (hdom : ((0 : M.data.Parameter), ξ) ∈
      M.structureDomain hv hL (ContinuousLinearMap.id ℝ M.data.Parameter))
    (θ : (M.cover.system hv hL).sections p) :
    ((M.structureDeriv hv hL hL' hp (ContinuousLinearMap.id ℝ M.data.Parameter) K
        ((0 : M.data.Parameter), ξ)).comp
          (ContinuousLinearMap.inr ℝ M.data.Parameter ((M.cover.system hv hL).sections p)) θ :
        Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') (M.pathLead K.1)
        (M.pathZero K.1)) (0, ξ.1) (0, θ.1) :=
  M.coe_structureDeriv (hp' := hp) hp2 K hdom ((0 : M.data.Parameter), θ)

/-- **The piece at an embedded curve.**  In a model whose deformations unfold the branch points and
move the heights, at the section of an embedded curve below a change radius, where directions of
perturbation complete the derivative of the equation, some piece of zeros gives, near the structure
and the tautological map of the curve and wherever all of it is regular, every property that at a
regular zero near the section follows from the lifting of nearby curves to zeros near it and from a
chart of the tautological maps of its class in `ℝ^m`, `m` the index at the centre plus the number
of parameters. -/
theorem exists_embeddedPiece
    (hc : H.IsEmbeddedCurve (J p₀ : H.StructureFamily) x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hV : V ∈ 𝓝 H.puncture) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va) (hord : ∀ i, 2 ≤ M.data.order i) {t : Fin ρs.length → ℝ}
    (ht : StrictMono t) (hcentre : ∀ l, M.data.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    {δ η₀ : ℝ} (hδ : M.IsChangeRadius δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ / 2 ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    (ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p)
    (hcurve : M.curve ξ.1 = u)
    (hsm : ∀ i, IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)))
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
          M.cover.fibreReading M.system M.centre i q (u q) ∧
        ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2)
    (hread : ∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p ξ.1 i) a‖ ≤ δ / 2)
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.params
      fun _ => M.radius)
    (hdom' : (M.base, ξ.1) ∈ gluedDomain
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.domain
      fun _ => M.radius)
    (hL₀ : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre)
      (M.valueStructure (0 : Fin M.cover.size → TR.StripSections 1 p))))
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)))
    {m : ℕ}
    (hindex : ((M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).operator
      (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap hL₀) p
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap))
      (M.cover.cutoff (isSimpleCurve_of_isCurve hc).isStripMap hL₀)
      (M.operatorLead (0 : Fin M.cover.size → TR.StripSections 1 p))
      (M.operatorZero (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary
        (0 : Fin M.cover.size → TR.StripSections 1 p))).toLinearMap.index +
      Module.finrank ℝ M.data.Parameter = m)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (θ : M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
      M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp
          (ContinuousLinearMap.id ℝ M.data.Parameter)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) θ +
        ∑ i, c i • M.structureDirection (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp
          (ContinuousLinearMap.id ℝ M.data.Parameter) (Y₀ i)
          ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : M.data.Parameter), ξ) = l)
    {Good : H.structuresSplitOver V →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) → Prop}
    (hgood : ∀ (O : Set (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)))
      (Φ : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsOpen O → ((0 : M.data.Parameter), ξ.1) ∈ O → ContinuousOn Φ O →
      (∀ z ∈ O, IsTautological H Pm Pp (M.curve z.2) (M.data.deform z.1) (Φ z) ∧
        (∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p z.2 i) a‖ ≤
            3 * δ / 4) ∧
        z ∈ gluedDomain (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.params
            (fun _ => M.radius) ∧
        ∀ᶠ b in 𝓝 z.1, let g := M.data.deform b
          ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
            BorderedRiemannSurface.IsAdapted C (cy := cs) g ∧ @IsStripMap X _ C g Pm Pp) →
      let F := M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp
        (ContinuousLinearMap.id ℝ M.data.Parameter)
      let D := M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hL' hp
        (ContinuousLinearMap.id ℝ M.data.Parameter)
      let Λ := sectionIncl (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p
        (ContinuousLinearMap.id ℝ M.data.Parameter)
      let Sol := fun K : H.structuresSplitOver V =>
        tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs
      ∀ K η, Λ η ∈ O → F K η = 0 → Surjective (D K η) → FiniteDimensional ℝ (D K η).ker →
        (∀ᶠ a : H.structuresSplitOver V × _ in 𝓝 (K, η),
          F a.1 a.2 = 0 → Φ (Λ a.2) ∈ Sol a.1) →
        (∀ ε > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
            C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K, Φ (Λ η)),
          q.2 ∈ Sol q.1 → ∃ z, dist z η < ε ∧ F q.1 z = 0 ∧ Φ (Λ z) = q.2) →
        ∀ hS : Φ (Λ η) ∈ Sol K, (∃ e : OpenPartialHomeomorph (Sol K) (EuclideanSpace ℝ (Fin m)),
          ⟨Φ (Λ η), hS⟩ ∈ e.source) → Good K (Φ (Λ η))) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N₀ ∈ 𝓝 η,
        ∀ {l : ℕ} (Y : Fin l → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in
        𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, w),
        q.2 ∈ tautMaps H (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs →
          (∀ η ∈ piece q.1, Reg q.1 η) → Good q.1 q.2 := by
  classical
  have hv := (isSimpleCurve_of_isCurve hc).isStripMap
  have hbd := hc.boundary
  have hsimple := isSimpleCurve_of_isCurve hc
  let hL := M.isFrame hbd hv
  let Λ := sectionIncl (M.cover.system hv hL) p (ContinuousLinearMap.id ℝ M.data.Parameter)
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hsplit := M.split p₀ M.isOpen_params.2.1
  have hR := isEmbeddedReference_of_isCurve M.data hc hV hsplit rfl
  have hΛ : Λ ((0 : M.data.Parameter), ξ) = ((0 : M.data.Parameter), ξ.1) := by
    simp only [Λ, sectionIncl_apply, map_zero]
  have hΛ' : Continuous Λ := Λ.continuous
  -- the operator in the sections
  obtain ⟨_, hdomS, hT, hF, hi⟩ := M.exists_isFredholm_structureDeriv hv hbd
    (ContinuousLinearMap.id ℝ M.data.Parameter) hp2 hp hδ ξ hsm hδ2 (fun i q hq => (hξ i q hq).2)
    hdom' hL₀
  replace hindex := (congrArg (fun a : ℤ => a + Module.finrank ℝ M.data.Parameter) hi).trans hindex
  -- the tautological maps of small families
  obtain ⟨N₁, hN₁, O₁, hO₁, Φ, hΦ, hΦc, hinj⟩ := M.exists_tautological_chartMap hv hbd hV hR
    (exists_centre_east hc hE) hsep hp2 hp hδ hδ2 hread hcurve
  have hΦ₀ : Φ (0, ξ.1) = w := by
    have h0 : IsTautological H Pm Pp u v (Φ (0, ξ.1)) := by
      simpa only [hcurve, DeformationData.deform_zero] using hΦ _ (mem_of_mem_nhds hO₁)
    exact h0.unique hw
  -- zeros in the frames of the values are the zeros in the charts
  have hfib := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hsm i).smooth)
    fun i q hq => (hξ i q hq).2.trans_lt hδ2
  have hbr := M.eventually_gluedMap_path_eq_zero_iff hv hbd hp2 hp hδ hδ2 hread hfib
    fun i q hq hψ hqE => M.lead_eq_valueStructure hv hq hqE
      (M.cutoff_one i q hq (subset_tsupport _ (by
        rw [Function.mem_support,
          (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q hψ).self_of_nhds]
        exact one_ne_zero)))
      ((hξ i q hq).2.trans_lt (hδ2.trans_le hδ.le_radius))
  rw [nhds_prod_eq] at hbr
  obtain ⟨pN, hpN, pO, hpO, hbr⟩ := eventually_prod_iff.1 hbr
  have heq : ∀ K η, M.structureEquation hv hL hL' hp (ContinuousLinearMap.id ℝ _) K η = 0 →
      gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') (M.pathLead K.1) (M.pathZero K.1)
        (Λ η) = 0 := fun K η h =>
    (M.coe_structureEquation (hv := hv) (hL := hL) (hL' := hL') (hp' := hp)
      (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) K η).symm.trans (congrArg Subtype.val h)
  have hzero : ∀ K η, pN K → pO (Λ η) →
      M.structureEquation hv hL hL' hp (ContinuousLinearMap.id ℝ _) K η = 0 →
      M.SolvesPathEquations hv hbd K.1 (Λ η) := fun K η hK hη h => (hbr hK hη).1 (heq K η h)
  have hΛnhds : ∀ {s : Set (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))},
      s ∈ 𝓝 ((0 : M.data.Parameter), ξ.1) →
      Λ ⁻¹' s ∈ 𝓝 ((0 : M.data.Parameter), ξ) := fun {s} hs =>
    hΛ'.continuousAt.preimage_mem_nhds (by rwa [hΛ])
  have := secondCountableTopology_symmetricProduct (H := H)
  -- the small families
  let O : Set (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) :=
    interior ((O₁ ∩ {z | pO z}) ∩ ({z | ∀ i a,
      ‖CR.rep (combine (M.cover.reading hv hL) p z.2 i) a‖ ≤ 3 * δ / 4} ∩
        {z | z.1 ∈ M.params ∧ ∀ᶠ b in 𝓝 z.1, let g := M.data.deform b
          ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
            BorderedRiemannSurface.IsAdapted C (cy := cs) g ∧ @IsStripMap X _ C g Pm Pp}))
  have hOsub : O ⊆ O₁ ∩ {z | pO z} := fun z hz => (interior_subset hz).1
  have hsmall := M.eventually_rep_le hv hbd hp2 hp (half_pos hδ.pos).le
    (show δ / 2 < 3 * δ / 4 by linarith [hδ.pos]) hread
  have hO : O ∈ 𝓝 ((0 : M.data.Parameter), ξ.1) := by
    refine interior_mem_nhds.2 (inter_mem (inter_mem hO₁ hpO) ?_)
    filter_upwards [(continuous_snd.tendsto ((0 : M.data.Parameter), ξ.1)).eventually hsmall,
      (continuous_fst.tendsto ((0 : M.data.Parameter), ξ.1)).eventually
        ((M.isOpen_params.2.2.1.eventually_mem M.isOpen_params.2.2.2).and
          (eventually_eventually_nhds.2 (M.data.eventually_exists_adapted hv)))]
      with z hz hz' using ⟨hz, hz'⟩
  refine M.exists_piece_of_lifts hv hL hL' hp (ContinuousLinearMap.id ℝ M.data.Parameter) hp2
    ⟨J p₀, hsplit⟩ hdomS hT hF hindex Y₀ hsurj
    (fun K => tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs)
    (fun η => Φ (Λ η)) (O := Λ ⁻¹' O) (hΛnhds hO)
    (hΦc.comp hΛ'.continuousOn fun η hη => (hOsub hη).1) (N' := N₁ ∩ {K | pN K})
    (inter_mem hN₁ hpN) ?_ ?_ ?_ fun K η hη => hgood O Φ isOpen_interior (mem_of_mem_nhds hO)
      (hΦc.mono fun z hz => (hOsub hz).1)
      (fun z hz => by
        obtain ⟨hr, hb, hda⟩ := (interior_subset hz).2
        exact ⟨hΦ z (hOsub hz).1, hr, mem_gluedDomain_of_bound hb
          (fun _ => lt_of_lt_of_le (show 3 * δ / 4 < δ by linarith [hδ.pos]) hδ.le_radius) hr,
          hda⟩) K η hη
  · intro K hK a ha b hb he
    have hmem : ∀ η ∈ {η | η ∈ Λ ⁻¹' O ∧
        M.structureEquation hv hL hL' hp (ContinuousLinearMap.id ℝ _) K η = 0},
        Λ η ∈ {z ∈ O₁ | z.2 ∈ (M.cover.system hv hL).sections p ∧
          M.SolvesPathEquations hv hbd K.1 z} := fun η hη =>
      ⟨(hOsub hη.1).1, η.2.2, hzero K η hK.2 (hOsub hη.1).2 hη.2⟩
    have h := hinj K hK.1 (hmem a ha) (hmem b hb) he
    simp only [Λ, sectionIncl_apply, ContinuousLinearMap.id_apply] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Subtype.ext h2)
  · -- nearby zeros are curves of the class
    have hΛ₂ : Tendsto (fun a : H.structuresSplitOver V ×
        (M.data.Parameter × (M.cover.system hv hL).sections p) => (a.1, Λ a.2))
        (𝓝 (⟨J p₀, hsplit⟩, ((0 : M.data.Parameter), ξ)))
        (𝓝 (⟨J p₀, hsplit⟩, ((0 : M.data.Parameter), ξ.1))) := by
      have h := (continuous_fst.prodMk (hΛ'.comp continuous_snd)).tendsto
        ((⟨J p₀, hsplit⟩ : H.structuresSplitOver V), ((0 : M.data.Parameter), ξ))
      simp only [Function.comp_def, hΛ] at h
      exact h
    have hev := M.eventually_mem_tautMaps_of_solves hc hn hw hV hR hp2 hp hδ hδ2 hread hcurve
      hO₁ hΦ hΦc
    filter_upwards [hΛ₂.eventually hev, (continuous_fst.tendsto
        ((⟨J p₀, hsplit⟩ : H.structuresSplitOver V), ((0 : M.data.Parameter), ξ))).eventually hpN,
      hΛ₂.eventually ((continuous_snd.tendsto _).eventually hpO)] with a hmem hK hη h0
    exact hmem (hzero a.1 a.2 hK hη h0)
  · -- every nearby curve is a small zero
    let D := (M.structureDeriv hv hL hL' hp (ContinuousLinearMap.id ℝ M.data.Parameter)
      ⟨J p₀, hsplit⟩ ((0 : M.data.Parameter), ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter ((M.cover.system hv hL).sections p))
    have hDF : IsFredholm D := (iff_of_eq (congrArg (fun T => IsFredholm T) hT)).2 hF
    have : FiniteDimensional ℝ D.ker := hDF.finite_ker
    have hD := M.coe_structureDeriv_comp_inr hv hL hL' hp2 hp ⟨J p₀, hsplit⟩ hdomS
    refine cover_of_ball (hΛnhds hO₁) (fun r hr =>
      (M.eventually_exists_nearby_zero hc hw hV hVa hsplit hord ht hcentre hsep hE
        (half_pos hδ.pos) hη₀ hclose hp2 hp hL' ξ (fun i q hq => (hξ i q hq).1) hdom D hD
        hDF.isClosed_range hr).mono fun q hq hmem => hq (mem_iUnion.2 ⟨n, hmem⟩))
      fun z hz q h => ?_
    exact ⟨Subtype.ext (Eq.trans (M.coe_structureEquation q.1 z) h.1),
      (hΦ _ hz).unique h.2⟩

end CurveModel

end BorderedFloer.Strips

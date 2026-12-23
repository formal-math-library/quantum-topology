/-
Nearby tautological maps of embedded curves come from nearby zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Constancy
import Canon.Lemmas.BorderedFloer.Strips.Generic.NearbyZeros
import Canon.Lemmas.BorderedFloer.Strips.Source.Universality

/-!
# Embedded curves near an embedded curve are nearby zeros

In a model at an embedded curve, whose deformations move the branch points and the heights of the
punctures at east infinity, the tautological maps of embedded curves of nearby structures that are
near that of the curve are those of zeros of the equations of their structures near the zero of the
curve: late curves of an approximation have sources of the same Euler characteristic, so live on
deformed sources of the curve, where they are nearby zeros.

## Main results

* `BorderedFloer.Strips.IsTautological.comp`: tautological maps along bijections of sources.
* `BorderedFloer.Strips.CurveModel.eventually_exists_nearby_zero`: nearby curves are nearby zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Tautological maps along bijections.**  A bijection of sources that respects the punctures at
the ends and the projections carries the tautological map. -/
theorem IsTautological.comp {X X' : Type} {Pm Pp : Set X} {v : X → ℂ} {Pm' Pp' : Set X'}
    {u' : X' → H.Surface} {v' : X' → ℂ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {Φ : X → X'}
    (hw : IsTautological H Pm' Pp' u' v' w) (hΦ : Function.Bijective Φ) (hm : Φ '' Pm = Pm')
    (hp : Φ '' Pp = Pp') (hv : ∀ q ∉ Pm ∪ Pp, v' (Φ q) = v q) :
    IsTautological H Pm Pp (fun q => u' (Φ q)) v w := by
  obtain ⟨B, hB, hBw⟩ := hw
  refine ⟨B, hB, fun a ha ha1 => ?_⟩
  obtain ⟨s, hs, he⟩ := hBw a ha ha1
  set e := Equiv.ofBijective Φ hΦ
  have hmem : ∀ q, Φ q ∈ Pm' ∪ Pp' ↔ q ∈ Pm ∪ Pp := fun q => by
    rw [← hm, ← hp, ← image_union, hΦ.injective.mem_set_image]
  refine ⟨s.map e.symm.toEmbedding, fun q => ?_, ?_⟩
  · rw [Finset.mem_map_equiv, Equiv.symm_symm]
    refine (hs (Φ q)).trans ?_
    rw [hmem]
    exact and_congr_right fun hq => by rw [hv q hq]
  · rw [he, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    exact (congrArg u' (e.apply_symm_apply b)).symm

namespace CurveModel

open Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin ρs.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Nearby embedded curves are nearby zeros.**  Near the structure and the tautological map of
an embedded curve the tautological maps of embedded curves with its ends and chords are those of
zeros of the equations of their structures as near the zero `ξ` of the curve as wanted, in a model
whose deformations unfold the branch points and move the centres at the heights of the chords,
where the derivative in the sections at `ξ` has finite-dimensional kernel and closed range. -/
theorem eventually_exists_nearby_zero (hc : H.IsEmbeddedCurve Js x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hV : V ∈ 𝓝 H.puncture) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hord : ∀ i, 2 ≤ M.data.order i) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, M.data.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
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
    (ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p →L[ℝ]
      (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap))
        (M.cover.gluing (isSimpleCurve_of_isCurve hc).isStripMap hL') (M.pathLead Js)
        (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a in 𝓝 ((⟨_, hJ⟩ : H.structuresSplitOver V), w),
      a.2 ∈ ⋃ n', tautMaps H a.1.1 x y n' ρs →
      ∃ z ∈ ball ((0 : M.data.Parameter), ξ) r,
        gluedMap (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
            (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap))
          (M.cover.gluing (isSimpleCurve_of_isCurve hc).isStripMap hL') (M.pathLead a.1.1)
          (M.pathZero a.1.1) (z.1, z.2.1) = 0 ∧
        IsTautological H Pm Pp (M.curve z.2.1) (M.data.deform z.1) a.2 := by
  have := secondCountableTopology_structuresSplitOver (H := H) (V := V)
  have := secondCountableTopology_symmetricProduct (H := H)
  by_contra hnot
  obtain ⟨a, ha, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp, mem_iUnion] at hbad
  choose n' hmem using fun j => (hbad j).1
  choose Xn tXn cXn Pmn Ppn En un vn hcn _ hwn using hmem
  have hJlim : Tendsto (fun j => (a j).1) atTop (𝓝 ⟨_, hJ⟩) := (continuous_fst.tendsto _).comp ha
  have hA : IsEmbeddedApproximation H Js (fun j => ((a j).1.1 : H.StructureFamily)) x y ρs Pm Pp E
      u v w Pmn Ppn En un vn :=
    { curve := isSimpleCurve_of_isCurve hc
      tautological := hw
      curves := fun j => isSimpleCurve_of_isCurve (hcn j)
      converges := ⟨fun j => (a j).2, hwn, (continuous_snd.tendsto _).comp ha⟩
      embedded := hc
      embeddeds := hcn
      structures := (continuous_subtype_val.tendsto _).comp hJlim }
  have hJn : ∀ j, ((a j).1.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V :=
    fun j => (a j).1.2
  obtain ⟨b, Φ, hb, hΦ, hlim⟩ := hA.exists_deformedSource hV hJ hJn
    (hA.eventually_eulerCharacteristic_eq hV hVa hJ hJn) hord ht hcentre hsep
    fun q hq => (hE q hq).imp fun _ h => h.symm
  obtain ⟨η, hη, htend⟩ := M.exists_nearby_zeros (isSimpleCurve_of_isCurve hc) hV hJ hsep hE hJn
    hJlim hA.curves hb hΦ hlim hδ hη₀ hclose hp2 hp hL' ξ hξ hdom D hD hrange
  obtain ⟨j, ⟨hcurve, hzero⟩, ⟨hhom, hm, hP, -, -, hvΦ⟩, hball⟩ :=
    (hη.and (hΦ.and (htend.eventually (ball_mem_nhds _ hr)))).exists
  refine (hbad j).2 ⟨(b j, η j), hball, hzero, ?_⟩
  rw [hcurve]
  exact (hwn j).comp hhom.bijective hm hP hvΦ

end CurveModel

end BorderedFloer.Strips

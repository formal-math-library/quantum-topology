/-
The end at a collision of two levels from a regular model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsOfStories
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleWiring
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLevel
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsRay
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedChart

/-!
# The end at a collision from a regular model

At a curve of index one with two neighbouring sets of chords of a sequence of index two replaced
by their join, a model in which the equation is regular with a line as kernel, moved by
translation, splits the level of the join.  The height of this level sees the kernel, so the
zeros with offsets are a ray of orbits; where late nearby maps with the chords of the sequence
are translates of maps of nearby zeros, the orbits near the map are one end.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_isEndAt_collision`: **the end at a collision**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

/-- A surjection with a line as kernel, on which a functional is injective, has with the
functional a bijective product. -/
private theorem bijective_prod_of_finrank_ker {W L : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] {A : W →L[ℝ] L} {ℓ : W →L[ℝ] ℝ}
    (hA : Surjective A) (hker : Module.finrank ℝ A.ker = 1)
    (hinj : ∀ z, A z = 0 → ℓ z = 0 → z = 0) : Bijective (A.prod ℓ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => hinj z (congrArg Prod.fst hz)
    (congrArg Prod.snd hz), fun ⟨a, r⟩ => ?_⟩
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := A.ker) fun h0 =>
    one_ne_zero (hker.symm.trans (by rw [h0, finrank_bot]))
  have hℓ : ℓ g ≠ 0 := fun h0 => hg' (hinj g hg h0)
  obtain ⟨z, rfl⟩ := hA a
  refine ⟨z + ((r - ℓ z) / ℓ g) • g, Prod.ext ?_ ?_⟩
  · simp [show A g = 0 from hg]
  · simp [div_mul_cancel₀ _ hℓ]

/-- Two increasing sequences of heights of one curve, each level carrying a point, are equal. -/
private theorem heights_eq {X : Type*} {v : X → ℂ} {E : Set X} {m : ℕ} {t t' : Fin m → ℝ}
    (ht : StrictMono t) (ht' : StrictMono t') (h : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I)
    (h' : ∀ q ∈ E, ∃ i, v q = 1 + t' i * Complex.I) : t = t' := by
  have hsub : range t ⊆ range t' := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨q, hq, hvq⟩ := h i
    obtain ⟨j, hj⟩ := h' q hq
    exact ⟨j, by simpa using congrArg Complex.im (hj.symm.trans hvq)⟩
  refine StrictMono.range_inj ht ht' |>.1 (Set.eq_of_subset_of_ncard_le hsub ?_ (finite_range _))
  rw [Set.ncard_range_of_injective ht.injective, Set.ncard_range_of_injective ht'.injective]

namespace CurveModel

open Linear East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {Js : H.StructureFamily} {x y : H.Generator} {n₀ : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {L : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **The end at a collision.**  Let a model with the levels of a curve of index one, with the
join of two neighbouring sets in place of them in a strongly boundary monotone sequence of index
two, be regular with a line as kernel moved by translation.  If in every split of the level late
nearby maps are translates of maps of nearby zeros, the orbits near the map are one end. -/
theorem exists_isEndAt_collision (hc : H.IsEmbeddedCurve Js x y L Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (htwo : H.embeddedIndex x y n₀ ρs = 2) (hl : l + 1 < ρs.length)
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hn₀ : H.IsDomain u n₀)
    (hend : (l, H.translates (graph H w)) ∈ H.imageCollisionEnds Js x y n₀ ρs)
    {t : Fin L.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hcr : c < r)
    {ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p)
      (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) = 0)
    (hreg : Surjective (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
        (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
        (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)).ker = 1)
    (hmotion : ∀ a, M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
        (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) a = 0 →
      ∃ (b : ℝ → M.data.Parameter) (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (s : ℝ → ℝ),
        b 0 = 0 ∧ η 0 = ξ.1 ∧ s 0 = 0 ∧ ContinuousAt s 0 ∧ HasDerivAt b a.1 0 ∧
        HasDerivAt η a.2.1 0 ∧
        (∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source, M.curve (η r) q =
          M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η r) i q)) ∧
        ∀ ch : StripChart v, Disjoint ch.source (Pm ∪ Pp) → EqOn ch.toFun v ch.source →
          ∀ q ∈ ch.source, q ∉ (𝓡∂ 2).boundary X →
            ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u q ∈ φ.source →
              (fun r => φ (M.curve (η r) q) -
                φ (u (ch.invFun (M.data.deform (b r) q + s r * Complex.I)))) =o[𝓝 0]
                  fun r : ℝ => r)
    (he : Continuous e) (he' : Injective e)
    (hchart : ∀ o : Orbits.Space (tautMaps H Js x y n₀ ρs),
      ∃ Φ : OpenPartialHomeomorph (Orbits.Space (tautMaps H Js x y n₀ ρs)) ℝ, o ∈ Φ.source)
    (hnear : ∀ (hlL : l < L.length) (S : LevelSplit M (t ⟨l, hlL⟩)) (pt md tp : X → Fin (4 * k)),
      S.IsSplitAlong (ρs[l]'(l.lt_succ_self.trans hl)) (ρs[l + 1]'hl) pt md tp →
      ∀ wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      (∀ n, wn n ∈ tautMaps H Js x y n₀ ρs) → Tendsto wn atTop (𝓝 w) →
      ∃ (τ d : ℕ → ℝ) (e : ℕ → M.data.Parameter ×
          (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
            (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
        Tendsto d atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 (0, ξ)) ∧
        ∀ᶠ n in atTop, 0 < d n ∧ (e n).1.2 ⟨l, hlL⟩ = 0 ∧
          S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d n]
            ((p₀, (e n).1), (e n).2.1) ∧
          IsTautological H Pm Pp (S.splitCurve ![0, d n] (e n).2.1) (M.data.deform (e n).1)
            (translate (τ n) (wn n))) :
    ∃ N R, Orbits.IsEndAt (M := tautMaps H Js x y n₀ ρs) w N R := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hs := isSimpleCurve_of_isCurve hc
  have hlL : l < L.length := by
    rw [hL]
    simp
    omega
  have ⟨_, hcard, hone, _⟩ := hend
  obtain ⟨t₁, lab, ht₁, hlab, hch⟩ := hc.chords
  have hlevel := exists_centre_east hc hE
  obtain rfl : t = t₁ := heights_eq ht ht₁ (fun j => (hlevel j).imp fun q hq =>
    ⟨hq.1, hq.2.trans (hcentre j)⟩) fun q hq => ⟨_, (hch ⟨q, hq⟩).1⟩
  have hne₀ : ∃ q, u q ∉ x.1 := by
    obtain ⟨q, hq, -⟩ := hlevel ⟨l, hlL⟩
    refine ⟨q, fun hx => ?_⟩
    rw [← hc.asymptotic.1.2] at hx
    obtain ⟨q', hq', he⟩ := hx
    exact disjoint_left.1 hc.punctures.2.2.2 (.inl hq')
      ((hc.eq_puncture_iff q').1 (he.trans ((hc.eq_puncture_iff _).2 hq)))
  obtain ⟨ch, hchP, hchv, q₀, hq₀, hq₀b, hI⟩ := hs.exists_moving_point hJ M.data hne₀
  obtain ⟨S, pt, md, tp, hS, hray⟩ := exists_isSplitAlong (n := n₀) M hm hl (hL ▸ hc) hV hJ hcard L
    hL ht hlab hch hlL (by rw [htwo, hone]; norm_num)
  obtain ⟨γ, R, hcont, hinj, hmem, hcov⟩ := S.exists_collisionRay hc hV hJ hJ₀ hl hS hne hray hL ht
    hlab hch hlL rfl hn₀ hw (c₀ := ⟨l, hlL⟩) (hcentre _) hsep hp hp' hr hcr hξ hu hK hKeq hdom
    hzero (bijective_prod_of_finrank_ker hreg.1 hreg.2 fun z hz hz0 =>
      M.eq_zero_of_height_of_motion hs.isStripMap hc.boundary hp hp' hs hJ _ hu hmotion hlevel
        hsep hpatch (fun i hi => injective_mfderiv_centre M.data hc
          (fun s hs' => (hJ.2 s hs').1) hi) hchP hchv hq₀ hq₀b hI _ hz hz0)
    (hnear hlL S pt md tp hS)
  exact exists_isEndAt_of_eastRay he he' hchart (by rw [htwo]; norm_num)
    ⟨w, X, _, _, Pm, Pp, E, u, v, hc, hn₀, hw⟩ (.inr ⟨l, hl, hL, hend⟩) hcont hinj hmem hcov

end CurveModel

end BorderedFloer.Strips

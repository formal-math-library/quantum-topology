/-
The end at a weak splitting or shuffle, with the nearby maps covered.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearness
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleWiring

/-!
# The end at a join or an odd shuffle

At an embedded curve of index one with a weak splitting or shuffle in the place of one set of
chords, a regular model whose deformations unfold the branch points and move the heights gives one
end of the orbits of index two: the glued curves of matched zeros form a slab, and every map of an
embedded curve with the old chords near that of the curve is on it.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_isEndAt_double`: **the end**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer StripCover FloerAnalysis Function

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- Increasing numberings of the heights of the same points are the same. -/
private theorem heights_unique {X : Type} {E : Set X} {v : X → ℂ} {m : ℕ} {t t' : Fin m → ℝ}
    (ht : StrictMono t) (ht' : StrictMono t')
    (hcov : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I)
    (hsur : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I)
    (hcov' : ∀ q ∈ E, ∃ i, v q = 1 + t' i * Complex.I)
    (hsur' : ∀ i, ∃ q ∈ E, v q = 1 + t' i * Complex.I) : t = t' := by
  have key : ∀ {s : Fin m → ℝ}, (∀ q ∈ E, ∃ i, v q = 1 + s i * Complex.I) →
      (∀ i, ∃ q ∈ E, v q = 1 + s i * Complex.I) → range s = (fun q => (v q).im) '' E := by
    intro s h1 h2
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨q, hq, he⟩ := h2 i
      exact ⟨q, hq, by simp [he]⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, he⟩ := h1 q hq
      exact ⟨i, by simp [he]⟩
  exact (ht.range_inj ht').1 ((key hcov hsur).trans (key hcov' hsur').symm)

variable {X : Type} [TopologicalSpace X] [cX : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {τ : Finset (Fin (4 * k) × Fin (4 * k))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a join or an odd shuffle.**  Let an embedded curve with the chords `ρs.set l τ`,
`τ` a weak splitting or shuffle of `ρs[l]`, of index one where `ρs` has index two, carry a model
whose deformations unfold the branch points and move the heights, in which the equation is regular
with a line as kernel, whose vectors move by translation, and Fredholm in the sections.  Then the
orbits near its tautological map are one end. -/
theorem exists_isEndAt_double
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin (ρs.set l τ).length))
    (hv : IsStripMap v Pm Pp) {Js : H.structuresSplitOver V} (hJs : J p₀ = Js.1) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V) {Va : H.Surface → ℂ} (hVa : IsAngularField H Va) {hl : l < ρs.length}
    (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ) (hρs : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hc : H.IsEmbeddedCurve (Js.1 : H.StructureFamily) x y (ρs.set l τ) Pm Pp E u v)
    (hn : H.IsDomain u n)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : IsTautological H Pm Pp u v v₀) (hone : H.embeddedIndex x y n (ρs.set l τ) = 1)
    (htwo : H.embeddedIndex x y n ρs = 2) (hord : ∀ i, 2 ≤ M.data.order i)
    {t : Fin (ρs.set l τ).length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ i, M.data.centre i = 1 + t i * Complex.I)
    (hlevel : ∀ i, ∃ q ∈ E, v q = M.data.centre i) (hE : ∀ q ∈ E, ∃ i, M.data.centre i = v q)
    (hsep : Pairwise fun i i' => Disjoint (closedBall (M.data.centre i) (M.data.bump i).rOut)
      (closedBall (M.data.centre i') (M.data.bump i').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p}
    (hξ : ∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius)
    (hread : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₁ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ₁ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hzero : M.structureEquation hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ) = 0)
    (hreg : Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ)) ∧
      Module.finrank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ)).ker = 1)
    (hF : ContinuousLinearMap.IsFredholm ((M.structureDeriv hv (M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
      (.id ℝ M.data.Parameter) Js (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _)))
    (hmotion : ∀ a, M.structureDeriv hv (M.isFrame hc.boundary hv)
        (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) hK) hp'
        (.id ℝ M.data.Parameter) Js (0, ξ) a = 0 →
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
                  fun r : ℝ => r) :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (Js.1 : H.StructureFamily) x y n ρs) v₀ N L := by
  have hlt : l < (ρs.set l τ).length := by rwa [List.length_set]
  have hcov : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I := fun q hq =>
    (hE q hq).imp fun i hi => hi.symm.trans (hcentre i)
  have hsur : ∀ i, ∃ q ∈ E, v q = 1 + t i * Complex.I := fun i =>
    (hlevel i).imp fun q hq => ⟨hq.1, hq.2.trans (hcentre i)⟩
  obtain ⟨t₁, ht₁, hcov₁, hiff, -⟩ := (isSimpleCurve_of_isCurve hc).exists_chords_iff
  obtain rfl : t = t₁ := heights_unique ht ht₁ hcov hsur hcov₁ fun i => by
    obtain ⟨a, ha⟩ := hc.nonempty_chords _ (List.getElem_mem i.2)
    obtain ⟨q, hq, hvq, -⟩ := (hiff i a).1 ha
    exact ⟨q, hq, hvq⟩
  have hex := exists_nearby_matched (p := p) hl hlt M hc hn hv₀ hVo hpV hVa Js.2 hJs.symm hτ htwo
    hone hord ht hcentre hsep hcov hiff
  obtain ⟨R₀, hR₀, hnear⟩ := hex
  refine M.exists_isEndAt_of_set hv hJs (hVo.mem_nhds hpV) hτ hρs hc hn hv₀ hone htwo hp hp' hδ
    hcδ hξ hu hpatch hK hKeq hlevel hE hsep hzero hreg hmotion hR₀
    fun t' lab i₀ D cs ht' hlab hch hi₀ hR hD hpair U hU => ?_
  obtain rfl : t = t' := heights_unique ht ht' hcov hsur
    (fun q hq => ⟨_, (hch ⟨q, hq⟩).1⟩) fun i => by
      obtain ⟨a, ha⟩ := hc.nonempty_chords _ (List.getElem_mem i.2)
      obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i, a) ∈ {e : Fin (ρs.set l τ).length ×
        (Fin (4 * k) × Fin (4 * k)) | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]'e.1.2} from ha)
      exact ⟨q, q.2, by rw [(hch q).1, hq]⟩
  obtain rfl : i₀ = ⟨l, hlt⟩ := Fin.ext hi₀
  have hchord : ∀ b, H.HasChord u (D.puncture b) (cs b) := fun b => by
    obtain ⟨hb, he⟩ := hpair b
    simpa [he] using (hch ⟨_, hb⟩).2
  exact hnear D hR hD hchord hv hc.boundary hδ₁ hη₁ hclose hp hp' _ ξ hread
    (hcδ.trans_le hδ.le_radius) hξ hzero hF U hU

end BorderedFloer.Strips.CurveModel

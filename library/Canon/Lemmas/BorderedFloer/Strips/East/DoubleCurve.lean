/-
The curves glued at two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueChords
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueEmbedded
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueEquation
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueFacts
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueLabels
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueTautological
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueValues
import Canon.Lemmas.BorderedFloer.Strips.East.SimpleCriterion

/-!
# The curves glued at two merging sheets

At a matched zero near a curve with two merging sheets the glued surface with its two projections
has the boundary behaviour of a curve with the chords of the two preimages, and its sheets solve
the equation of the parameter.  So it is a simple curve, in the class of the curve near it and, by
the count of the ramification, an embedded one.

## Main results

* `BorderedFloer.Strips.East.DoublePair.IsGlued.isSimpleCurve_gluedCurve`: simple curves.
* `BorderedFloer.Strips.East.DoublePair.eventually_isCurve_gluedCurve`: embedded curves in the
  class of the curve with the merging sheets.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis DiscBranchedCover CauchyTransform

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {D : DoublePair M t₀}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
  {η : Fin M.cover.size → TR.StripSections 1 p}

namespace IsGlued

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ}
  {i : X → X'} {j : ℂ → X'} (h : D.IsGlued b β s f i j)
include h

/-- **The glued data form a simple curve** once the map is continuous, has the boundary behaviour
of a curve, misses the middle of the ray of the basepoint and solves the equation on the sheets
off finitely many values. -/
theorem isSimpleCurve_gluedCurve {K : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hasymp : (InjOn (D.gluedCurve s η i j) (i '' Pm) ∧
        D.gluedCurve s η i j '' (i '' Pm) = x.1) ∧
      InjOn (D.gluedCurve s η i j) (i '' Pp) ∧ D.gluedCurve s η i j '' (i '' Pp) = y.1)
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hV : V ∈ 𝓝 H.puncture) (hu : Continuous (D.gluedCurve s η i j))
    (hpunct : ∀ q, D.gluedCurve s η i j q = H.puncture ↔ q ∈ D.gluedEast s i j)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X' \ (i '' Pm ∪ i '' Pp ∪ D.gluedEast s i j),
      ((gluedProj f q).re = 1 ∧ D.gluedCurve s η i j q ∈ H.alphaSet) ∨
        ((gluedProj f q).re = 0 ∧ D.gluedCurve s η i j q ∈ H.betaSet))
    (hmono : ∀ t : ℝ,
      (∀ j', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = t * Complex.I ∧
        D.gluedCurve s η i j q ∈ range (H.beta j')) ∧
      (∀ i', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = 1 + t * Complex.I ∧
        D.gluedCurve s η i j q ∈ range (H.alpha i')) ∧
      ∀ i', {q | q ∉ i '' Pm ∪ i '' Pp ∪ D.gluedEast s i j ∧
        gluedProj f q = 1 + t * Complex.I ∧
        D.gluedCurve s η i j q ∈ range (H.arc i')}.Subsingleton)
    (hchords : ∃ (t : Fin ρs.length → ℝ)
      (lab : D.gluedEast s i j → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : D.gluedEast s i j, gluedProj f q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (D.gluedCurve s η i j) q (lab q).2)
    (hmiss : ∀ q, D.gluedCurve s η i j q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ))
    {B : Set ℂ} (hB : B.Finite)
    (hsec : ∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ σ : ℂ → X',
      ContinuousOn σ O → (∀ z ∈ O, σ z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (σ z) = z) →
        IsSurfaceCurveOn K (D.gluedCurve s η i j ∘ σ) id O) :
    IsSimpleCurve H K x y ρs (i '' Pm) (i '' Pp) (D.gluedEast s i j) (D.gluedCurve s η i j)
      (gluedProj f) := by
  have := h.surface.1
  have := h.surface.2
  exact isSimpleCurve_of_discMap h.isDiscMap.1 h.isDiscMap.2 (fun _ => rfl)
    (fun _ => h.map_eq_one_iff.symm) (fun _ => h.map_eq_neg_one_iff.symm) hu hK hV hbd hpunct
    hasymp hmono hchords hmiss hB hsec

end IsGlued

variable [BorderedRiemannSurface X] [CompactSpace X]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The curves glued at two merging sheets.**  Near the parameter and family of an embedded
curve of index one less, every glued surface of a matched zero is with its two projections an
embedded curve in the same class with the chords which the pair resolves. -/
theorem eventually_isCurve_gluedCurve {n : H.Surface → ℤ} {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} {t : Fin (ρs.set l τ).length → ℝ}
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))}
    {i₀ : Fin (ρs.set l τ).length} (D : DoublePair M (t i₀))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (h : H.IsEmbeddedCurve Js x y (ρs.set l τ) Pm Pp E u v) (hn : H.IsDomain u n)
    (hV : V ∈ 𝓝 H.puncture)
    (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hindex : H.embeddedIndex x y n ρs = H.embeddedIndex x y n (ρs.set l τ) + 1)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hp : 2 < p) (hp' : p ≠ ⊤) (ht : StrictMono t)
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hi₀ : (i₀ : ℕ) = l) (hD : D.HasChords ρs[l] τ cs)
    (hpair : ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
      ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
        (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
        H.IsEmbeddedCurve (J a.2.1.1) x y ρs (i '' Pm) (i '' Pp) (D.gluedEast a.1 i j)
            (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) ∧
          H.IsDomain (D.gluedCurve a.1 a.2.2 i j) n := by
  by_cases hR : D.radius ≤ 1 / 2
  swap
  · exact .of_forall fun a _ β X' _ _ f i j hg => absurd hg.radius_le hR
  have hs := isSimpleCurve_of_isCurve h
  filter_upwards [D.eventually_innerValue hv hbd hp hp' h.avoids hδ hc hη₀ hu,
    D.eventually_glueFacts hv hbd hp hp' hs.toIsCurveData hD hδ hc hη₀ hu,
    D.eventually_isSurfaceCurveOn_gluedCurve hv hbd hp hp'
      (fun q hq => h.punctures.2.1 (.inr hq)) h.avoids hδ hc hη₀ hu,
    D.eventually_monotone_gluedCurve hv hbd hp hp' hs hD hδ hc hη₀ hu,
    DoublePair.eventually_glued_chords hv hbd hs.toIsCurveData hV hp hp' ht hlab hch hi₀ D hD
      hpair hδ hc hη₀ hu,
    D.eventually_isDomain hv hbd hp hp' hR hs hJs hn hδ hc hη₀ hu,
    D.eventually_isCurve hV hJs h hn List.length_set.symm hindex hne η₀]
    with a hval hfacts heq hmono hchords hdom hcurve hz β X' _ _ f i j hg
  have hsmall : ∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius :=
    fun z hz' => (hval hz z hz').1
  obtain ⟨hU, hpunct, hside, hasymp, hmiss, -⟩ := hfacts hz β X' f i j hg
  obtain ⟨B, hB, hsec⟩ := heq hz β X' f i j hg
  have hK := M.split _ hz.regular.1.1
  have hsimple := hg.isSimpleCurve_gluedCurve hasymp hK hV hU hpunct hside
    (hmono hz hsmall β X' f i j hg) (hchords hz hsmall β X' f i j hg hU B hB hsec) hmiss hB hsec
  have hdomain := hdom hz β X' f i j hg _ _ _ _ _ hsimple hK
  exact ⟨hcurve β X' f i j hg _ _ hsimple hdomain, hdomain⟩

end BorderedFloer.Strips.East.DoublePair

end

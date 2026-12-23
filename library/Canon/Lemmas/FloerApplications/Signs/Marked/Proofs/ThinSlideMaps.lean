/-
Lemmas only: the signed triangle maps of marked thin slides, from cycles and counts.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlide
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleMaps
import Canon.Lemmas.FloerApplications.Signs.Slide.PointedTriple
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSpan
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinZone

/-!
# The signed triangle maps of marked thin slides

On a rigid marking the further points are a witness in the avoided set of a slide, so for small
parameters the lower circles, the circles before the slide and the thin family form an admissible
triple, the thin family is spanned by the circles before the slide and their generators are joined.
So the signed maps follow from signed ends, base systems, cycles on the middle pairs and one
triangle from each generator to its translate (Ozsváth and Szabó, Section 9.2).

## Main definitions

* `FarFloer.Signs.HasThinMiddleCycles`: every generator of the middle pair is a cycle.
* `FarFloer.Signs.HasThinSlideCounts`: the counts.

## Main results

* `FarFloer.Signs.hasThinSlideMaps_of_counts`: the maps of thin slides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- **The middle pairs of thin slides.**  For small parameters, on an admissible pair of the
circles before a slide off both kinds of points and the thin family, every generator is a cycle of
some system at a path near the complex structure in each generic set. -/
def HasThinMiddleCycles : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideFrame D.Surface D.d (range D.w ∪ (z : Set D.Surface)))
    (hcore : IsDiagramFamily D B.coreCurve),
    ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
        (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η)),
        (withCircles hcore hc hbc).IsAdmissible →
        ∀ (A : AnalyticData (withCircles hcore hc hbc))
          (θ : (withCircles hcore hc hbc).Generator)
          (Good : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop),
          A.HoldsForGenericPath Good →
          ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
            ∃ J ∈ O, A.IsPath J ∧ Good J ∧
              ∃ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ B.coreCurve))
                  (torus (range ∘ thinFamily B ν η)),
                blockedDifferential (D := withCircles hcore hc hbc) z o J (single θ 1) = 0

/-- **The counts of thin slides.**  On rigid diagrams, for translates in given neighbourhoods of
the crossings and small parameters, on the admissible triple of the slide some generator of the
circles before it and the thin family has near the complex structure one triangle from each
generator to its translate. -/
def HasThinSlideCounts : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideFrame D.Surface D.d (range D.w ∪ (z : Set D.Surface)))
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve),
    IsRigid (withCircles ha hcore hx) z →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    ∃ N : D.Surface → Set D.Surface,
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      ∀ (Q Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (q : D.Surface → ZMod 4 → D.Surface), IsWindowData a B.coreCurve Q Kw circ lo hi ch q →
        ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T T',
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
            ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
              (hac : CurveFamily.Crosses a (thinFamily B ν η))
              (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
              (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅),
              IsRigid (withCircles ha hc hac) z →
              (moveTriple ha hcore hc hx hbc hac h3).IsAdmissible →
              ∀ Δ : MultiAnalyticData (moveTriple ha hcore hc hx hbc hac h3),
                ∃ θ : ↥(torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η)),
                  HasNearTriangleCounts z Δ θ.1 (IsTranslateBy a T)

/-- **The signed triangle maps of thin slides**, from signed ends, base systems, cycles and
counts. -/
theorem hasThinSlideMaps_of_counts (hends : HasSignedEnds) (hbase : HasBaseTriangleSystems)
    (hcycles : HasThinMiddleCycles) (hcounts : HasThinSlideCounts) : HasThinSlideMaps := by
  intro D z B a ha hcore hx hR harc hcorners
  obtain ⟨N, hN, hcounts⟩ := hcounts D z B a ha hcore hx hR harc hcorners
  refine ⟨N, hN, fun Q Kw circ lo hi ch q hfar => ?_⟩
  obtain ⟨ν₁, hν₁, hcounts⟩ := hcounts Q Kw circ lo hi ch q hfar
  obtain ⟨ν₂, hν₂, hcycles⟩ := hcycles D z B hcore
  obtain ⟨ν₀, hν₀, hparam⟩ := exists_thinZone (B := B) isOpen_univ (subset_univ _)
  refine ⟨min ν₀ (min ν₁ ν₂), lt_min hν₀ (lt_min hν₁ hν₂), fun ν hν => ?_⟩
  filter_upwards [hcounts ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
    hcycles ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩,
    hparam ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩,
    eventually_isAdmissible_thinTriple ha hcore hx subset_union_left subset_union_right
      (isCircleWitness_of_isRigid hR) hcorners hν.1]
    with η hη hcyc ⟨P, _⟩ hadm T T' H hc hac hRc
  obtain ⟨h3, hadm⟩ := hadm P hc hac
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData
    (moveTriple ha hcore hc hx (crosses_core_thinFamily P) hac h3)
  obtain ⟨θ, hcount⟩ := hη T T' H hc hac _ h3 hRc hadm Δ
  exact ⟨θ.1, θ.2.1, θ.2.2, hasSignedTriangleMaps_of_triple hends hbase hadm
    (fun p hp => ⟨fun h => hR.notMem_circleSet hp (Or.inl h),
      fun h => hR.notMem_circleSet hp (Or.inr h), fun h => hRc.notMem_circleSet hp (Or.inr h)⟩)
    (exists_sum_degree_thinFamily P fun l => (hc.isSmoothEmbedding l).isEmbedding.continuous)
    (fun y y' => nonempty_whitneyClass_thinFamily P D.isOfType y.2 y'.2) θ _ Δ
    (hcyc hc (crosses_core_thinFamily P) (hadm.pair (show (1 : Fin 3) ≠ 2 by decide))
      (Δ.pairData 1 2 (by decide)) θ)
    hcount⟩

end FarFloer.Signs

end

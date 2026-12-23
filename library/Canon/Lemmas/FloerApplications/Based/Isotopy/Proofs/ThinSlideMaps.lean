/-
Lemmas only: the signed triangle maps of thin slides, from cycles and counts on their triples.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlidePairs
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NearMaps
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSpan

/-!
# The signed triangle maps of thin slides

With one basepoint the lower circles, the circles before a thin slide and the thin family make,
for small parameters, an admissible triple: the last two families are combinations of each other
and their generators are joined.  So if some systems for all tamed paths carry systems for
triangles, the signed ends hold, the signed hat differential of the last two families is zero for
some system and some generator of them has one rigid triangle from each generator to its
translate, every system of either outer pair has one of the other with signed maps near the complex
structure (Ozsváth and Szabó, Section 9.2).

## Main definitions

* `FarFloer.Based.HasThinMiddleCycles`: every generator of the middle pair is a cycle.
* `FarFloer.Based.HasThinSlideCounts`: the counts.

## Main results

* `FarFloer.Based.hasThinSlideMaps_of_counts`: the maps of thin slides.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple eventually_isAdmissible_thinTriple)
open FarFloer.Signs (SlideFrame thinFamily thinCorners IsThinTranslates IsWindowData IsTranslateBy
  exists_thinZone crosses_core_thinFamily exists_sum_degree_thinFamily exists_sum_degree_coreCurve
  nonempty_whitneyClass_thinFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Based

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- **The middle pairs of thin slides.**  With one basepoint and small parameters, on an
admissible triple of lower circles, the circles before a slide and the thin family some system of
the last two has, in every neighbourhood of the complex structure, a good path with zero signed
hat differential. -/
def HasThinMiddleCycles : Prop :=
  ∀ (D : BasedDiagram) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (hcore : IsDiagramFamily D B.coreCurve), D.k = 1 → range D.w ⊆ K →
    ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
        (hc : IsDiagramFamily D (thinFamily B ν η)) (hab : CurveFamily.Crosses a B.coreCurve)
        (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
        (hac : CurveFamily.Crosses a (thinFamily B ν η))
        (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅),
        (withTriple ha hcore hc hab hbc hac h3).IsAdmissible →
        ∀ Δ : MultiAnalyticData (withTriple ha hcore hc hab hbc hac h3),
          ∃ obc : Systems (Δ.pairData 1 2 (by decide)),
            ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
              ∃ J ∈ O, Δ.IsGoodPath 4 1 2 (by decide) J ∧ hatSigned obc J = 0

/-- **The counts of thin slides.**  With one basepoint and a witness off the circles, for
translates in given neighbourhoods of the crossings and small parameters, on the admissible triple
of the slide some generator of the circles before it and the thin family has, on generic families
near the complex structure, one rigid triangle from each generator to its translate. -/
def HasThinSlideCounts : Prop :=
  ∀ (D : BasedDiagram) (K : Set D.Surface) (B : SlideFrame D.Surface D.d K)
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve)
    (Tw : Set D.Surface), D.k = 1 → range D.w ⊆ K → Tw ⊆ K →
    IsCircleWitness (range D.w) Tw a B.coreCurve →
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
              (withTriple ha hcore hc hx hbc hac h3).IsAdmissible →
              ∀ Δ : MultiAnalyticData (withTriple ha hcore hc hx hbc hac h3),
              ∃ θ : (withTriple ha hcore hc hx hbc hac h3).Generator 1 2,
                ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
                ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
                  (Δ.pairData 1 2 (by decide)).IsPath J₂ →
                  (Δ.pairData 0 2 (by decide)).IsPath J₃ →
                  ∀ P, HoldsForGenericTriangleFamily (range ∘ a) (range ∘ B.coreCurve)
                      (range ∘ thinFamily B ν η) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
                    ∃ Kf, P Kf ∧
                      ∀ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ B.coreCurve)))
                        (v : ↥(torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η))),
                        IsTranslateBy a T x.1 v.1 →
                        (rigidTriangles (range ∘ a) (range ∘ B.coreCurve)
                          (range ∘ thinFamily B ν η) D.w Kf x.1 θ.1 v.1).ncard = 1

/-- **The signed triangle maps of thin slides**, from systems for triangles over all tamed paths,
signed ends, cycles and counts. -/
theorem hasThinSlideMaps_of_counts
    (hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2)
    (hends : HasHatSignedEnds) (hcycles : HasThinMiddleCycles) (hcounts : HasThinSlideCounts) :
    HasThinSlideMaps := by
  intro D K B a ha hcore hx Tw hk hwK hTK hwit harc hcorners
  obtain ⟨N, hN, hcounts⟩ := hcounts D K B a ha hcore hx Tw hk hwK hTK hwit harc hcorners
  refine ⟨N, hN, fun Q Kw circ lo hi ch q hfar => ?_⟩
  obtain ⟨ν₁, hν₁, hcounts⟩ := hcounts Q Kw circ lo hi ch q hfar
  obtain ⟨ν₂, hν₂, hcycles⟩ := hcycles D K B hcore hk hwK
  obtain ⟨ν₀, hν₀, hparam⟩ := exists_thinZone (B := B) isOpen_univ (subset_univ _)
  refine ⟨min ν₀ (min ν₁ ν₂), lt_min hν₀ (lt_min hν₁ hν₂), fun ν hν => ?_⟩
  filter_upwards [hcounts ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩,
    hcycles ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩,
    hparam ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩,
    eventually_isAdmissible_thinTriple ha hcore hx hwK hTK hwit hcorners hν.1]
    with η hη hcyc ⟨P, _⟩ hadm T T' H hc hac _
  obtain ⟨h3, hadm⟩ := hadm P hc hac
  set hbc := crosses_core_thinFamily P
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (withTriple ha hcore hc hx hbc hac h3)
  obtain ⟨θ, hcount⟩ := hη T T' H hc hac hbc h3 hadm Δ
  obtain ⟨obc, hzero⟩ := hcyc a ha hc hx hbc hac h3 hadm Δ
  have hθ : HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) obc θ := fun O hO => by
    obtain ⟨J, hJ, hgood, h0⟩ := hzero O hO
    exact ⟨J, hJ, hgood, by rw [h0, LinearMap.zero_apply]⟩
  have hd : 2 ≤ D.d := by
    have h : 1 < Fintype.card (Fin D.d) := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rwa [Fintype.card_fin] at h
  have hcont : ∀ l, Continuous (thinFamily B ν η l) := fun l =>
    (hc.isSmoothEmbedding l).isEmbedding.continuous
  have hjoined : ∀ y y' : ↥(torus (range ∘ B.coreCurve) ∩ torus (range ∘ thinFamily B ν η)),
      Nonempty (WhitneyClass (torus (range ∘ B.coreCurve)) (torus (range ∘ thinFamily B ν η))
        (y : SymmetricProductSpace D.Surface D.d) y') := fun y y' =>
    nonempty_whitneyClass_thinFamily P D.isOfType y.2 y'.2
  refine ⟨θ.1, θ.2.1, θ.2.2, Δ.pairData 0 2 (by decide), Δ.pairData 0 1 (by decide),
    fun o' => ?_, fun o => ?_⟩
  · obtain ⟨o, ho⟩ := exists_thirdSystem_hatMap (Δ := Δ) hadm hends
      (hbase Δ hadm) hjoined hθ (Or.inl hd) (exists_sum_degree_thinFamily P hcont) o'
    exact ⟨o, ho.hasNearHatMaps hcount⟩
  · obtain ⟨o', ho⟩ := exists_firstSystem_hatMap (Δ := Δ) hadm hends
      (hbase Δ hadm) hjoined hθ (Or.inl hd) (exists_sum_degree_coreCurve P hcont) o
    exact ⟨o', ho.hasNearHatMaps hcount⟩

end FarFloer.Based

end

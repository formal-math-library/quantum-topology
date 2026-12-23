/-
Lemmas only: one rigid triangle from each generator to its translate across a thin slide.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Counts.Proofs.RegionCounts
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinTriangles

/-!
# The counts of thin slides

A generator and its translate across a thin slide bound small triangles with the rising zeros of
the thin circles over their cores.  They are in separate bands and keep clear of the falling
zeros, so a multi-periodic domain of the triple that is non-negative off them is trivial, and for
paths near the complex structure there is one rigid triangle.

## Main results

* `FarFloer.Based.exists_thinSlideCounts`: the counts with any number of basepoints.
* `FarFloer.Based.hasThinSlideCounts`: the counts.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple)
open FarFloer.Signs (SlideFrame IsThinTranslates IsTranslateBy exists_thinTriangles thinCorners
  thinFamily thinTop)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K}
  {a : Fin D.d → Circle → D.Surface}

/-- **The counts of thin slides**, with any number of basepoints.  For translates in given
neighbourhoods of the crossings and small parameters there is, on generic families near the complex
structure, one rigid triangle through the rising zeros from each generator to its translate. -/
theorem exists_thinSlideCounts (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hx : CurveFamily.Crosses a B.coreCurve) {Tw : Set D.Surface} (hwK : range D.w ⊆ K)
    (hTK : Tw ⊆ K) (hwit : IsCircleWitness (range D.w) Tw a B.coreCurve)
    (harc : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a))
    (hcorners : Disjoint (thinCorners B) (circleSet a)) :
    ∃ U : D.Surface → Set D.Surface, (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, U p ∈ 𝓝 p) ∧
      ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        (∀ l, thinTop B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) ∧
        ∀ (Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
          (T T' : D.Surface → D.Surface), IsThinTranslates B ν η a Kw circ lo hi U T T' →
          ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
            (hac : CurveFamily.Crosses a (thinFamily B ν η))
            (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
            (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅),
            (withTriple ha hcore hc hx hbc hac h3).IsAdmissible →
            ∀ (Δ : MultiAnalyticData (withTriple ha hcore hc hx hbc hac h3))
              (θ : (withTriple ha hcore hc hx hbc hac h3).Generator 1 2),
              θ.1 = SymmetricProductSpace.mk (thinTop B ν η) →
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
                          (range ∘ thinFamily B ν η) D.w Kf x.1 θ.1 v.1).ncard = 1 := by
  have : PreconnectedSpace D.Surface := D.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨U, hU, htri⟩ := exists_thinTriangles
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint)
    ha.isSmoothEmbedding
    (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint) hx harc
    hcorners
  refine ⟨U, hU, ?_⟩
  filter_upwards [htri] with ν htri
  filter_upwards [htri] with η ⟨P, htop, htri⟩
  refine ⟨htop, fun Kw circ lo hi T T' H hc hac hbc h3 hadm Δ θ hθ => ?_⟩
  suffices hregions : _ from Signs.exists_nhds_forall_ncard_regions Δ
    (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    (show (0 : Fin 3) ≠ 2 by decide) hadm θ (R := IsTranslateBy a T) hregions
  intro x v hxv
  obtain ⟨p, hp, hpx, hpv⟩ := hxv
  obtain ⟨-, q, hq, hqx⟩ := x.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqx.trans hpx.symm)
  obtain ⟨R, E, Φ, Ψ, χ, hR, hd, hcore', hthin', hvert, hK, hzero⟩ :=
    htri Kw circ lo hi U T T' H (fun _ _ => subset_rfl) p τ
      fun c => ⟨hp c, by rw [hτ]; exact hq (τ c)⟩
  have hnK : ∀ c, ∀ y ∈ K, y ∉ R c := fun c y hy h => disjoint_left.1 (hK c) h hy
  refine ⟨τ, R, E, Φ, Ψ, χ, hR, hd, hcore', hthin', ?_, ?_, ?_,
    fun m c => hnK c _ (hwK ⟨m, rfl⟩), fun φ hφ hpos y hy => ?_⟩
  · exact hpx.symm.trans (congrArg _ (funext fun c => (hvert c).1.symm))
  · simp only [hθ, fun c => (hvert c).2.2]
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, rfl⟩
  · exact hpv.symm.trans (congrArg _ (funext fun c => (hvert c).2.1.symm))
  · obtain ⟨m, -⟩ := (ha.component y fun h => hy.2 (mem_iUnion.2 ⟨0, h⟩)).exists
    exact hzero (range D.w) Tw ⟨_, mem_range_self m⟩ hwK hTK hwit
      (fun i _ h => (withTriple ha hcore hc hx hbc hac h3).exists_isCrossingChart i h) h3
      (withTriple ha hcore hc hx hbc hac h3).dense_compl_curves φ hφ
      (fun z hz hzR => hpos z ⟨hzR, hz⟩) y hy.2

/-- **The counts of thin slides.** -/
theorem hasThinSlideCounts : HasThinSlideCounts := by
  intro D K B a ha hcore hx Tw _ hwK hTK hwit harc hcorners
  obtain ⟨U, hU, hcount⟩ := exists_thinSlideCounts ha hcore hx hwK hTK hwit harc hcorners
  refine ⟨U, hU, fun Q Kw circ lo hi ch q _ => ?_⟩
  obtain ⟨ν₁, hν₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hcount
  refine ⟨ν₁, hν₁, fun ν hν => ?_⟩
  filter_upwards [hev hν] with η ⟨htop, hη⟩ T T' H hc hac hbc h3 hadm Δ
  exact ⟨⟨SymmetricProductSpace.mk (thinTop B ν η), ⟨_, fun l => (htop l).1, rfl⟩,
    ⟨_, fun l => (htop l).2, rfl⟩⟩, hη Kw circ lo hi T T' H hc hac hbc h3 hadm Δ _ rfl⟩

end FarFloer.Based

end

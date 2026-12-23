/-
Proof of the positivity of the domains of holomorphic discs and of the energy bound.
-/
import Canon.FloerAnalysis.PositivityEnergy.Statements
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# Positivity of domains and the energy bound, proved

The positivity is local at the marked points and spreads over the regions; the energy is bounded
by the signed area of the disc, which the multiplicities at the marked points bound.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

attribute [local instance 10000] NormedField.toNormedCommRing

namespace FloerAnalysis

/-- **Positivity of domains and the energy bound**, proved.

Route: Ozsváth and Szabó, Lemma 3.2 (positivity) is `hasClassMultiplicity_nonneg`: positivity of
intersections at the marked points (`Positivity.nonneg_of_nonempty_unparametrizedModuli`) spreads
over each region (`CLS.hasClassMultiplicity_of_mem_connectedComponentIn`); a class with zero
domain has discs without energy, which are constant
(`eq_of_mem_moduliSpace_of_energy_eq_zero`).  Lemma 3.5 (energy) is `exists_energy_le_mul`.
Departures: the energy is finite by regularity up to the boundary and decay at the ends
(`holomorphicDisk_isSmooth_and_decays_proved`, `EN.energy_ball_ne_top`); in place of the
lift to a branched cover and a Kähler form on the symmetric product, the disc is lifted locally
off the finitely many points of the diagonal (`finite_diagonalPreimage`, `exists_smoothLift`) and
the area formula counts its signed intersections with the divisors (`exists_energy_le_of_counts`,
`hasMultiplicity_sum_sign`), with taming constants from compactness
(`exists_isTamedField_of_path`). -/
theorem exists_metric_forall_domain_nonneg_and_energy_le_proved (D : PointedDiagram) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p,
      ∀ (A : AnalyticData D)
        (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
        A.IsPath J → ∀ (x y : D.Generator)
          (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
            (HeegaardFloer.torus (Set.range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
          (∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
              (HeegaardFloer.torus (Set.range ∘ D.lower))
              (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
            ∃ f : D.Surface → ℤ, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
              (∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), 0 ≤ f p) ∧
              ((∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), f p = 0) →
                ∀ z, u z = x)) ∧
            ∃ C : NNReal, ∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
                (HeegaardFloer.torus (Set.range ∘ D.lower))
                (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
              ∀ v : ℂ → SymmetricProductSpace D.Surface D.d,
                (∀ z : Metric.closedBall (0 : ℂ) 1, v z = u z) →
                energy G (Metric.ball 0 1) v ≤ C := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := by
    refine ⟨?_⟩
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  refine ⟨G, fun A J hJ x y φ => ?_⟩
  obtain ⟨-, ⟨hBfin, hBoff, hdata⟩, -⟩ := A.exists_isNearlySymmetric
  have ha : ∀ k, IsClosed ((Set.range ∘ D.lower) k) := fun k =>
    (isCompact_range (D.lower_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hb : ∀ k, IsClosed ((Set.range ∘ D.upper) k) := fun k =>
    (isCompact_range (D.upper_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hN : IsChartNull (⋃ k, (Set.range ∘ D.lower) k ∪ (Set.range ∘ D.upper) k) := by
    rw [iUnion_union_distrib]
    exact (isChartNull_iUnion fun k => isChartNull_range
      (D.lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_iUnion fun k => isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)
  obtain ⟨C, hC⟩ := exists_energy_le_mul G ha hb hN A.meetsEveryRegion hdata hJ
  have hbound : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) x y φ, ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
    intro u hu M hM
    obtain ⟨hsm, hends⟩ := holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y φ u hu
    exact hC x y φ u hu (EN.energy_ball_ne_top hsm hends) M hM
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨f, hf, hf0⟩ :=
      exists_nonneg_isDomain ha hb A.meetsEveryRegion hdata.1 hdata.2.2.1 hJ.2.1 hu
    refine ⟨f, hf, hf0, fun hzero => eq_of_mem_moduliSpace_of_energy_eq_zero G hu ?_⟩
    refine le_antisymm ((hbound u hu 0 fun z hz n hn => ?_).trans_eq (by simp)) zero_le
    have hz' : z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper) := fun h =>
      Set.disjoint_left.1 hBoff hz (by rw [iUnion_union_distrib]; exact h)
    rw [(hf z hz' n).1 hn, hzero z hz']
    simp
  · obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
    refine ⟨C * M, fun u hu v hv => ?_⟩
    rw [energy_congr_of_eqOn G isOpen_ball (v := diskExtension u) fun z hz => by
      rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
      exact hv ⟨z, ball_subset_closedBall hz⟩]
    exact (hbound u hu M hM).trans_eq (by simp)

end FloerAnalysis

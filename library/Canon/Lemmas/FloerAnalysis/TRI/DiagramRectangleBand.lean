/-
Zeros of the band equation of a multi-diagram are rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandZeros
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModuliLocal
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMovedEnds

/-!
# Band rectangles of a multi-diagram

Near the section of a rectangle in a chart family a zero of the band equation is smooth inside and
is read from a map with the boundary of a rectangle, and on a multi-diagram such a map, holomorphic
inside for a family with coordinates moved at the vertices, is smooth up to the edges.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasBandRectangles`: the property for a multi-diagram.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Punctured (PuncturedSections puncturedDomain rep)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Band rectangles of a multi-diagram**: near zeros of the equation are rectangles. -/
theorem hasBandRectangles (hij : i ≠ j) (hlo : l ≠ o) (hio : i ≠ o) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P σ)
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) :
    HasBandRectangles (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin D.d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace D.Surface D.d)
  intro x y z v h δ hC u hh5 hδ _ Φ Ψ V₀ W₀ ρ R hc ξ hξ
  obtain ⟨R', hab⟩ :=
    hcoef x y z v h hh5 Φ Ψ V₀ W₀ ρ R hc univ _ isOpen_univ (hJ.isSmoothRectangleFamilies 0)
  have hcont : Continuous fun ζ : ℝ × PuncturedSections D.d hC p =>
      (((0 : EuclideanSpace ℝ (Fin 0)), ζ.1), ζ.2) := by fun_prop
  have hmem : (((0 : EuclideanSpace ℝ (Fin 0)), δ), ξ) ∈
      puncturedDomain (univ ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨mem_univ _, abs_lt.1 hδ⟩, hξ.exists_norm_le⟩
  filter_upwards [(hcont.tendsto _).eventually
    ((Punctured.isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hmem)]
    with ζ hζ h0
  obtain ⟨⟨-, hδ'⟩, hr⟩ := hζ
  have hpos : 0 < h + ζ.1 := by
    linarith [(add_mem_Icc_of_abs_lt_bandRadius (abs_lt.2 hδ')).1, hc.height_pos]
  refine hc.exists_smoothRectangle_of_band_zero hp hp' (abs_lt.2 hδ') hab ⟨mem_univ _, hδ'⟩
    ?hsq ?hreg hr h0
  · intro w hw q η
    exact (hJ.nearlySymmetric (h + ζ.1, w) ⟨hpos, ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hw⟩).1.1 0
      (left_mem_Icc.2 zero_le_one) q η
  · intro w hw hsm heq
    exact Δ.isHolomorphicRectangle_of_moved hij hlo hio hJ hpos hw hsm heq

end FloerAnalysis.MultiAnalyticData

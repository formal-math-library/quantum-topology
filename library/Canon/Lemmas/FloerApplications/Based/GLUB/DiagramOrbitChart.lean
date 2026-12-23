/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.EndsReduction
import Canon.Lemmas.FloerApplications.Based.GLUA.RegularInChart
import Canon.Lemmas.FloerApplications.Based.TR.RegularManifold
import Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart

/-!
# Charts of the orbit spaces of index two on a diagram, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter
open HeegaardFloer (strip realVectors IsWhitneyDisk WhitneyClass IsMaslovIndex moduliSpace)

noncomputable section

namespace FarFloer.Based.GLUB

open FloerAnalysis
open FloerAnalysis.GLUB

variable {D : BasedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : A.PathsOf}
  {x z : D.Generator} {φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1}

/-- **Charts of the orbit space in index two.**  If the discs of the class `φ` of index two are
regular, smooth up to the edges and have exponential ends, every point of `M(φ) / ℝ` has a chart
on the line. -/
theorem exists_chart_of_index_two (hp : 2 < p) (hp' : p ≠ ⊤) (hindex : TR.HasDiscIndex A p)
    (hdiscs : ∀ u, TR.IsDisc A J x z u → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 z.1)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ, TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 u)
    (m : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ) :
    ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1
      (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 φ) ℝ, m ∈ θ.source := by
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_symmetricProduct D
  let := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace D.Surface D.d)
  obtain ⟨u₀, rfl⟩ := (isOpenQuotientMap_mk (x := x.1) (y := z.1)).surjective m
  obtain ⟨hd₀, hcls⟩ := TR.mem_moduliSpace_iff_isDisc.1 u₀.2
  have hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D)
      x.1 z.1 φ, ∃ a b, u a ≠ u b := fun u hu => by
    obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ (by norm_num) hd.1 hc
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := hreg u₀.1 u₀.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hD, ξ₀, hξ₀, r, hr, hsmall⟩ :=
    exists_small_chart hD₀ hd₀.1 (hdiscs _ hd₀).1 (hdiscs _ hd₀).2 hξ₁
  obtain ⟨hsurj, hfin, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc hp hp' hindex
    (n := 2) hμ u₀.2 (hreg u₀.1 u₀.2) hD hξ₀
  have hab := TR.isStripCoeff_const hD (EuclideanSpace ℝ (Fin 0)) J
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ₀) ∈ TR.stripDomain univ ρ :=
    ⟨mem_univ _, hξ₀.1⟩
  refine exists_chart_of_regular_disc hp hp' J.2.1 hne
    (fun u hu => hdiscs u (TR.mem_moduliSpace_iff_isDisc.1 hu).1) hD hab hξ₀ hr hsmall
    (c := 0) ⟨TR.IsDisc.stripMap_eq_zero (F := fun _ : EuclideanSpace ℝ (Fin 0) => J) hD hd₀ hξ₀,
      hsurj⟩ ?_ ?_
  · rw [(GLUA.hasFDerivAt_stripMap_slice hp hp' hab hdom).fderiv]
    exact hdim
  · have hdom' : ∀ᶠ ξ : TR.StripSections D.d p in 𝓝 ξ₀,
        ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ TR.stripDomain (univ : Set _) ρ :=
      (Continuous.prodMk_right _).continuousAt.preimage_mem_nhds
        ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)
    filter_upwards [hdom', TR.eventually_forall_disc_mem hD hp hp' hd₀.1 hξ₀
      (TR.eventually_class_eq hd₀.1)] with ξ hξ hnear h0
    obtain ⟨v, hv, hhol, hvξ⟩ := TR.exists_disc_of_stripMap_eq_zero
      (J := fun _ : EuclideanSpace ℝ (Fin 0) => J.1) hp hp' hD (c := 0) J.2.1 x.2 z.2 hξ.2 h0
    exact ⟨⟨v, TR.mem_moduliSpace_iff_isDisc.2 ⟨⟨hv, hhol⟩, (hnear v hv hvξ hv).trans hcls⟩⟩, hvξ⟩

end FarFloer.Based.GLUB

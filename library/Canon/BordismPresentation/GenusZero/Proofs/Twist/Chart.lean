/-
Plane charts at interior points of a surface over any model with corners, and the openness of
injective continuous images of plane open sets.
-/
import Canon.Surface.PieceChart
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Plane charts at interior points

* `BordismPresentation.Twist.exists_planeChart`: at an interior point of a surface over any model
  with corners a chart into `ℂ`, smooth both ways.
* `BordismPresentation.Twist.isOpen_image`: an injective continuous map of an open set of the
  plane into the interior of a surface has open image.
* `BordismPresentation.Twist.exists_openPartialHomeomorph`: so it is a partial homeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BordismPresentation.Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A linear isomorphism of the plane with a real vector space of dimension two. -/
def planeEquiv (hE : Module.finrank ℝ E = 2) : ℂ ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex, hE])

/-- At an interior point of a surface there is a chart into the plane, smooth both ways. -/
theorem exists_planeChart (hE : Module.finrank ℝ E = 2) {x : S} (hx : I.IsInteriorPoint x) :
    ∃ c : PartialDiffeomorph I 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source := by
  obtain ⟨Φ, hΦ, -⟩ := Canon.isLocalDiffeomorphAt_extChartAt hx
  exact ⟨Φ.trans (planeEquiv hE).symm.toDiffeomorph.toPartialDiffeomorph, hΦ, mem_univ _⟩

/-- An injective continuous map of an open set of the plane into the interior of a surface has
open image. -/
theorem isOpen_image (hE : Module.finrank ℝ E = 2) {W : Set ℂ} (hW : IsOpen W) {ψ : ℂ → S}
    (hc : ContinuousOn ψ W) (hi : InjOn ψ W) (hint : ∀ z ∈ W, I.IsInteriorPoint (ψ z)) :
    IsOpen (ψ '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, hc'⟩ := exists_planeChart hE (hint z hz)
  have hU : IsOpen (W ∩ ψ ⁻¹' c.source) := hc.isOpen_inter_preimage hW c.open_source
  have h := Canon.isOpen_image_of_continuousOn_injOn hU (f := c ∘ ψ)
    (c.contMDiffOn.continuousOn.comp (hc.mono inter_subset_left) fun w hw => hw.2)
    fun u hu v hv h => hi hu.1 hv.1 (c.injOn hu.2 hv.2 h)
  refine mem_of_superset
    ((c.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source h ?_).mem_nhds
      ⟨c (ψ z), ⟨z, ⟨hz, hc'⟩, rfl⟩, c.left_inv hc'⟩) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact c.map_source hw.2
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw.1, (c.left_inv hw.2).symm⟩

/-- An injective continuous map of an open set of the plane into the interior of a surface is a
partial homeomorphism. -/
theorem exists_openPartialHomeomorph (hE : Module.finrank ℝ E = 2) {W : Set ℂ} (hW : IsOpen W)
    {ψ : ℂ → S} (hc : ContinuousOn ψ W) (hi : InjOn ψ W)
    (hint : ∀ z ∈ W, I.IsInteriorPoint (ψ z)) :
    ∃ e : OpenPartialHomeomorph ℂ S, e.source = W ∧ e.target = ψ '' W ∧ ∀ z, e z = ψ z := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv ψ W) hc ?_ hW,
    rfl, rfl, fun z => rfl⟩
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have := isOpen_image hE (hW.inter hV) (hc.mono inter_subset_left) (hi.mono inter_subset_left)
    fun z hz => hint z hz.1
  convert this using 1
  ext x
  constructor
  · rintro ⟨⟨w, hw⟩, hwV, rfl⟩
    exact ⟨w, ⟨hw, hwV⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwV⟩, rfl⟩
    exact ⟨⟨w, hw⟩, hwV, rfl⟩

end BordismPresentation.Twist

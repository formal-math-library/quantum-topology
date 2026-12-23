import Canon.Bridge.Proofs.Hyperbolic.FillingTubes
import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Hyperbolic.DehnSurgery.Statements
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped.Proofs

/-!
# Volume decreases under hyperbolic Dehn filling: proof
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Hyperbolic

universe u

/-- Filling cusps of a hyperbolic manifold decreases its volume.

Route: a departure from Thurston, whose proof follows that of Gromov's theorem with straightened
simplices on a map that collapses cusps. Each solid torus of the filling goes on through a collar
to an open tube, so that the interior of the manifold that is filled is the interior of the
filling less the cores of these tubes (`Manifold3.IsDehnFilling.exists_openTubes`); then
`Canon.volume_lt_of_homeomorph_compl_tubeCores_proved` applies, which uses the natural map of
Besson, Courtois and Gallot. -/
theorem volume_lt_of_isDehnFilling_proved
    {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] [CompactSpace M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₁] [IsManifold (𝓡∂ 3) ∞ M₁]
    {M₂ : Type u} [TopologicalSpace M₂] [T2Space M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]
    {ι : Type*} [Finite ι] [Nonempty ι] (T : ι → Set M₁)
    (_hT : ∀ i, Manifold3.IsBoundaryTorus M₁ (T i)) (c : ι → Circle → M₁)
    (hfill : Manifold3.IsDehnFilling M₁ T c M₂)
    (S₁ : CompleteStructure ((𝓡∂ 3).interior M₁)) (h₁ : S₁.volume < ⊤)
    (S₂ : CompleteStructure ((𝓡∂ 3).interior M₂)) (h₂ : S₂.volume < ⊤) :
    S₂.volume < S₁.volume := by
  obtain ⟨σ, hσ, hd, ⟨Φ⟩⟩ := hfill.exists_openTubes
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : Nonempty (Fin n) := Nonempty.map e inferInstance
  have hint₁ : (𝓡∂ 3).interior M₁ = (TopManifold.boundary 3 M₁)ᶜ := by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  have hint₂ : (𝓡∂ 3).interior M₂ = (TopManifold.boundary 3 M₂)ᶜ := by
    rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary]
  let φ := (Homeomorph.setCongr hint₂.symm).trans S₂.otherHomeomorph
  let τ : Fin n → Canon.SolidTorus → _ := fun k p => φ (σ (e.symm k) (p.1, p.2))
  have hτ : Canon.IsTubeFamily τ := by
    refine ⟨fun k => ⟨_, φ.isOpenEmbedding.comp (hσ (e.symm k)), fun p => rfl⟩, fun k l hkl => ?_⟩
    refine ((disjoint_image_iff φ.injective).2 (hd (e.symm.injective.ne hkl))).mono ?_ ?_ <;>
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, ⟨(p.1, (p.2 : ℂ)), rfl⟩, rfl⟩
  have hcores : φ '' (⋃ i, σ i '' {p | p.2 = 0})ᶜ = (⋃ k, Canon.tubeCore (τ k))ᶜ := by
    rw [image_compl_eq φ.bijective, image_iUnion]
    congr 1
    rw [← e.symm.surjective.iUnion_comp fun i => φ '' (σ i '' {p | p.2 = 0})]
    refine iUnion_congr fun k => ?_
    ext y
    constructor
    · rintro ⟨_, ⟨⟨z, w⟩, rfl : w = 0, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨(z, 0), rfl, rfl⟩, rfl⟩
  have hX := ((((S₁.otherHomeomorph.symm.trans (Homeomorph.setCongr hint₁)).trans
    Φ).trans (φ.isEmbedding.homeomorphImage _)).trans (Homeomorph.setCongr hcores))
  exact (ENNReal.toReal_lt_toReal h₂.ne h₁.ne).1
    (Canon.volume_lt_of_homeomorph_compl_tubeCores_proved τ hτ ⟨hX⟩ _ _
      ((S₁.hasHyperbolicVolume h₁).congr S₁.otherHomeomorph)
      ((S₂.hasHyperbolicVolume h₂).congr S₂.otherHomeomorph))

end Hyperbolic

end

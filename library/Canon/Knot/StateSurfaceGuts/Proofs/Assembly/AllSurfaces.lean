/-
Homeomorphic state surfaces give one cut manifold.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.AllExteriors
import Canon.Knot.StateSurfaceGuts.Proofs.Assembly.PairTransport
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingPared
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Manifold3.CutAlongSurface

/-!
# One cut manifold for all state surfaces

A homeomorphism of the space that carries one state surface and its link to another carries the
exteriors adapted to the first to exteriors adapted to the second.  So all exteriors adapted to
either, cut along the surface, are homeomorphic with their parts over the surface.

## Main results

* `StatementNotions.StateSurfaceGuts.isExteriorAdaptedTo_image`
* `StatementNotions.StateSurfaceGuts.exists_homeomorph_cut_of_homeomorph`
* `StatementNotions.StateSurfaceGuts.guts_of_guts`
-/

open Set Topology Manifold3 Metric AlgebraicTopology SkeinStructure.StateSurface
open scoped Manifold

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- A homeomorphism of the sphere carries an exterior of a link adapted to a surface to an exterior
of the image link adapted to the image surface. -/
theorem isExteriorAdaptedTo_image {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hL : Ψ '' L.carrier = L'.carrier) (hE : L.IsExteriorAdaptedTo F E) :
    L'.IsExteriorAdaptedTo (Ψ '' F) (Ψ '' E) := by
  obtain ⟨ν, hν, hcore, hdisj, hray, rfl⟩ := hE
  obtain ⟨σ, hσ⟩ := FinitePieces.exists_equiv (C := fun i => range (L' i))
    (D := fun i => Ψ '' range (L i)) L'.isConnected_range
    (fun i => (L'.isCompact_range i).isClosed) L'.pairwise_disjoint_range
    (fun i => (L.isConnected_range i).image _ Ψ.continuous.continuousOn)
    (fun i => Ψ.isClosedMap _ (L.isCompact_range i).isClosed)
    (fun i j hij => (disjoint_image_iff Ψ.injective).2 (L.pairwise_disjoint_range hij))
    (by rw [← image_iUnion]; exact hL.symm)
  refine ⟨fun i => Ψ ∘ ν (σ i), fun i => Ψ.isOpenEmbedding.comp (hν _), fun i => ?_,
    fun i j hij => ?_, fun i => ?_, ?_⟩
  · rw [image_comp, hcore, hσ]
  · simp only [range_comp]
    exact (disjoint_image_iff Ψ.injective).2 (hdisj fun h => hij (σ.injective h))
  · obtain ⟨s, hs⟩ := hray (σ i)
    exact ⟨s, fun z w hw => Ψ.injective.mem_set_image.trans (hs z w hw)⟩
  · rw [image_compl_eq Ψ.bijective, image_iUnion, ← σ.surjective.iUnion_comp]
    simp only [image_comp]

variable {n : ℕ} {D D' : Diagram.PlaneDiagram n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F F' : Set (EuclideanSpace ℝ (Fin 3))} {E E' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **One cut manifold for all state surfaces.**  If a homeomorphism of the space carries a state
surface and its link to another, any exteriors adapted to the two, cut along the surfaces, are
homeomorphic with their parts over the surfaces. -/
theorem exists_homeomorph_cut_of_homeomorph (hF' : D'.IsAllAStateSurface L' F')
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hF : h '' F = F')
    (hL : h '' L.carrier = L'.carrier)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hE' : L'.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F') E')
    {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {π : X → E} {π' : X' → E'}
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π)
    (hπ' : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F')) π') :
    ∃ e : X ≃ₜ X', e '' (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) =
      π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F')) := by
  obtain ⟨Ψ, hΨ, -⟩ := Knot.exists_homeomorph_sphere_stereoInv h
  have himg : ∀ s, Ψ '' (Knot.stereoInv '' s) = Knot.stereoInv '' (h '' s) := fun s => by
    simp only [image_image, hΨ]
  have hcar : ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.toSphere.carrier = Knot.stereoInv '' K.carrier := fun K => by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    rfl
  have hE₁ := isExteriorAdaptedTo_image (L' := L'.toSphere) Ψ (by rw [hcar, hcar, himg, hL]) hE
  rw [himg, hF] at hE₁
  have hpre : (Ψ.image E) ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F')) =
      Subtype.val ⁻¹' (Knot.stereoInv '' F) := by
    ext x
    show Ψ x ∈ Knot.stereoInv '' F' ↔ _
    rw [← hF, ← himg, Ψ.injective.mem_set_image]
    rfl
  obtain ⟨e, he⟩ := exists_homeomorph_cut_allAStateSurface hF' hE₁ hE'
    (IsCutAlongSurface.of_homeomorph (Ψ.image E) (hpre ▸ hπ)) hπ'
  exact ⟨e, by rw [← he, preimage_comp, hpre]⟩

/-- **One drawing for all.**  What holds for the guts of one cut exterior of one state surface of a
connected `A`-adequate diagram holds for every state surface of the diagram, every exterior adapted
to it and every manifold cut from it, if the state surfaces of the diagram are homeomorphic. -/
theorem guts_of_guts {P : Diagram.PD} {o : P.Orientation} (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hhom : ∀ L' F', D.IsAllAStateSurface L' F' →
      ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), h '' F = F' ∧
        h '' L.carrier = L'.carrier)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) {Q : ℕ → Prop}
    (hC : ∃ C, IsCharacteristicSubmanifold (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C)
    (hQ : ∀ C (hC : IsCharacteristicSubmanifold
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) C), Q (negEulerCharacteristic ↥(guts hC)))
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (F' : Set (EuclideanSpace ℝ (Fin 3))) (E' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hF' : D.IsAllAStateSurface L' F')
    (hE' : L'.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F') E') :
    (∃ (X' : Type) (_ : TopologicalSpace X') (π' : X' → E'),
      IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F')) π') ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π' : X' → E'),
      IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F')) π' →
        (∃ C, IsCharacteristicSubmanifold
          (π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F'))) C) ∧
        ∀ (C : Set X') (hC : IsCharacteristicSubmanifold
          (π' ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F'))) C),
          Q (negEulerCharacteristic ↥(guts hC)) := by
  refine ⟨exists_isCutAlongSurface_exterior hF' hE', fun X' _ π' hπ' => ?_⟩
  obtain ⟨h, hhF, hhL⟩ := hhom L' F' hF'
  obtain ⟨e, he⟩ := exists_homeomorph_cut_of_homeomorph hF' h hhF hhL hE hE' hπ hπ'
  obtain ⟨C₀, hC₀⟩ := hC
  refine ⟨⟨_, isCharacteristicSubmanifold_image e he
    (isIncompressiblePair_preimage_exterior hD hc hA hF' hE' hπ') hC₀⟩, fun C hC => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_negEulerCharacteristic_guts_eq e he
    (isIncompressiblePair_preimage_exterior hD hc hA hF hE hπ) hC
  rw [h₁]
  exact hQ C₁ hC₁

end StatementNotions.StateSurfaceGuts

end

/-
Characteristic submanifolds and guts under homeomorphisms of pairs.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Topology.FinitePieces

/-!
# Characteristic submanifolds under homeomorphisms of pairs

A homeomorphism of incompressible pairs carries characteristic submanifolds to characteristic
submanifolds, so what is known of the guts of one of the pairs holds for the other.

## Main results

* `StatementNotions.StateSurfaceGuts.negEulerCharacteristic_eq_of_homeomorph`
* `StatementNotions.StateSurfaceGuts.isCharacteristicSubmanifold_image`
* `StatementNotions.StateSurfaceGuts.exists_negEulerCharacteristic_guts_eq`
-/

open Set Topology Manifold3 AlgebraicTopology SkeinStructure.Guts

noncomputable section

namespace StatementNotions.StateSurfaceGuts

/-- Homeomorphic spaces have one negative Euler characteristic. -/
theorem negEulerCharacteristic_eq_of_homeomorph {Y Y' : Type} [TopologicalSpace Y]
    [TopologicalSpace Y'] (e : Y ≃ₜ Y') :
    negEulerCharacteristic Y = negEulerCharacteristic Y' := by
  refine finsum_eq_of_bijective _ (FinitePieces.connectedComponentsEquiv e).bijective fun c => ?_
  have h : (ConnectedComponents.mk ⁻¹' {c} : Set Y) =
      e ⁻¹' (ConnectedComponents.mk ⁻¹' {FinitePieces.connectedComponentsEquiv e c}) :=
    Set.ext fun y => ((FinitePieces.connectedComponentsEquiv e).injective.eq_iff (a := .mk y)).symm
  rw [eulerCharacteristic_eq_of_homeomorph (e.sets h)]

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {P C : Set X} {P' : Set X'}

/-- A homeomorphism followed by its inverse keeps every set. -/
theorem symm_image_image (e : X ≃ₜ X') (s : Set X) : e.symm '' (e '' s) = s :=
  e.toEquiv.symm_image_image s

/-- A homeomorphism of pairs carries isotopies into sets to isotopies into sets. -/
theorem isIsotopicInto_image (e : X ≃ₜ X') (hP : e '' P = P') {A B : Set X}
    (h : IsIsotopicInto P A B) : IsIsotopicInto P' (e '' A) (e '' B) := by
  obtain ⟨g, hg, h0, hgP, hAB⟩ := h
  refine ⟨fun t => e.symm.trans ((g t).trans e), ?_, ?_, fun t => ?_, ?_⟩
  · exact e.continuous.comp
      (hg.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · ext x
    simp [h0]
  · show (e ∘ g t ∘ e.symm) '' P' = P'
    rw [← hP, image_comp, image_comp, symm_image_image, hgP]
  · show (e ∘ g 1 ∘ e.symm) '' (e '' A) ⊆ e '' B
    rw [image_comp, image_comp, symm_image_image]
    exact image_mono hAB

/-- A homeomorphism of pairs carries product regions to product regions. -/
theorem isProductRegion_image (e : X ≃ₜ X') (hP : e '' P = P') {R : Set X}
    (h : IsProductRegion P C R) : IsProductRegion P' (e '' C) (e '' R) := by
  obtain ⟨g, hg, rfl, hC, hgP⟩ := h
  exact ⟨e ∘ g, e.isEmbedding.comp hg, range_comp _ _,
    fun p s => e.injective.mem_set_image.trans (hC p s),
    fun p s hp => hP ▸ mem_image_of_mem e (hgP p s hp)⟩

/-- **A homeomorphism of incompressible pairs carries characteristic submanifolds to characteristic
submanifolds.** -/
theorem isCharacteristicSubmanifold_image (e : X ≃ₜ X') (hP : e '' P = P')
    (hP' : IsIncompressiblePair P') (hC : IsCharacteristicSubmanifold P C) :
    IsCharacteristicSubmanifold P' (e '' C) := by
  have he : e.symm '' P' = P := by rw [← hP, symm_image_image]
  obtain ⟨-, hf, ⟨hirr, hfull⟩, hmax⟩ := hC
  refine ⟨hP', isFibredSubmanifold_image e hP hf, ⟨?_, fun R hR hCR => ?_⟩, fun C' hC' => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    have h' := isIsotopicInto_image e.symm he h
    rw [← e.image_connectedComponentIn hx, ← image_sdiff e.injective, symm_image_image,
      symm_image_image] at h'
    exact hirr x hx h'
  · have hR' := isProductRegion_image e.symm he hR
    have hCR' := isFibredSubmanifold_image e.symm he hCR
    rw [symm_image_image] at hR'
    rw [image_union, symm_image_image] at hCR'
    exact hfull _ hR' hCR'
  · have h := isIsotopicInto_image e hP (hmax _ (isFibredSubmanifold_image e.symm he hC'))
    rwa [show e '' (e.symm '' C') = C' from symm_image_image e.symm C'] at h

/-- **Guts under homeomorphisms of pairs.**  The guts of a characteristic submanifold have the
negative Euler characteristic of those of one in every homeomorphic incompressible pair. -/
theorem exists_negEulerCharacteristic_guts_eq (e : X ≃ₜ X') (hP : e '' P = P')
    (hI : IsIncompressiblePair P) {C' : Set X'} (hC' : IsCharacteristicSubmanifold P' C') :
    ∃ C, ∃ hC : IsCharacteristicSubmanifold P C,
      negEulerCharacteristic ↥(guts hC') = negEulerCharacteristic ↥(guts hC) := by
  have he : e.symm '' P' = P := by rw [← hP, symm_image_image]
  refine ⟨_, isCharacteristicSubmanifold_image e.symm he hI hC',
    negEulerCharacteristic_eq_of_homeomorph ((e.symm.image _).trans (.setCongr ?_))⟩
  rw [guts, guts, e.symm.image_closure, image_compl_eq e.symm.bijective]

end StatementNotions.StateSurfaceGuts

end

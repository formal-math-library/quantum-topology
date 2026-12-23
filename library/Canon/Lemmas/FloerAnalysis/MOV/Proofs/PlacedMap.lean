/-
Knot sides and placed diagrams under diffeomorphisms.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedMove

/-!
# Knot sides under diffeomorphisms

An orientation preserving diffeomorphism carries sides, crossings and doubly pointed placed
diagrams of a knot to those of the image knot.

## Main results

* `FloerAnalysis.MOV.IsKnotSide.map`, `FloerAnalysis.MOV.IsKnotPlaced.map`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier)

/-- Moves which keep a set are carried to moves which keep its image. -/
theorem IsFlowMovableKeeping.map {K U V : Set M.carrier} (h : IsFlowMovableKeeping K U V) :
    IsFlowMovableKeeping (φ '' K) (φ '' U) (φ '' V) := by
  induction h with
  | refl => exact .refl _ _
  | @tail A B _ hAB ih =>
    obtain ⟨ψ, Y, hY, hψ, hK, rfl⟩ := hAB
    have himage : ∀ t (C : Set M.carrier),
        (fun y => φ (ψ t (φ.symm y))) '' (φ '' C) = φ '' (ψ t '' C) := fun t C => by
      simp [image_image]
    exact ih.trans (.single ⟨_, _, contMDiff_fieldImage φ hY, hψ.map φ,
      fun t => by rw [himage, hK], himage 1 A⟩)

/-- A side of a knot is carried to a side of the image knot. -/
theorem IsKnotSide.map (hφ : IsOrientationPreserving M.orientation M.orientation φ)
    {K : Circle → M.carrier} {U : Set M.carrier} (h : IsKnotSide K U) :
    IsKnotSide (φ ∘ K) (φ '' U) := by
  obtain ⟨N, hc, hN⟩ := h
  refine ⟨N.map φ hφ, ?_, ?_⟩
  · have hmem : ∀ {i x}, x ∈ N.flow.zeros i → φ x ∈ (N.map φ hφ).flow.zeros i :=
      fun hx => Finset.mem_map.2 ⟨_, hx, rfl⟩
    have hflow : ∀ t z, (N.map φ hφ).flow.flow t (φ (K z)) = φ (N.flow.flow t (K z)) := fun t z => by
      show φ (N.flow.flow t (φ.symm (φ (K z)))) = _
      rw [φ.symm_apply_apply]
    refine ⟨φ.continuous.comp hc.continuous, φ.injective.comp hc.injective, hmem hc.source_mem,
      hmem hc.sink_mem, fun t z => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨z', hz'⟩ := hc.flow_mem t z
      exact ⟨z', (congrArg φ hz').trans (hflow t z).symm⟩
    · simp only [comp_apply, hflow]
      exact (φ.continuous.tendsto _).comp (hc.tendsto_atBot z hz)
    · simp only [comp_apply, hflow]
      exact (φ.continuous.tendsto _).comp (hc.tendsto_atTop z hz)
  · rw [range_comp, SplittingNode.lowSide_map]
    exact hN.map φ

/-- An outward crossing is carried to one of the image knot. -/
theorem CrossesOut.map {K : Circle → M.carrier} {U : Set M.carrier} {p : M.carrier}
    (h : CrossesOut K U p) : CrossesOut (φ ∘ K) (φ '' U) (φ p) := by
  obtain ⟨θ, rfl, hθ⟩ := h
  refine ⟨θ, rfl, hθ.mono fun u hu => ⟨?_, mem_image_of_mem _ hu.2⟩⟩
  rw [show closure (φ '' U) = φ '' closure U from (φ.toHomeomorph.image_closure U).symm]
  exact fun hm => hu.1 (φ.injective.mem_set_image.1 hm)

/-- An inward crossing is carried to one of the image knot. -/
theorem CrossesIn.map {K : Circle → M.carrier} {U : Set M.carrier} {p : M.carrier}
    (h : CrossesIn K U p) : CrossesIn (φ ∘ K) (φ '' U) (φ p) := by
  obtain ⟨θ, rfl, hθ⟩ := h
  refine ⟨θ, rfl, hθ.mono fun u hu => ⟨mem_image_of_mem _ hu.1, ?_⟩⟩
  rw [show closure (φ '' U) = φ '' closure U from (φ.toHomeomorph.image_closure U).symm]
  exact fun hm => hu.2 (φ.injective.mem_set_image.1 hm)

variable {D : PointedDiagram}

/-- A doubly pointed placed diagram is carried to one placed at the image for the image knot. -/
theorem IsKnotPlaced.map (hφ : IsOrientationPreserving M.orientation M.orientation φ)
    {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier} {e : D.Surface → M.carrier}
    (h : IsKnotPlaced D z K U e) : IsKnotPlaced D z (φ ∘ K) (φ '' U) (φ ∘ e) := by
  refine ⟨range_comp φ K ▸ h.toIsPlaced.map φ hφ, h.k_eq_one, h.subsingleton,
    fun i => (h.crossesOut i).map φ, fun x hx => (h.crossesIn x hx).map φ, ?_⟩
  rw [range_comp, show frontier (φ '' U) = φ '' frontier U from
    (φ.toHomeomorph.image_frontier U).symm, image_comp, ← h.inter_eq]
  exact (image_inter φ.injective).symm

end FloerAnalysis.MOV

end

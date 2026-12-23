import Canon.Export.Manifold.RelativeSmoothing.Statements
import Canon.Bridge.Proofs.Export.Manifold.RegularIsotopy

/-!
# Relative smoothing of homeomorphisms of 3-manifolds: proof

The points at which a map is a local diffeomorphism form an open set, so the straightened map is
one on an open neighbourhood of the two given sets.
-/

open scoped Manifold ContDiff

universe u v

namespace Export

/-- A homeomorphism of smooth 3-manifolds becomes a local diffeomorphism near a compact set and a
closed set of regular points after a compactly supported isotopy that fixes the latter.

Route: the handle straightening behind the cited smoothing theorems (Munkres, Whitehead) is the
older `Canon.Smoothing.exists_isIsotopicToIdRel_regular`, brought over by
`Export.Manifold3.exists_homotopicWith_regular`; its last step uses the Alexander trick
`Canon.isIsotopicToIdRel_compl_ball` in coordinate balls. -/
theorem exists_isotopic_regular_proved {M : Type u} {N : Type v} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (f : M ≃ₜ N) {C K U : Set M} (hC : IsCompact C) (hK : IsClosed K)
    (hKr : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ (φ : M ≃ₜ M) (hφ : φ ∈ fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)),
      (⟨φ, hφ⟩ : fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) ∈
        Homeomorph.isotopicToOne (fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ U \ K ∧ ∀ x ∉ S, φ x = x) ∧
      (∀ x ∈ C ∪ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => f (φ y)) x) ∧
      ∃ W : Set M, IsOpen W ∧ C ∪ K ⊆ W ∧
        IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (fun y => f (φ y)) W := by
  obtain ⟨φ, ⟨F⟩, ⟨S, hS, hSU, hfix⟩, hreg⟩ :=
    Manifold3.exists_homotopicWith_regular f hC hK hKr hU hCU
  -- A stage fixing the set is a member of the fixing subgroup.
  have hmem : φ ∈ fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K) := by
    rw [mem_fixingSubgroup_iff]
    intro y hy
    simpa using (F.symm.prop 0).2 hy
  have hiso : (⟨φ, hmem⟩ : fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) ∈
      Homeomorph.isotopicToOne (fixingSubgroup (M ≃ₜ M) (Uᶜ ∪ K)) := by
    rw [Homeomorph.mem_isotopicToOne]
    refine ⟨{ F.symm.toHomotopy with prop' := fun t => ?_ }⟩
    obtain ⟨hh, he⟩ := F.symm.prop t
    exact ⟨hh.homeomorph, (mem_fixingSubgroup_iff _).2 fun y hy => he hy, rfl⟩
  exact ⟨φ, hmem, hiso, ⟨S, hS, hSU, fun x hx => hfix hx⟩, hreg,
    Canon.Smoothing.regularSet (fun y => f (φ y)), Canon.Smoothing.isOpen_regularSet _, hreg,
    fun x => x.2⟩

end Export

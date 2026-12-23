/-
Generic almost complex structures satisfy the conditions of embedded contact homology.
-/
import Canon.Lemmas.EmbeddedContact.Regular.FiniteCounts
import Canon.Lemmas.EmbeddedContact.Regular.Signs
import Canon.Lemmas.FloerApplications.Taubes.Orientation.Exists
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Generic

/-!
# Generic structures

For a generic compatible structure the curves that are not cylinders have positive index, and those
of index one are cut out transversally. So the counts of embedded contact homology are finite and
the counted currents have signs.

## Main results

* `EmbeddedContact.exists_isRegularStructure`
* `EmbeddedContact.exists_isGδ_clauses`
-/

open Filter Manifold3 Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}

/-- **Regular structures** are generic. -/
theorem exists_isRegularStructure (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) :
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, IsRegularStructure α J.1 := by
  obtain ⟨G, hG, hd, h⟩ := exists_isGδ_regular hα hn
  refine ⟨G, hG, hd, fun J hJ => ⟨J.2, fun v hv hc => (h J hJ v hv hc).1, fun v hv hc hi h1 => ?_⟩⟩
  obtain ⟨f, hf⟩ := exists_isFraming_normalOperator (ι := Unit) (u := fun _ => v)
    (b := fun _ _ => 0) hα hn J.2 (fun _ => hv) (fun _ => hi) (fun _ => contMDiffOn_const)
    fun _ p _ => ⟨0, .of_forall fun _ => rfl⟩
  have h2 := h1.eq_sub hα hn J.2 hv hi hf
  exact (h J hJ v hv hc).2 hi f hf (by omega)

end

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

set_option maxHeartbeats 4000000 in
/-- For a regular structure on a manifold in the lowest universe orientation data exist, the counts
are finite and each counted current has one sign. -/
theorem IsRegularStructure.hasFiniteCounts_and_hasSigns
    {J : HeegaardFloer.EndomorphismField (𝓡 3) M} (h : IsRegularStructure α J)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    Nonempty (OrientationData α J) ∧
      ∀ Γ, HasFiniteCounts α J Γ ∧ ∀ d : OrientationData α J, HasSigns d Γ :=
  ⟨nonempty_orientationData hα hn h.isCompatibleStructure, fun Γ =>
    ⟨h.hasFiniteCounts hα hn he Γ, fun d => h.hasSigns hα hn he d Γ⟩⟩

end

set_option maxHeartbeats 4000000 in
/-- **The complex of embedded contact homology** for a generic structure, on a manifold in the
lowest universe: the counts are finite, orientation data exist and each counted current has one
sign. -/
theorem exists_isGδ_clauses {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) Y}
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ G : Set {J : HeegaardFloer.EndomorphismField (𝓡 3) Y // IsCompatibleStructure α J},
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, IsRegularStructure α J.1 ∧ Nonempty (OrientationData α J.1) ∧
        ∀ Γ, HasFiniteCounts α J.1 Γ ∧ ∀ d : OrientationData α J.1, HasSigns d Γ := by
  have h0 := exists_isRegularStructure hα hn
  exact h0.imp fun G h => ⟨h.1, h.2.1, fun J hJ =>
    ⟨h.2.2 J hJ, (h.2.2 J hJ).hasFiniteCounts_and_hasSigns hα hn he⟩⟩

end EmbeddedContact

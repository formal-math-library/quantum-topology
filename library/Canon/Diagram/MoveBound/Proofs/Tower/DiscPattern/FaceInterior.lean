/-
The open part of marked faces in the boundary of a list.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarDisc

/-!
# The open part of marked faces

Among the points of marked faces in the boundary of a listed space, those that have a
neighbourhood in the boundary made of such points form an open part of the boundary.

## Main definitions

* `LowDimensionalTopology.Tower.faceInterior`: the open part, in the weights.

## Main results

* `LowDimensionalTopology.Tower.faceInterior_subset`: it is made of points of the faces.
* `LowDimensionalTopology.Tower.exists_isOpen_faceInterior`: it is open in the boundary.
-/

open Set Filter Topology Canon Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {G : Finset (Finset (Fin (d.1 + 1)))}

/-- The points of the marked faces that have a neighbourhood in the boundary of such points. -/
def faceInterior (d : ℕ × List (List ℕ)) (G : Finset (Finset (Fin (d.1 + 1)))) :
    Set (Fin (d.1 + 1) → ℝ) :=
  Subtype.val '' (scarSet d G ∩
    {p | ∀ᶠ y in 𝓝[manifoldBoundary 3 (tetrahedraSpace d)] p, y ∈ scarSet d G})

/-- The open part is made of points of the faces. -/
theorem faceInterior_subset : faceInterior d G ⊆ Subtype.val '' scarSet d G :=
  image_mono inter_subset_left

/-- The open part lies in the space. -/
theorem faceInterior_subset_space : faceInterior d G ⊆ tetrahedraSpace d :=
  image_val_subset

/-- The open part is open in the boundary. -/
theorem exists_isOpen_faceInterior (hbd : scarSet d G ⊆ manifoldBoundary 3 (tetrahedraSpace d)) :
    ∃ U, IsOpen U ∧
      faceInterior d G = Subtype.val '' manifoldBoundary 3 (tetrahedraSpace d) ∩ U := by
  obtain ⟨U, hU, hUo⟩ : ∃ U : Set (tetrahedraSpace d), IsOpen U ∧ ∀ p,
      p ∈ manifoldBoundary 3 (tetrahedraSpace d) → (p ∈ U ↔ p ∈ scarSet d G ∧
        ∀ᶠ y in 𝓝[manifoldBoundary 3 (tetrahedraSpace d)] p, y ∈ scarSet d G) := by
    refine ⟨{p | ∀ᶠ y in 𝓝 p, y ∈ manifoldBoundary 3 (tetrahedraSpace d) → y ∈ scarSet d G},
      isOpen_setOfPred_eventually_nhds, fun p hp => ?_⟩
    rw [eventually_nhdsWithin_iff]
    exact ⟨fun h => ⟨h.self_of_nhds hp, h⟩, fun h => h.2⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  refine ⟨W, hW, ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hbd hp.1, rfl⟩, (hUo p (hbd hp.1)).2 hp⟩
  · rintro ⟨⟨p, hp, rfl⟩, hyW⟩
    exact ⟨p, (hUo p hp).1 hyW, rfl⟩

end LowDimensionalTopology.Tower

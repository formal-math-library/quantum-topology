import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# The t-structure of connective sheaves on an Artin stack

A quasi-coherent sheaf with connective pullback to a smooth atlas is connective at every point:
the point is covered by points under the members of the atlas, connectivity passes along all maps
and descends along flat ones. So the connective half of the t-structure of smooth descent on an
Artin stack is formed by the connective sheaves, and the other half is their right orthogonal.

## Main results

* `DerivedGeometry.Prestack.connectiveSheaves_eq_atlasConnective`
* `DerivedGeometry.Prestack.isTStructure_connectiveSheaves_rightOrthogonal`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations

noncomputable section

namespace InfinityCat.IsTStructure

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- The coconnective half of a t-structure is the right orthogonal of the connective one. -/
theorem coconnective_eq_rightOrthogonal (h : IsTStructure C P Q) : Q = rightOrthogonal C P := by
  have := h.isStableCategory.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hdist⟩ :=
    exists_isTriangulated_hoFunctor C h.isStableCategory
  obtain ⟨t, hP, hQ⟩ := h.exists_homotopy_tStructure (φ := φ) hdist
  obtain rfl : P = {x | t.le 0 (hoObj x)} := Set.ext fun x => (hP x).symm
  rw [rightOrthogonal_le_eq φ h.isStableCategory t]
  exact Set.ext fun x => (hQ x).symm

end InfinityCat.IsTStructure

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Connective sheaves are those with connective pullback to a smooth atlas.** -/
theorem connectiveSheaves_eq_atlasConnective {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v) : connectiveSheaves Y = atlasConnective Y v := by
  have hT : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated k
  have := pointSlice.quasicategory_base Y
  refine Set.ext fun F => ⟨fun hF i => ?_, fun hF w b n hn => ?_⟩
  · obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT (v i)
    exact ⟨w, nonempty_iso_of_isInvertibleEdge j hj, hF w⟩
  · choose u hu hval using hF
    choose a ha using fun i => exists_isInvertibleEdge_of_iso (hu i)
    refine homologyVanishes_of_seen F w (fun p => ?_) b
    obtain ⟨i, z, e, e', he, -, hp⟩ := exists_dgPoints_edges_of_isSmoothAtlas hT hv a ha w p
    exact ⟨z, e, he.1, hp, fun c => connective_valueTuple_of_edge F
      (isCoCartesianFibration_moduleFamilyProj k) e' (hval i) c n hn⟩

/-- **The t-structure of connective sheaves on an Artin stack**, given the t-structure of smooth
descent, whose connective half is that of every atlas. -/
theorem isTStructure_connectiveSheaves_rightOrthogonal (hY : IsArtinStack Y)
    {P Q : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌)} (h : IsTStructure (QCoh Y : SSet.{u + 1}) P Q)
    (hP : ∀ (ι : Type (u + 1)) [Small.{u} ι] (v : ι → Y.points _⦋0⦌), IsSmoothAtlas Y v →
      P = atlasConnective Y v) :
    IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
      (rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)) := by
  obtain ⟨-, -, ι, _, v, hv⟩ := hY
  obtain rfl : P = connectiveSheaves Y :=
    (hP ι v hv).trans (connectiveSheaves_eq_atlasConnective hv).symm
  exact h.coconnective_eq_rightOrthogonal ▸ h

end DerivedGeometry.Prestack

end

import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Topology.FinitePieces

/-!
# The components of a polygonal link

Hass, Lagarias and Pippenger (p. 2) call a link a finite collection of simple polygons that are
disjointly embedded in space, and they call the polygons its components. The library's polygonal
link is a set of points with a number of components. The two agree: the set determines the
collection.

## Main results

* `isPolygonalLink_iff_existsUnique`: a set is a polygonal link with `n` components exactly when it
  is the union of a collection of `n` pairwise disjoint simple polygons, and this collection is
  unique.
-/

namespace Checks.PolygonalComponents

open Knot Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- Two finite collections of pairwise disjoint simple polygons with the same union are equal. -/
theorem eq_of_sUnion_eq {C D : Finset (Set E)} (hC : ∀ K ∈ C, IsPolygonal K)
    (hCd : (C : Set (Set E)).PairwiseDisjoint id) (hD : ∀ K ∈ D, IsPolygonal K)
    (hDd : (D : Set (Set E)).PairwiseDisjoint id)
    (h : ⋃₀ (C : Set (Set E)) = ⋃₀ (D : Set (Set E))) : C = D := by
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv (C := fun K : C => (K : Set E))
    (D := fun K : D => (K : Set E)) (fun K => (hC K K.2).isConnected)
    (fun K => (hC K K.2).isClosed) (fun K K' hne => hCd K.2 K'.2 fun h => hne (Subtype.ext h))
    (fun K => (hD K K.2).isConnected) (fun K => (hD K K.2).isClosed)
    (fun K K' hne => hDd K.2 K'.2 fun h => hne (Subtype.ext h))
    (sUnion_eq_iUnion.symm.trans (h.trans sUnion_eq_iUnion))
  refine Finset.Subset.antisymm (fun K hK => ?_) fun K hK => ?_
  · have hK' : K = e ⟨K, hK⟩ := he ⟨K, hK⟩
    rw [hK']
    exact (e ⟨K, hK⟩).2
  · have hK' : (e.symm ⟨K, hK⟩ : Set E) = K :=
      (he (e.symm ⟨K, hK⟩)).trans (congrArg Subtype.val (e.apply_symm_apply ⟨K, hK⟩))
    rw [← hK']
    exact (e.symm ⟨K, hK⟩).2

/-- A set is a polygonal link with `n` components exactly when it is the union of a collection of
`n` pairwise disjoint simple polygons, and this collection, the components of the link, is
unique. -/
theorem isPolygonalLink_iff_existsUnique {L : Set E} {n : ℕ} :
    IsPolygonalLink L n ↔ ∃! C : Finset (Set E), C.card = n ∧ (∀ K ∈ C, IsPolygonal K) ∧
      (C : Set (Set E)).PairwiseDisjoint id ∧ ⋃₀ (C : Set (Set E)) = L := by
  classical
  refine ⟨?_, fun ⟨C, ⟨hn, hC, hd, hL⟩, _⟩ => ?_⟩
  · rintro ⟨K, hK, hd, rfl⟩
    have hinj : Function.Injective K := fun i j hij => by
      by_contra hne
      obtain ⟨x, hx⟩ := (hK i).nonempty
      exact (hd hne).le_bot ⟨hx, hij ▸ hx⟩
    have hC : ∀ L ∈ Finset.univ.image K, IsPolygonal L := by simpa using hK
    have hCd : ((Finset.univ.image K : Finset (Set E)) : Set (Set E)).PairwiseDisjoint id := by
      rw [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hd fun h => hne (congrArg K h)
    have hU : ⋃₀ ((Finset.univ.image K : Finset (Set E)) : Set (Set E)) = ⋃ i, K i := by
      rw [Finset.coe_image, Finset.coe_univ, image_univ, sUnion_range]
    refine ⟨Finset.univ.image K,
      ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], hC, hCd,
        hU⟩, fun D hD => ?_⟩
    exact eq_of_sUnion_eq hD.2.1 hD.2.2.1 hC hCd (hD.2.2.2.trans hU.symm)
  · let e := C.equivFinOfCardEq hn
    refine ⟨fun i => e.symm i, fun i => hC _ (e.symm i).2, fun i j hij => ?_, ?_⟩
    · exact hd (e.symm i).2 (e.symm j).2 fun h => hij (e.symm.injective (Subtype.ext h))
    · rw [← hL, sUnion_eq_iUnion]
      exact (e.symm.surjective.iUnion_comp fun K : C => (K : Set E)).symm

end Checks.PolygonalComponents

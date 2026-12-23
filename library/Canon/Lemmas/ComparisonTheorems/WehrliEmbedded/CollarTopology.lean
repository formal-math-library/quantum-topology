/-
Components of a space that is pushed into finitely many contractible parts.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Lid

/-!
# Spaces pushed into finitely many contractible parts

A surface that is made of finitely many lids and a collar can be pushed into the lids.  Then each
of its components contains exactly one lid, and it is contractible.

## Main results

* `ComparisonTheorems.WehrliEmbedded.existsUnique_subset_connectedComponent`: each component contains
  exactly one of the parts.
* `ComparisonTheorems.WehrliEmbedded.contractibleSpace_connectedComponent`: the components are
  contractible.
-/

open Set Function Topology

namespace ComparisonTheorems.WehrliEmbedded

variable {X ι : Type*} [TopologicalSpace X] {D : ι → Set X} {h : C(X, X)}

/-- A homotopy from the identity keeps every component. -/
theorem homotopy_mem_connectedComponent (H : (ContinuousMap.id X).Homotopy h) (t : unitInterval)
    (x : X) : H (t, x) ∈ connectedComponent x :=
  (isPreconnected_range (f := fun s => H (s, x)) (by fun_prop)).subset_connectedComponent
    ⟨0, by simp⟩ ⟨t, rfl⟩

/-- A contractible set into which a point is pushed lies in the component of the point. -/
theorem subset_connectedComponent_of_homotopic (hDc : ∀ i, ContractibleSpace (D i))
    (hh : (ContinuousMap.id X).Homotopic h) {x : X} {i : ι} (hx : h x ∈ D i) :
    D i ⊆ connectedComponent x := by
  obtain ⟨H⟩ := hh
  have := hDc i
  have h1 : h x ∈ connectedComponent x := by simpa using homotopy_mem_connectedComponent H 1 x
  rw [connectedComponent_eq h1]
  exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).subset_connectedComponent hx

variable [Finite ι]

/-- If a space is mapped into the union of finitely many disjoint sets with closed preimages, then
each component is mapped into one of them. -/
theorem mapsTo_connectedComponent (hD : Pairwise (Disjoint on D))
    (hclosed : ∀ i, IsClosed (h ⁻¹' D i)) (hmem : ∀ x, ∃ i, h x ∈ D i) {x : X} {i : ι}
    (hx : h x ∈ D i) : MapsTo h (connectedComponent x) (D i) := by
  have h1 : (h ⁻¹' D i)ᶜ = ⋃ j : {j // j ≠ i}, h ⁻¹' D j := by
    ext y
    obtain ⟨j, hj⟩ := hmem y
    simp only [mem_compl_iff, mem_preimage, mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · exact fun hy => ⟨j, fun hji => hy (hji ▸ hj), hj⟩
    · rintro ⟨k, hk, hyk⟩ hy
      exact disjoint_left.1 (hD hk) hyk hy
  exact IsClopen.connectedComponent_subset
    ⟨hclosed i, isClosed_compl_iff.1 (h1 ▸ isClosed_iUnion_of_finite fun j => hclosed j)⟩ hx

/-- **Each component contains exactly one part.** -/
theorem existsUnique_subset_connectedComponent (hD : Pairwise (Disjoint on D))
    (hDc : ∀ i, ContractibleSpace (D i)) (hh : (ContinuousMap.id X).Homotopic h)
    (hclosed : ∀ i, IsClosed (h ⁻¹' D i)) (hmem : ∀ x, ∃ i, h x ∈ D i)
    (hmaps : ∀ i, MapsTo h (D i) (D i)) (x : X) : ∃! i, D i ⊆ connectedComponent x := by
  obtain ⟨i, hi⟩ := hmem x
  refine ⟨i, subset_connectedComponent_of_homotopic hDc hh hi, fun j hj => ?_⟩
  have := hDc j
  obtain ⟨⟨y, hy⟩⟩ : Nonempty (D j) := inferInstance
  by_contra hji
  exact disjoint_left.1 (hD hji) (hmaps j hy)
    (mapsTo_connectedComponent hD hclosed hmem hi (hj hy))

/-- **The components are contractible.** -/
theorem contractibleSpace_connectedComponent (hD : Pairwise (Disjoint on D))
    (hDc : ∀ i, ContractibleSpace (D i)) (hh : (ContinuousMap.id X).Homotopic h)
    (hclosed : ∀ i, IsClosed (h ⁻¹' D i)) (hmem : ∀ x, ∃ i, h x ∈ D i) (x : X) :
    ContractibleSpace (connectedComponent x) := by
  obtain ⟨i, hi⟩ := hmem x
  have h1 := subset_connectedComponent_of_homotopic hDc hh hi
  obtain ⟨H⟩ := hh
  have := hDc i
  have h2 : ∀ (t : unitInterval) (y : connectedComponent x), H (t, y) ∈ connectedComponent x :=
    fun t y => (connectedComponent_eq y.2).ge (homotopy_mem_connectedComponent H t y)
  exact contractibleSpace_of_homotopic (D := D i)
    ⟨fun y => ⟨h y, mapsTo_connectedComponent hD hclosed hmem hi y.2⟩, by fun_prop⟩
    ⟨fun y => ⟨y, h1 y.2⟩, by fun_prop⟩
    ⟨⟨⟨fun p => ⟨H (p.1, p.2), h2 p.1 p.2⟩, by fun_prop⟩, fun y => by simp, fun y => by simp⟩⟩

end ComparisonTheorems.WehrliEmbedded

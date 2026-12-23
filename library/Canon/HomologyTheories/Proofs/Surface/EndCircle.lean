/-
The sides of a collared domain beyond its boundary circles.
-/
import Canon.HomologyTheories.Proofs.Surface.CollaredDomain
import Canon.HomologyTheories.Proofs.Surface.EndWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sides of a collared domain

In a connected, locally connected Hausdorff space the components of the complement of a collared
domain are the components beyond its bands.  When moreover maps that are constant on a subset of
the domain kill all loops, different bands have different components beyond them, so each of
these components has a single circle as its frontier.

## Main results

* `HomologyTheories.IsCollaredDomain.compl_eq_iUnion`: the complement of the domain is the union
  of the components beyond the bands.
* `HomologyTheories.IsCollaredDomain.connectedComponentIn_injective`: different bands have
  different components beyond them.
* `HomologyTheories.IsCollaredDomain.frontier_connectedComponentIn`: the frontier of the
  component beyond a band is the middle circle of the band.
-/

universe u

open Set Topology Filter

namespace HomologyTheories.IsCollaredDomain

variable {X : Type u} [TopologicalSpace X] {κ : Type*} {D : Set X} {β : κ → Circle × ℝ → X}

/-- A collared domain of a Hausdorff space is closed. -/
theorem isClosed [T2Space X] (hD : IsCollaredDomain D β) : IsClosed D :=
  hD.isCompact.isClosed

/-- The upper half of a band lies in the component of the complement beyond that band. -/
theorem image_subset_connectedComponentIn (hD : IsCollaredDomain D β) (i : κ) :
    β i '' (univ ×ˢ Ioi 0) ⊆ connectedComponentIn Dᶜ (β i (1, 1)) := by
  refine (((isConnected_univ (α := Circle)).prod isConnected_Ioi).isPreconnected.image _
    (hD.isOpenEmbedding i).continuous.continuousOn).subset_connectedComponentIn
      ⟨(1, 1), ⟨mem_univ _, mem_Ioi.2 one_pos⟩, rfl⟩ ?_
  rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
  exact fun h => (mem_Ioi.1 ht).not_ge ((hD.mem_iff i z t).1 h)

/-- The middle circle of a band lies in the closure of the component beyond that band. -/
theorem image_zero_subset_closure (hD : IsCollaredDomain D β) (i : κ) :
    β i '' (univ ×ˢ {(0 : ℝ)}) ⊆ closure (connectedComponentIn Dᶜ (β i (1, 1))) := by
  rintro _ ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
  refine closure_mono (hD.image_subset_connectedComponentIn i)
    (image_closure_subset_closure_image (hD.isOpenEmbedding i).continuous ⟨(z, 0), ?_, rfl⟩)
  rw [closure_prod_eq, closure_univ, closure_Ioi]
  exact ⟨mem_univ _, mem_Ici.2 le_rfl⟩

/-- A component of the complement of a collared domain meets no middle circle but those of the
bands beyond which it lies: if the closure of the component of `x` has a point of the middle
circle of band `i`, it is the component beyond band `i`. -/
theorem connectedComponentIn_eq_of_mem_closure (hD : IsCollaredDomain D β) {x : X} {i : κ}
    {p : X} (hp : p ∈ closure (connectedComponentIn Dᶜ x)) (hpi : p ∈ range (β i)) :
    connectedComponentIn Dᶜ x = connectedComponentIn Dᶜ (β i (1, 1)) := by
  obtain ⟨_, ⟨⟨z, t⟩, rfl⟩, hy⟩ :=
    mem_closure_iff.1 hp _ (hD.isOpenEmbedding i).isOpen_range hpi
  have ht : 0 < t := lt_of_not_ge fun h =>
    connectedComponentIn_subset _ _ hy ((hD.mem_iff i z t).2 h)
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq
    (hD.image_subset_connectedComponentIn i ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩)]

variable [T2Space X]

/-- The frontier of a component of the complement of a collared domain lies in the frontier of
the domain, that is, on the middle circles of the bands. -/
theorem frontier_connectedComponentIn_subset [LocallyConnectedSpace X]
    (hD : IsCollaredDomain D β) (x : X) :
    frontier (connectedComponentIn Dᶜ x) ⊆ ⋃ i, β i '' (univ ×ˢ {(0 : ℝ)}) := by
  have ho : IsOpen (connectedComponentIn Dᶜ x) := hD.isClosed.isOpen_compl.connectedComponentIn
  rw [ho.frontier_eq, ← hD.frontier_eq, hD.isClosed.frontier_eq]
  rintro p ⟨hp, hpn⟩
  have hpD : p ∈ D := by
    by_contra h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hp _ hD.isClosed.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn h)
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy] at hpn
    exact hpn (mem_connectedComponentIn h)
  refine ⟨hpD, fun hint => ?_⟩
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hp _ isOpen_interior hint
  exact connectedComponentIn_subset _ _ hy' (interior_subset hy)

/-- The complement of a collared domain is the union of the components beyond its bands. -/
theorem compl_eq_iUnion [ConnectedSpace X] [LocallyConnectedSpace X]
    (hD : IsCollaredDomain D β) : Dᶜ = ⋃ i, connectedComponentIn Dᶜ (β i (1, 1)) := by
  refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun i => connectedComponentIn_subset _ _)
  have hne : (frontier (connectedComponentIn Dᶜ x)).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x, mem_connectedComponentIn hx⟩, fun h => by
      obtain ⟨d, hd⟩ := hD.isConnected.nonempty
      exact connectedComponentIn_subset Dᶜ x (h.symm ▸ mem_univ d) hd⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hD.frontier_connectedComponentIn_subset x hp)
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [← hD.connectedComponentIn_eq_of_mem_closure (frontier_subset_closure hp)
    (image_subset_range _ _ hi)]
  exact mem_connectedComponentIn hx

variable [LocallyPathConnectedSpace X] {C : Set X}

/-- If maps that are constant on a subset of the domain kill all loops of the space, different
bands have different components beyond them. -/
theorem connectedComponentIn_injective (hD : IsCollaredDomain D β) (hCD : C ⊆ D)
    (hkill : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (y : Y), (∀ x ∈ C, f x = y) →
      ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) :
    Function.Injective fun i => connectedComponentIn Dᶜ (β i (1, 1)) := by
  intro i j hij
  by_contra hne
  have hj : β j (1, 0) ∈ closure (connectedComponentIn Dᶜ (β i (1, 1))) ∩ D := by
    refine ⟨?_, (hD.mem_iff j 1 0).2 le_rfl⟩
    rw [show connectedComponentIn Dᶜ (β i (1, 1)) = connectedComponentIn Dᶜ (β j (1, 1)) from hij]
    exact hD.image_zero_subset_closure j ⟨(1, 0), ⟨mem_univ _, mem_singleton 0⟩, rfl⟩
  exact Set.disjoint_left.1 (hD.pairwise_disjoint hne)
    (closure_inter_subset_range_of_band hCD hD.isConnected.isPreconnected hkill
      (hD.isOpenEmbedding i) (hD.mem_iff i) isPreconnected_connectedComponentIn
      (disjoint_compl_left.mono_left (connectedComponentIn_subset _ _))
      (hD.image_subset_connectedComponentIn i ⟨(1, 1), ⟨mem_univ _, mem_Ioi.2 one_pos⟩, rfl⟩) hj)
    (mem_range_self _)

/-- If maps that are constant on a subset of the domain kill all loops of the space, the frontier
of the component beyond a band is the middle circle of that band. -/
theorem frontier_connectedComponentIn (hD : IsCollaredDomain D β) (hCD : C ⊆ D)
    (hkill : ∀ {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (y : Y), (∀ x ∈ C, f x = y) →
      ∀ (x : X) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) (i : κ) :
    frontier (connectedComponentIn Dᶜ (β i (1, 1))) = β i '' (univ ×ˢ {(0 : ℝ)}) := by
  refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hD.frontier_connectedComponentIn_subset _ hp)
    rwa [hD.connectedComponentIn_injective hCD hkill
      (hD.connectedComponentIn_eq_of_mem_closure (frontier_subset_closure hp)
        (image_subset_range _ _ hj))]
  · rw [(hD.isClosed.isOpen_compl.connectedComponentIn).frontier_eq]
    refine ⟨hD.image_zero_subset_closure i hp, fun h => ?_⟩
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hp
    exact connectedComponentIn_subset _ _ h
      ((hD.mem_iff i z t).2 (mem_singleton_iff.1 ht).le)

end HomologyTheories.IsCollaredDomain

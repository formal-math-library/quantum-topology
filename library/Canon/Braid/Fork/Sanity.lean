import Canon.Braid.Fork
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Tests for forks in a planar disc

* A fork `F : Braid.Fork D P d` is its set of points: forks with the same points are equal
  (`Fork.carrier_injective`), every fork is covered by three edges, and two systems of edges,
  such as one and the same with the tines exchanged, give the same fork exactly when they cover
  the same set.  A fork lies in `D`, meets the boundary in `{d}` and the marked points in exactly
  two points, and is compact and path-connected.
* The vertex, the handle and the tine edge of a fork are determined by its points
  (`ForkEdges.z_eq_of_carrier_eq`, `ForkEdges.range_handle_eq_of_carrier_eq`,
  `ForkEdges.range_tinePath_eq_of_carrier_eq`), so that `Fork.vertex`, `Fork.handle` and
  `Fork.tineEdge` do not depend on the edges chosen.  The vertex is the only branch point of a
  fork (`Fork.exists_isPreconnected_union_eq_diff`) and separates its three ends
  (`Fork.subsingleton_inter_ends`).
* The edges `E : Braid.ForkEdges D P d`: `z` and the two marked points are interior points of
  `D`, the end `d` of the handle lies on the boundary, the four vertices are different and only
  the ends of the tines are marked.  So there is no fork with fewer than two marked points, none
  whose handle ends at a marked point or off the boundary, and none in an open set.  Two edges
  meet only at `z`, so the tine edge is an embedded arc through `z` that meets the handle in `z`
  alone.
* Exchanging the tines and mapping by a homeomorphism of the plane give edges of forks with the
  same, respectively the image, set of points.
* Examples with straight edges in a convex set: the fork of Figure 1 in the closed unit disc,
  below the marked points `-1/2`, `0`, `1/2`, which is a union of three segments, and the same
  fork in a square.  Its handle alone, its tine edge alone, the fork with a third tine, an arc
  through four vertices and the disc itself are no forks.
-/

namespace Braid

/-- Three edges of a fork in `D` with respect to `P` and `d`, bundled with their vertices for
the tests: a vertex `z` with the path `handle` to `d` and the paths `tine₁`, `tine₂` to points
`pᵢ`, `pⱼ`, subject to the laws of `Braid.IsForkEdges`. -/
structure ForkEdges (D : Set ℂ) (P : Finset ℂ) (d : ℂ) where
  /-- The vertex that is joined to the three others. -/
  z : ℂ
  /-- The marked point at the end of the first tine. -/
  pᵢ : ℂ
  /-- The marked point at the end of the second tine. -/
  pⱼ : ℂ
  /-- The handle, from `z` to the boundary point `d`. -/
  handle : Path z d
  /-- The first tine, from `z` to the marked point `pᵢ`. -/
  tine₁ : Path z pᵢ
  /-- The second tine, from `z` to the marked point `pⱼ`. -/
  tine₂ : Path z pⱼ
  /-- The handle does not meet itself. -/
  handle_injective : Function.Injective handle
  /-- The first tine does not meet itself. -/
  tine₁_injective : Function.Injective tine₁
  /-- The second tine does not meet itself. -/
  tine₂_injective : Function.Injective tine₂
  /-- The handle lies in `D`. -/
  handle_mem : ∀ s, handle s ∈ D
  /-- The first tine lies in `D`. -/
  tine₁_mem : ∀ s, tine₁ s ∈ D
  /-- The second tine lies in `D`. -/
  tine₂_mem : ∀ s, tine₂ s ∈ D
  /-- The handle meets the boundary of `D` exactly at its end `d`. -/
  handle_mem_frontier_iff : ∀ s, handle s ∈ frontier D ↔ s = 1
  /-- The first tine does not meet the boundary of `D`. -/
  tine₁_notMem_frontier : ∀ s, tine₁ s ∉ frontier D
  /-- The second tine does not meet the boundary of `D`. -/
  tine₂_notMem_frontier : ∀ s, tine₂ s ∉ frontier D
  /-- The handle passes through no marked point. -/
  handle_notMem : ∀ s, handle s ∉ P
  /-- The first tine meets the marked points exactly at its end `pᵢ`. -/
  tine₁_mem_iff : ∀ s, tine₁ s ∈ P ↔ s = 1
  /-- The second tine meets the marked points exactly at its end `pⱼ`. -/
  tine₂_mem_iff : ∀ s, tine₂ s ∈ P ↔ s = 1
  /-- The handle and the first tine meet only at `z`. -/
  handle_tine₁ : ∀ s s', handle s = tine₁ s' → s = 0
  /-- The handle and the second tine meet only at `z`. -/
  handle_tine₂ : ∀ s s', handle s = tine₂ s' → s = 0
  /-- The two tines meet only at `z`. -/
  tine₁_tine₂ : ∀ s s', tine₁ s = tine₂ s' → s = 0

namespace ForkEdges

open Set unitInterval

variable {D : Set ℂ} {P : Finset ℂ} {d : ℂ} (E : ForkEdges D P d)

/-- The tine edge made of two tines, as a path from the marked point `pᵢ` to the marked point
`pⱼ`: it runs the first tine backwards from `pᵢ` to `z` and then the second tine from `z` to
`pⱼ`. -/
noncomputable def tinePath (E : ForkEdges D P d) : Path E.pᵢ E.pⱼ :=
  E.tine₁.symm.trans E.tine₂

/-- The subset of the plane that three edges cover: the union of the handle and the two
tines. -/
def carrier (E : ForkEdges D P d) : Set ℂ :=
  range E.handle ∪ range E.tine₁ ∪ range E.tine₂

/-- Bundled edges are the edges of a fork. -/
theorem isForkEdges : IsForkEdges D P E.handle E.tine₁ E.tine₂ :=
  ⟨⟨E.handle_injective, E.tine₁_injective, E.tine₂_injective⟩,
    ⟨E.handle_mem, E.tine₁_mem, E.tine₂_mem⟩,
    ⟨E.handle_mem_frontier_iff, E.tine₁_notMem_frontier, E.tine₂_notMem_frontier⟩,
    ⟨E.handle_notMem, E.tine₁_mem_iff, E.tine₂_mem_iff⟩,
    E.handle_tine₁, E.handle_tine₂, E.tine₁_tine₂⟩

/-- The edges of a fork, bundled. -/
def ofIsForkEdges {z pᵢ pⱼ : ℂ} {handle : Path z d} {tine₁ : Path z pᵢ} {tine₂ : Path z pⱼ}
    (h : IsForkEdges D P handle tine₁ tine₂) : ForkEdges D P d where
  z := z
  pᵢ := pᵢ
  pⱼ := pⱼ
  handle := handle
  tine₁ := tine₁
  tine₂ := tine₂
  handle_injective := h.1.1
  tine₁_injective := h.1.2.1
  tine₂_injective := h.1.2.2
  handle_mem := h.2.1.1
  tine₁_mem := h.2.1.2.1
  tine₂_mem := h.2.1.2.2
  handle_mem_frontier_iff := h.2.2.1.1
  tine₁_notMem_frontier := h.2.2.1.2.1
  tine₂_notMem_frontier := h.2.2.1.2.2
  handle_notMem := h.2.2.2.1.1
  tine₁_mem_iff := h.2.2.2.1.2.1
  tine₂_mem_iff := h.2.2.2.1.2.2
  handle_tine₁ := h.2.2.2.2.1
  handle_tine₂ := h.2.2.2.2.2.1
  tine₁_tine₂ := h.2.2.2.2.2.2

/-- A point of `D` off the boundary of `D` is an interior point. -/
theorem mem_interior_of_notMem_frontier {x : ℂ} (hx : x ∈ D) (hx' : x ∉ frontier D) :
    x ∈ interior D := by
  by_contra h
  exact hx' ⟨subset_closure hx, h⟩

/-- The vertex `z` of a fork is a point of `D`. -/
theorem z_mem : E.z ∈ D := by
  simpa using E.handle_mem 0

/-- The end `d` of the handle lies on the boundary of `D`. -/
theorem d_mem_frontier (E : ForkEdges D P d) : d ∈ frontier D := by
  simpa using (E.handle_mem_frontier_iff 1).2 rfl

/-- The end `d` of the handle is a point of `D`. -/
theorem d_mem (E : ForkEdges D P d) : d ∈ D := by
  simpa using E.handle_mem 1

/-- The first tine ends at a marked point. -/
theorem pᵢ_mem : E.pᵢ ∈ P := by
  simpa using (E.tine₁_mem_iff 1).2 rfl

/-- The second tine ends at a marked point. -/
theorem pⱼ_mem : E.pⱼ ∈ P := by
  simpa using (E.tine₂_mem_iff 1).2 rfl

/-- The two tines of a fork end at different marked points. -/
theorem pᵢ_ne_pⱼ : E.pᵢ ≠ E.pⱼ := fun h =>
  one_ne_zero (E.tine₁_tine₂ 1 1 (by simpa using h))

/-- The vertex `z` is not a marked point. -/
theorem z_notMem : E.z ∉ P := by
  simpa using E.handle_notMem 0

/-- The end `d` of the handle is not a marked point. -/
theorem d_notMem (E : ForkEdges D P d) : d ∉ P := by
  simpa using E.handle_notMem 1

/-- The vertex `z` does not lie on the boundary of `D`. -/
theorem z_notMem_frontier : E.z ∉ frontier D := by
  simpa using E.tine₁_notMem_frontier 0

/-- The vertex `z` is an interior point of `D`. -/
theorem z_mem_interior : E.z ∈ interior D :=
  mem_interior_of_notMem_frontier E.z_mem E.z_notMem_frontier

/-- The marked point at the end of the first tine is an interior point of `D`. -/
theorem pᵢ_mem_interior : E.pᵢ ∈ interior D :=
  mem_interior_of_notMem_frontier (by simpa using E.tine₁_mem 1)
    (by simpa using E.tine₁_notMem_frontier 1)

/-- The marked point at the end of the second tine is an interior point of `D`. -/
theorem pⱼ_mem_interior : E.pⱼ ∈ interior D :=
  mem_interior_of_notMem_frontier (by simpa using E.tine₂_mem 1)
    (by simpa using E.tine₂_notMem_frontier 1)

/-- The four vertices are different: `z` is not the boundary point. -/
theorem z_ne_d : E.z ≠ d := fun h =>
  E.z_notMem_frontier (by rw [h]; exact E.d_mem_frontier)

/-- The four vertices are different: `z` is not the first marked point. -/
theorem z_ne_pᵢ : E.z ≠ E.pᵢ := fun h => E.z_notMem (h ▸ E.pᵢ_mem)

/-- The four vertices are different: `z` is not the second marked point. -/
theorem z_ne_pⱼ : E.z ≠ E.pⱼ := fun h => E.z_notMem (h ▸ E.pⱼ_mem)

/-- The four vertices are different: the boundary point is not the first marked point. -/
theorem d_ne_pᵢ : d ≠ E.pᵢ := fun h => E.d_notMem (h ▸ E.pᵢ_mem)

/-- The four vertices are different: the boundary point is not the second marked point. -/
theorem d_ne_pⱼ : d ≠ E.pⱼ := fun h => E.d_notMem (h ▸ E.pⱼ_mem)

/-- A fork needs two marked points. -/
theorem two_le_card (E : ForkEdges D P d) : 2 ≤ P.card :=
  Finset.one_lt_card.2 ⟨E.pᵢ, E.pᵢ_mem, E.pⱼ, E.pⱼ_mem, E.pᵢ_ne_pⱼ⟩

variable (D P d)

/-- With fewer than two marked points there is no fork. -/
theorem isEmpty_of_card_lt_two (h : P.card < 2) : IsEmpty (ForkEdges D P d) :=
  ⟨fun E => absurd E.two_le_card (not_le.2 h)⟩

/-- There is no fork whose handle ends off the boundary of `D`. -/
theorem isEmpty_of_notMem_frontier (h : d ∉ frontier D) : IsEmpty (ForkEdges D P d) :=
  ⟨fun E => h E.d_mem_frontier⟩

/-- There is no fork whose handle ends at a marked point. -/
theorem isEmpty_of_mem (h : d ∈ P) : IsEmpty (ForkEdges D P d) :=
  ⟨fun E => E.d_notMem h⟩

/-- An open subset of the plane, such as an open disc, carries no fork: the end of the handle
would be a point of the set on its boundary. -/
theorem isEmpty_of_isOpen (hD : IsOpen D) : IsEmpty (ForkEdges D P d) :=
  ⟨fun E => E.d_mem_frontier.2 (hD.interior_eq.symm ▸ E.d_mem)⟩

/-- The whole plane carries no fork. -/
theorem isEmpty_univ : IsEmpty (ForkEdges univ P d) :=
  isEmpty_of_isOpen univ P d isOpen_univ

/-- The open unit disc carries no fork. -/
theorem isEmpty_ball : IsEmpty (ForkEdges (Metric.ball 0 1) P d) :=
  isEmpty_of_isOpen _ P d Metric.isOpen_ball

variable {D P d}

/-- The handle and the first tine meet only at `z`, where both parameters vanish. -/
theorem eq_zero_of_handle_eq_tine₁ {s s' : I} (h : E.handle s = E.tine₁ s') :
    s = 0 ∧ s' = 0 := by
  have hs := E.handle_tine₁ s s' h
  refine ⟨hs, E.tine₁_injective ?_⟩
  rw [← h, hs]
  simp

/-- The handle and the second tine meet only at `z`, where both parameters vanish. -/
theorem eq_zero_of_handle_eq_tine₂ {s s' : I} (h : E.handle s = E.tine₂ s') :
    s = 0 ∧ s' = 0 := by
  have hs := E.handle_tine₂ s s' h
  refine ⟨hs, E.tine₂_injective ?_⟩
  rw [← h, hs]
  simp

/-- The two tines meet only at `z`, where both parameters vanish. -/
theorem eq_zero_of_tine₁_eq_tine₂ {s s' : I} (h : E.tine₁ s = E.tine₂ s') :
    s = 0 ∧ s' = 0 := by
  have hs := E.tine₁_tine₂ s s' h
  refine ⟨hs, E.tine₂_injective ?_⟩
  rw [← h, hs]
  simp

/-- As a set, the tine edge is the union of the two tines. -/
theorem range_tinePath : range E.tinePath = range E.tine₁ ∪ range E.tine₂ := by
  rw [tinePath, Path.trans_range, Path.symm_range]

/-- The tine edge passes through the vertex `z` half way. -/
theorem tinePath_half : E.tinePath ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ = E.z := by
  have h : ∀ hm : 2 * (1 / 2 : ℝ) ∈ I, (⟨2 * (1 / 2 : ℝ), hm⟩ : I) = 1 := fun hm =>
    Subtype.ext (by norm_num)
  rw [tinePath, Path.trans_apply, dif_pos (le_refl _), h]
  simp

/-- The tine edge is an embedded arc: it does not meet itself. -/
theorem tinePath_injective : Function.Injective E.tinePath := by
  intro s s' h
  rw [tinePath, Path.trans_apply, Path.trans_apply] at h
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases hs' : (s' : ℝ) ≤ 1 / 2
  · rw [dif_pos hs, dif_pos hs', Path.symm_apply, Path.symm_apply] at h
    have h' := congrArg Subtype.val (E.tine₁_injective h)
    simp only [unitInterval.coe_symm_eq] at h'
    exact Subtype.ext (by linarith)
  · rw [dif_pos hs, dif_neg hs', Path.symm_apply] at h
    have h' := congrArg Subtype.val (E.eq_zero_of_tine₁_eq_tine₂ h).2
    simp only [Set.Icc.coe_zero] at h'
    exact absurd (by linarith : (s' : ℝ) ≤ 1 / 2) hs'
  · rw [dif_neg hs, dif_pos hs', Path.symm_apply] at h
    have h' := congrArg Subtype.val (E.eq_zero_of_tine₁_eq_tine₂ h.symm).2
    simp only [Set.Icc.coe_zero] at h'
    exact absurd (by linarith : (s : ℝ) ≤ 1 / 2) hs
  · rw [dif_neg hs, dif_neg hs'] at h
    have h' := congrArg Subtype.val (E.tine₂_injective h)
    simp only at h'
    exact Subtype.ext (by linarith)

/-- The handle meets the tine edge in the vertex `z` alone. -/
theorem range_handle_inter_range_tinePath : range E.handle ∩ range E.tinePath = {E.z} := by
  rw [range_tinePath]
  ext x
  simp only [mem_inter_iff, mem_range, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨s', hs'⟩ | ⟨s', hs'⟩⟩
    · rw [(E.eq_zero_of_handle_eq_tine₁ hs'.symm).1]
      simp
    · rw [(E.eq_zero_of_handle_eq_tine₂ hs'.symm).1]
      simp
  · rintro rfl
    exact ⟨⟨0, by simp⟩, Or.inl ⟨0, by simp⟩⟩

/-- A fork is the union of its handle and its tine edge. -/
theorem carrier_eq : E.carrier = range E.handle ∪ range E.tinePath := by
  rw [carrier, range_tinePath, union_assoc]

/-- A fork lies in `D`. -/
theorem carrier_subset : E.carrier ⊆ D := by
  rintro x ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
  · exact E.handle_mem s
  · exact E.tine₁_mem s
  · exact E.tine₂_mem s

/-- A fork meets the boundary of `D` in the end `d` of its handle alone. -/
theorem carrier_inter_frontier : E.carrier ∩ frontier D = {d} := by
  ext x
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨(⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩, hx⟩
    · rw [(E.handle_mem_frontier_iff s).1 hx]
      simp
    · exact absurd hx (E.tine₁_notMem_frontier s)
    · exact absurd hx (E.tine₂_notMem_frontier s)
  · rintro rfl
    exact ⟨Or.inl (Or.inl ⟨1, by simp⟩), E.d_mem_frontier⟩

/-- A fork meets the marked points exactly in the two ends of its tines. -/
theorem carrier_inter_marked : E.carrier ∩ (P : Set ℂ) = {E.pᵢ, E.pⱼ} := by
  ext x
  simp only [mem_inter_iff, Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨(⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩, hx⟩
    · exact absurd hx (E.handle_notMem s)
    · rw [(E.tine₁_mem_iff s).1 hx]
      simp
    · rw [(E.tine₂_mem_iff s).1 hx]
      simp
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inr ⟨1, by simp⟩), E.pᵢ_mem⟩
    · exact ⟨Or.inr ⟨1, by simp⟩, E.pⱼ_mem⟩

/-- The four vertices of a fork are points of it. -/
theorem vertices_subset_carrier : {d, E.z, E.pᵢ, E.pⱼ} ⊆ E.carrier := by
  rintro x (rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl ⟨1, by simp⟩)
  · exact Or.inl (Or.inl ⟨0, by simp⟩)
  · exact Or.inl (Or.inr ⟨1, by simp⟩)
  · exact Or.inr ⟨1, by simp⟩

/-- A fork is a compact subset of the plane. -/
theorem isCompact_carrier : IsCompact E.carrier :=
  ((isCompact_range E.handle.continuous).union (isCompact_range E.tine₁.continuous)).union
    (isCompact_range E.tine₂.continuous)

/-- A fork is path-connected: its three edges share the vertex `z`. -/
theorem isPathConnected_carrier : IsPathConnected E.carrier := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have h1 : IsPathConnected (range E.handle) := isPathConnected_range E.handle.continuous
  have h2 : IsPathConnected (range E.tine₁) := isPathConnected_range E.tine₁.continuous
  have h3 : IsPathConnected (range E.tine₂) := isPathConnected_range E.tine₂.continuous
  refine (h1.union h2 ⟨E.z, ⟨0, by simp⟩, ⟨0, by simp⟩⟩).union h3
    ⟨E.z, Or.inl ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- The tine edge meets the marked points exactly at its two ends. -/
theorem tinePath_mem_iff (s : I) : E.tinePath s ∈ P ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    have hx : E.tinePath s ∈ E.carrier ∩ (P : Set ℂ) :=
      ⟨by rw [carrier_eq]; exact Or.inr ⟨s, rfl⟩, h⟩
    rw [carrier_inter_marked] at hx
    rcases hx with hx | hx
    · exact Or.inl (E.tinePath_injective (by rw [hx]; simp))
    · exact Or.inr (E.tinePath_injective (by rw [hx]; simp))
  · rintro (rfl | rfl)
    · simpa using E.pᵢ_mem
    · simpa using E.pⱼ_mem

/-- The tine edge does not meet the boundary of `D`. -/
theorem tinePath_notMem_frontier (s : I) : E.tinePath s ∉ frontier D := by
  intro h
  have hx : E.tinePath s ∈ range E.tine₁ ∪ range E.tine₂ := by
    rw [← range_tinePath]
    exact ⟨s, rfl⟩
  rcases hx with ⟨s', hs'⟩ | ⟨s', hs'⟩
  · exact E.tine₁_notMem_frontier s' (hs' ▸ h)
  · exact E.tine₂_notMem_frontier s' (hs' ▸ h)

/-- The two tines meet in the vertex `z` alone. -/
theorem range_tine₁_inter_range_tine₂ : range E.tine₁ ∩ range E.tine₂ = {E.z} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨s', hs'⟩⟩
    rw [(E.eq_zero_of_tine₁_eq_tine₂ hs'.symm).1]
    simp
  · rintro rfl
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- The end `d` of the handle lies on neither tine. -/
theorem d_notMem_range_tine (E : ForkEdges D P d) : d ∉ range E.tine₁ ∧ d ∉ range E.tine₂ :=
  ⟨fun ⟨s, hs⟩ => E.tine₁_notMem_frontier s (hs.symm ▸ E.d_mem_frontier),
    fun ⟨s, hs⟩ => E.tine₂_notMem_frontier s (hs.symm ▸ E.d_mem_frontier)⟩

/-- The end `pᵢ` of the first tine lies neither on the handle nor on the second tine. -/
theorem pᵢ_notMem_range : E.pᵢ ∉ range E.handle ∧ E.pᵢ ∉ range E.tine₂ :=
  ⟨fun ⟨s, hs⟩ => E.handle_notMem s (hs.symm ▸ E.pᵢ_mem), fun ⟨s, hs⟩ => by
    have h1 : s = 1 := (E.tine₂_mem_iff s).1 (hs.symm ▸ E.pᵢ_mem)
    exact E.pᵢ_ne_pⱼ (by rw [← hs, h1]; simp)⟩

/-- The end `pⱼ` of the second tine lies neither on the handle nor on the first tine. -/
theorem pⱼ_notMem_range : E.pⱼ ∉ range E.handle ∧ E.pⱼ ∉ range E.tine₁ :=
  ⟨fun ⟨s, hs⟩ => E.handle_notMem s (hs.symm ▸ E.pⱼ_mem), fun ⟨s, hs⟩ => by
    have h1 : s = 1 := (E.tine₁_mem_iff s).1 (hs.symm ▸ E.pⱼ_mem)
    exact E.pᵢ_ne_pⱼ (by rw [← hs, h1]; simp)⟩

/-- **The vertex `z` separates the three edges.**  A connected subset of the union of the edges
that misses the vertex `z` lies in one edge. -/
theorem subset_range_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ E.carrier) (hz : E.z ∉ S) :
    S ⊆ range E.handle ∨ S ⊆ range E.tine₁ ∨ S ⊆ range E.tine₂ := by
  have hc := isPreconnected_closed_iff.1 hS
  have hH : IsClosed (range E.handle) := (isCompact_range E.handle.continuous).isClosed
  have hT₁ : IsClosed (range E.tine₁) := (isCompact_range E.tine₁.continuous).isClosed
  have hT₂ : IsClosed (range E.tine₂) := (isCompact_range E.tine₂.continuous).isClosed
  have hsub₀ : S ⊆ range E.handle ∪ range E.tine₁ ∪ range E.tine₂ := hsub
  by_cases h1 : (S ∩ range E.handle).Nonempty
  · left
    by_contra hnot
    have h2 : (S ∩ (range E.tine₁ ∪ range E.tine₂)).Nonempty := by
      obtain ⟨x, hxS, hx⟩ := not_subset.1 hnot
      rcases hsub₀ hxS with (hx' | hx') | hx'
      · exact absurd hx' hx
      · exact ⟨x, hxS, Or.inl hx'⟩
      · exact ⟨x, hxS, Or.inr hx'⟩
    obtain ⟨x, hxS, hxH, hxT⟩ :=
      hc _ _ hH (hT₁.union hT₂) (by rw [← union_assoc]; exact hsub₀) h1 h2
    have hx : x ∈ range E.handle ∩ range E.tinePath := ⟨hxH, by rwa [range_tinePath]⟩
    rw [range_handle_inter_range_tinePath] at hx
    exact hz (hx ▸ hxS)
  · right
    have hsub' : S ⊆ range E.tine₁ ∪ range E.tine₂ := fun x hx => by
      rcases hsub₀ hx with (hx' | hx') | hx'
      · exact absurd ⟨x, hx, hx'⟩ h1
      · exact Or.inl hx'
      · exact Or.inr hx'
    by_cases h2 : (S ∩ range E.tine₁).Nonempty
    · left
      by_contra hnot
      have h3 : (S ∩ range E.tine₂).Nonempty := by
        obtain ⟨x, hxS, hx⟩ := not_subset.1 hnot
        rcases hsub' hxS with hx' | hx'
        · exact absurd hx' hx
        · exact ⟨x, hxS, hx'⟩
      obtain ⟨x, hxS, hx⟩ := hc _ _ hT₁ hT₂ hsub' h2 h3
      rw [range_tine₁_inter_range_tine₂] at hx
      exact hz (hx ▸ hxS)
    · right
      intro x hx
      rcases hsub' hx with hx' | hx'
      · exact absurd ⟨x, hx, hx'⟩ h2
      · exact hx'

/-- A connected subset of the union of the edges that misses `z` and contains the end `d` lies
in the handle. -/
theorem subset_range_handle_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ E.carrier) (hz : E.z ∉ S) (hd : d ∈ S) : S ⊆ range E.handle := by
  rcases E.subset_range_of_isPreconnected hS hsub hz with h | h | h
  · exact h
  · exact absurd (h hd) E.d_notMem_range_tine.1
  · exact absurd (h hd) E.d_notMem_range_tine.2

/-- A connected subset of the union of the edges that misses `z` contains at most one of the
three ends `d`, `pᵢ`, `pⱼ`. -/
theorem not_two_ends_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ E.carrier) (hz : E.z ∉ S) :
    ¬ (d ∈ S ∧ E.pᵢ ∈ S) ∧ ¬ (d ∈ S ∧ E.pⱼ ∈ S) ∧ ¬ (E.pᵢ ∈ S ∧ E.pⱼ ∈ S) := by
  rcases E.subset_range_of_isPreconnected hS hsub hz with h | h | h
  · exact ⟨fun hh => E.pᵢ_notMem_range.1 (h hh.2), fun hh => E.pⱼ_notMem_range.1 (h hh.2),
      fun hh => E.pᵢ_notMem_range.1 (h hh.1)⟩
  · exact ⟨fun hh => E.d_notMem_range_tine.1 (h hh.1), fun hh => E.d_notMem_range_tine.1 (h hh.1),
      fun hh => E.pⱼ_notMem_range.2 (h hh.2)⟩
  · exact ⟨fun hh => E.d_notMem_range_tine.2 (h hh.1), fun hh => E.d_notMem_range_tine.2 (h hh.1),
      fun hh => E.pᵢ_notMem_range.2 (h hh.1)⟩

/-- Three arcs from a point `z` that meet the first of them only at `z`: removing a point of
the first arc other than `z` leaves a union of two connected sets. -/
theorem exists_isPreconnected_union_eq {z w₁ w₂ w₃ : ℂ} (γ₁ : Path z w₁) (γ₂ : Path z w₂)
    (γ₃ : Path z w₃) (h₁ : Function.Injective γ₁) (h₁₂ : ∀ s s', γ₁ s = γ₂ s' → s = 0)
    (h₁₃ : ∀ s s', γ₁ s = γ₃ s' → s = 0) {s : I} (hs : s ≠ 0) :
    ∃ A B : Set ℂ, IsPreconnected A ∧ IsPreconnected B ∧
      (range γ₁ ∪ range γ₂ ∪ range γ₃) \ {γ₁ s} = A ∪ B := by
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  refine ⟨γ₁.extend '' Ioc (s : ℝ) 1, γ₁.extend '' Ico 0 (s : ℝ) ∪ (range γ₂ ∪ range γ₃),
    isPreconnected_Ioc.image _ γ₁.continuous_extend.continuousOn, ?_, ?_⟩
  · have hz1 : z ∈ γ₁.extend '' Ico 0 (s : ℝ) := ⟨0, ⟨le_rfl, hs0⟩, by simp⟩
    have hz2 : z ∈ range γ₂ := ⟨0, by simp⟩
    have hz3 : z ∈ range γ₃ := ⟨0, by simp⟩
    exact IsPreconnected.union z hz1 (Or.inl hz2)
      (isPreconnected_Ico.image _ γ₁.continuous_extend.continuousOn)
      (IsPreconnected.union z hz2 hz3 (isPreconnected_range γ₂.continuous)
        (isPreconnected_range γ₃.continuous))
  · ext x
    constructor
    · rintro ⟨(⟨t, rfl⟩ | hx) | hx, hne⟩
      · rcases lt_trichotomy (t : ℝ) s with h | h | h
        · exact Or.inr (Or.inl ⟨t, ⟨t.2.1, h⟩, γ₁.extend_extends' t⟩)
        · exact absurd (congrArg γ₁ (Subtype.ext h)) hne
        · exact Or.inl ⟨t, ⟨h, t.2.2⟩, γ₁.extend_extends' t⟩
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hx | hx)
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.le.trans ht.1.le, ht.2⟩
        rw [γ₁.extend_apply ht']
        exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), fun h => ht.1.ne' (congrArg Subtype.val (h₁ h))⟩
      · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans s.2.2⟩
        rw [γ₁.extend_apply ht']
        exact ⟨Or.inl (Or.inl ⟨_, rfl⟩), fun h => ht.2.ne (congrArg Subtype.val (h₁ h))⟩
      · obtain ⟨t, rfl⟩ := hx
        exact ⟨Or.inl (Or.inr ⟨t, rfl⟩), fun h => hs (h₁₂ s t (Eq.symm h))⟩
      · obtain ⟨t, rfl⟩ := hx
        exact ⟨Or.inr ⟨t, rfl⟩, fun h => hs (h₁₃ s t (Eq.symm h))⟩

/-- **The vertex of a fork is determined by its points.**  Two systems of edges that cover the
same set have the same vertex `z`: it is the only point whose removal leaves the three ends
`d`, `pᵢ`, `pⱼ` in three different pieces. -/
theorem z_eq_of_carrier_eq {E E' : ForkEdges D P d} (h : E.carrier = E'.carrier) :
    E.z = E'.z := by
  by_contra hne
  have hz' : E'.z ∈ E.carrier := h ▸ E'.vertices_subset_carrier (by simp)
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : Set ℂ, IsPreconnected A ∧ IsPreconnected B ∧
      E.carrier \ {E'.z} = A ∪ B := by
    rcases hz' with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · have hs0 : s ≠ 0 := fun h0 => hne (by rw [← hs, h0]; simp)
      rw [← hs]
      exact exists_isPreconnected_union_eq E.handle E.tine₁ E.tine₂ E.handle_injective
        E.handle_tine₁ E.handle_tine₂ hs0
    · have hs0 : s ≠ 0 := fun h0 => hne (by rw [← hs, h0]; simp)
      obtain ⟨A, B, hA, hB, hAB⟩ := exists_isPreconnected_union_eq E.tine₁ E.handle E.tine₂
        E.tine₁_injective (fun _ _ h => (E.eq_zero_of_handle_eq_tine₁ h.symm).2) E.tine₁_tine₂ hs0
      refine ⟨A, B, hA, hB, ?_⟩
      rw [← hAB, ← hs, carrier, union_comm (range E.handle)]
    · have hs0 : s ≠ 0 := fun h0 => hne (by rw [← hs, h0]; simp)
      obtain ⟨A, B, hA, hB, hAB⟩ := exists_isPreconnected_union_eq E.tine₂ E.handle E.tine₁
        E.tine₂_injective (fun _ _ h => (E.eq_zero_of_handle_eq_tine₂ h.symm).2)
        (fun _ _ h => (E.eq_zero_of_tine₁_eq_tine₂ h.symm).2) hs0
      refine ⟨A, B, hA, hB, ?_⟩
      rw [← hAB, ← hs, carrier, union_comm _ (range E.tine₂), union_assoc]
  rw [h] at hAB
  have hiff : ∀ x, (x ∈ E'.carrier ∧ x ≠ E'.z) ↔ (x ∈ A ∨ x ∈ B) := fun x =>
    Set.ext_iff.1 hAB x
  have hAsub : A ⊆ E'.carrier := fun x hx => ((hiff x).2 (Or.inl hx)).1
  have hBsub : B ⊆ E'.carrier := fun x hx => ((hiff x).2 (Or.inr hx)).1
  have hzA : E'.z ∉ A := fun hx => ((hiff _).2 (Or.inl hx)).2 rfl
  have hzB : E'.z ∉ B := fun hx => ((hiff _).2 (Or.inr hx)).2 rfl
  have hd := (hiff d).1 ⟨E'.vertices_subset_carrier (by simp), E'.z_ne_d.symm⟩
  have hi := (hiff E'.pᵢ).1 ⟨E'.vertices_subset_carrier (by simp), E'.z_ne_pᵢ.symm⟩
  have hj := (hiff E'.pⱼ).1 ⟨E'.vertices_subset_carrier (by simp), E'.z_ne_pⱼ.symm⟩
  obtain ⟨a1, a2, a3⟩ := E'.not_two_ends_of_isPreconnected hA hAsub hzA
  obtain ⟨b1, b2, b3⟩ := E'.not_two_ends_of_isPreconnected hB hBsub hzB
  rcases hd with hd | hd <;> rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact a1 ⟨hd, hi⟩
  · exact a1 ⟨hd, hi⟩
  · exact a2 ⟨hd, hj⟩
  · exact b3 ⟨hi, hj⟩
  · exact a3 ⟨hi, hj⟩
  · exact b2 ⟨hd, hj⟩
  · exact b1 ⟨hd, hi⟩
  · exact b1 ⟨hd, hi⟩

/-- Of two systems of edges that cover the same set, the handle of the first lies in the handle
of the second. -/
theorem range_handle_subset_of_carrier_eq {E E' : ForkEdges D P d} (h : E.carrier = E'.carrier) :
    range E.handle ⊆ range E'.handle := by
  have hz := z_eq_of_carrier_eq h
  have hSrange : ∀ x ∈ E.handle.extend '' Ioc (0 : ℝ) 1, ∃ t : I, t ≠ 0 ∧ E.handle t = x := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht.1.le, ht.2⟩, fun h0 => ht.1.ne' (congrArg Subtype.val h0),
      (E.handle.extend_apply ⟨ht.1.le, ht.2⟩).symm⟩
  have hSsub : E.handle.extend '' Ioc (0 : ℝ) 1 ⊆ E'.carrier := fun x hx => by
    obtain ⟨t, -, rfl⟩ := hSrange x hx
    exact h ▸ Or.inl (Or.inl ⟨t, rfl⟩)
  have hzS : E'.z ∉ E.handle.extend '' Ioc (0 : ℝ) 1 := fun hx => by
    obtain ⟨t, ht0, ht⟩ := hSrange _ hx
    rw [← hz] at ht
    exact ht0 (E.handle_injective (by rw [ht]; simp))
  have hdS : d ∈ E.handle.extend '' Ioc (0 : ℝ) 1 := ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩
  have hsub := E'.subset_range_handle_of_isPreconnected
    (isPreconnected_Ioc.image _ E.handle.continuous_extend.continuousOn) hSsub hzS hdS
  rintro _ ⟨t, rfl⟩
  by_cases ht : t = 0
  · exact ⟨0, by rw [ht]; simp [hz]⟩
  · exact hsub ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h0 => ht (Subtype.ext h0.symm), t.2.2⟩,
      E.handle.extend_extends' t⟩

/-- **The handle of a fork is determined by its points.**  Two systems of edges that cover the
same set have the same handle, as a set. -/
theorem range_handle_eq_of_carrier_eq {E E' : ForkEdges D P d} (h : E.carrier = E'.carrier) :
    range E.handle = range E'.handle :=
  (range_handle_subset_of_carrier_eq h).antisymm (range_handle_subset_of_carrier_eq h.symm)

/-- The tine edge consists of the points off the handle and of the vertex `z`. -/
theorem range_tinePath_eq : range E.tinePath = E.carrier \ range E.handle ∪ {E.z} := by
  ext x
  constructor
  · intro hx
    by_cases hxH : x ∈ range E.handle
    · right
      have hx' : x ∈ range E.handle ∩ range E.tinePath := ⟨hxH, hx⟩
      rwa [range_handle_inter_range_tinePath] at hx'
    · left
      exact ⟨by rw [carrier_eq]; exact Or.inr hx, hxH⟩
  · rintro (⟨hx, hxH⟩ | hx)
    · rw [carrier_eq] at hx
      exact hx.resolve_left hxH
    · have hx' : x ∈ range E.handle ∩ range E.tinePath := by
        rw [range_handle_inter_range_tinePath]
        exact hx
      exact hx'.2

/-- **The tine edge of a fork is determined by its points.**  Two systems of edges that cover
the same set have the same tine edge, as a set. -/
theorem range_tinePath_eq_of_carrier_eq {E E' : ForkEdges D P d} (h : E.carrier = E'.carrier) :
    range E.tinePath = range E'.tinePath := by
  rw [range_tinePath_eq, range_tinePath_eq, h, range_handle_eq_of_carrier_eq h,
    z_eq_of_carrier_eq h]

/-- Two systems of edges that cover the same set end at the same two marked points. -/
theorem marked_eq_of_carrier_eq {E E' : ForkEdges D P d} (h : E.carrier = E'.carrier) :
    ({E.pᵢ, E.pⱼ} : Set ℂ) = {E'.pᵢ, E'.pⱼ} := by
  rw [← carrier_inter_marked, ← carrier_inter_marked, h]

/-- Exchanging the two tines of a fork gives a fork. -/
def swap (E : ForkEdges D P d) : ForkEdges D P d where
  z := E.z
  pᵢ := E.pⱼ
  pⱼ := E.pᵢ
  handle := E.handle
  tine₁ := E.tine₂
  tine₂ := E.tine₁
  handle_injective := E.handle_injective
  tine₁_injective := E.tine₂_injective
  tine₂_injective := E.tine₁_injective
  handle_mem := E.handle_mem
  tine₁_mem := E.tine₂_mem
  tine₂_mem := E.tine₁_mem
  handle_mem_frontier_iff := E.handle_mem_frontier_iff
  tine₁_notMem_frontier := E.tine₂_notMem_frontier
  tine₂_notMem_frontier := E.tine₁_notMem_frontier
  handle_notMem := E.handle_notMem
  tine₁_mem_iff := E.tine₂_mem_iff
  tine₂_mem_iff := E.tine₁_mem_iff
  handle_tine₁ := E.handle_tine₂
  handle_tine₂ := E.handle_tine₁
  tine₁_tine₂ := fun _ _ h => (E.eq_zero_of_tine₁_eq_tine₂ h.symm).2

/-- Exchanging the tines does not change the points of a fork. -/
theorem carrier_swap : E.swap.carrier = E.carrier :=
  union_right_comm _ _ _

/-- Exchanging the tines reverses the tine edge. -/
theorem tinePath_swap : E.swap.tinePath = E.tinePath.symm := by
  rw [tinePath, tinePath, Path.trans_symm, Path.symm_symm]
  rfl

/-- The images of the edges of a fork under a homeomorphism `h` of the plane are the edges of a
fork in the image of `D`, with respect to the images of the marked points and of the boundary
point. -/
noncomputable def map (h : ℂ ≃ₜ ℂ) (E : ForkEdges D P d) :
    ForkEdges (h '' D) (P.map h.toEquiv.toEmbedding) (h d) where
  z := h E.z
  pᵢ := h E.pᵢ
  pⱼ := h E.pⱼ
  handle := E.handle.map h.continuous
  tine₁ := E.tine₁.map h.continuous
  tine₂ := E.tine₂.map h.continuous
  handle_injective := h.injective.comp E.handle_injective
  tine₁_injective := h.injective.comp E.tine₁_injective
  tine₂_injective := h.injective.comp E.tine₂_injective
  handle_mem := fun s => ⟨_, E.handle_mem s, rfl⟩
  tine₁_mem := fun s => ⟨_, E.tine₁_mem s, rfl⟩
  tine₂_mem := fun s => ⟨_, E.tine₂_mem s, rfl⟩
  handle_mem_frontier_iff := fun s => by
    rw [← h.image_frontier]
    exact (h.injective.mem_set_image).trans (E.handle_mem_frontier_iff s)
  tine₁_notMem_frontier := fun s => by
    rw [← h.image_frontier]
    exact fun hs => E.tine₁_notMem_frontier s (h.injective.mem_set_image.1 hs)
  tine₂_notMem_frontier := fun s => by
    rw [← h.image_frontier]
    exact fun hs => E.tine₂_notMem_frontier s (h.injective.mem_set_image.1 hs)
  handle_notMem := fun s hs => by
    obtain ⟨p, hp, hps⟩ := Finset.mem_map.1 hs
    exact E.handle_notMem s ((h.injective hps) ▸ hp)
  tine₁_mem_iff := fun s => by
    refine ⟨fun hs => ?_, fun hs => Finset.mem_map.2 ⟨_, (E.tine₁_mem_iff s).2 hs, rfl⟩⟩
    obtain ⟨p, hp, hps⟩ := Finset.mem_map.1 hs
    exact (E.tine₁_mem_iff s).1 ((h.injective hps) ▸ hp)
  tine₂_mem_iff := fun s => by
    refine ⟨fun hs => ?_, fun hs => Finset.mem_map.2 ⟨_, (E.tine₂_mem_iff s).2 hs, rfl⟩⟩
    obtain ⟨p, hp, hps⟩ := Finset.mem_map.1 hs
    exact (E.tine₂_mem_iff s).1 ((h.injective hps) ▸ hp)
  handle_tine₁ := fun s s' hs => E.handle_tine₁ s s' (h.injective hs)
  handle_tine₂ := fun s s' hs => E.handle_tine₂ s s' (h.injective hs)
  tine₁_tine₂ := fun s s' hs => E.tine₁_tine₂ s s' (h.injective hs)

/-- The points of the image fork are the images of the points of the fork. -/
theorem carrier_map (h : ℂ ≃ₜ ℂ) : (E.map h).carrier = h '' E.carrier := by
  have hr : ∀ {x y : ℂ} (γ : Path x y), range (γ.map h.continuous) = h '' range γ := fun γ => by
    rw [Path.map_coe, range_comp]
  rw [carrier, carrier, image_union, image_union]
  exact congrArg₂ _ (congrArg₂ _ (hr _) (hr _)) (hr _)

/-- The straight path from `a` to `b` in the plane. -/
noncomputable def segPath (a b : ℂ) : Path a b :=
  Path.ofLine (f := fun s : ℝ => a + s • (b - a)) (by fun_prop) (by simp) (by simp)

/-- The value of the straight path at the parameter `s`. -/
theorem segPath_apply (a b : ℂ) (s : I) : segPath a b s = a + (s : ℝ) • (b - a) :=
  rfl

/-- The straight path between two different points is injective. -/
theorem segPath_injective {a b : ℂ} (h : a ≠ b) : Function.Injective (segPath a b) := by
  intro s s' hs
  rw [segPath_apply, segPath_apply, add_right_inj] at hs
  exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.2 h.symm) hs)

/-- The straight path from `a` to `b` stays in the segment from `a` to `b`. -/
theorem segPath_mem_segment (a b : ℂ) (s : I) : segPath a b s ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨s, s.2, rfl⟩

/-- Two straight paths from `z` in directions that do not span the same ray meet only at
`z`. -/
theorem eq_zero_of_segPath_eq {z a b : ℂ} (hza : z ≠ a)
    (h : ¬ SameRay ℝ (a - z) (b - z)) {s s' : I} (hs : segPath z a s = segPath z b s') :
    s = 0 := by
  rw [segPath_apply, segPath_apply, add_right_inj] at hs
  by_contra hs0
  have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs0 (Subtype.ext h0.symm)
  have hpos' : 0 < (s' : ℝ) := by
    refine lt_of_le_of_ne s'.2.1 fun h0 => ?_
    rw [← h0, zero_smul] at hs
    exact (smul_ne_zero hpos.ne' (sub_ne_zero.2 hza.symm)) hs
  exact h (Or.inr (Or.inr ⟨s, s', hpos, hpos', hs⟩))

/-- **Forks with straight edges.**  In a convex set `D`, let `z` be an interior point, `d` a
point of `D` that is not interior, and `pᵢ`, `pⱼ` two marked interior points.  If the three
segments from `z` to `d`, `pᵢ` and `pⱼ` leave `z` along three different rays and contain no
marked point other than the ends `pᵢ`, `pⱼ`, they are the edges of a fork. -/
noncomputable def ofSegments (hD : Convex ℝ D) {z pᵢ pⱼ : ℂ} (hz : z ∈ interior D) (hd : d ∈ D)
    (hd' : d ∉ interior D) (hpᵢ : pᵢ ∈ interior D) (hpⱼ : pⱼ ∈ interior D) (hi : pᵢ ∈ P)
    (hj : pⱼ ∈ P) (hh : ∀ p ∈ P, p ∉ segment ℝ z d) (h₁ : ∀ p ∈ P, p ∈ segment ℝ z pᵢ → p = pᵢ)
    (h₂ : ∀ p ∈ P, p ∈ segment ℝ z pⱼ → p = pⱼ) (hr₁ : ¬ SameRay ℝ (d - z) (pᵢ - z))
    (hr₂ : ¬ SameRay ℝ (d - z) (pⱼ - z)) (hr₃ : ¬ SameRay ℝ (pᵢ - z) (pⱼ - z)) :
    ForkEdges D P d :=
  have hzd : z ≠ d := fun h => hd' (h ▸ hz)
  have hzi : z ≠ pᵢ := fun h => hr₁ (Or.inr (Or.inl (sub_eq_zero.2 h.symm)))
  have hzj : z ≠ pⱼ := fun h => hr₂ (Or.inr (Or.inl (sub_eq_zero.2 h.symm)))
  have hint : ∀ {p : ℂ}, p ∈ interior D → ∀ s : I, segPath z p s ∈ interior D := fun hp s =>
    hD.interior.add_smul_sub_mem hz hp s.2
  { z := z
    pᵢ := pᵢ
    pⱼ := pⱼ
    handle := segPath z d
    tine₁ := segPath z pᵢ
    tine₂ := segPath z pⱼ
    handle_injective := segPath_injective hzd
    tine₁_injective := segPath_injective hzi
    tine₂_injective := segPath_injective hzj
    handle_mem := fun s => hD.add_smul_sub_mem (interior_subset hz) hd s.2
    tine₁_mem := fun s => interior_subset (hint hpᵢ s)
    tine₂_mem := fun s => interior_subset (hint hpⱼ s)
    handle_mem_frontier_iff := fun s => by
      constructor
      · intro hs
        by_contra hs1
        have hlt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h1 => hs1 (Subtype.ext h1)
        have hmem : d + (1 - (s : ℝ)) • (z - d) ∈ interior D :=
          hD.add_smul_sub_mem_interior hd hz ⟨by linarith, by linarith [s.2.1]⟩
        have heq : segPath z d s = d + (1 - (s : ℝ)) • (z - d) := by
          rw [segPath_apply]
          module
        exact hs.2 (heq ▸ hmem)
      · rintro rfl
        rw [Path.target]
        exact ⟨subset_closure hd, hd'⟩
    tine₁_notMem_frontier := fun s hs => hs.2 (hint hpᵢ s)
    tine₂_notMem_frontier := fun s hs => hs.2 (hint hpⱼ s)
    handle_notMem := fun s hs => hh _ hs (segPath_mem_segment z d s)
    tine₁_mem_iff := fun s => by
      constructor
      · intro hs
        refine segPath_injective hzi ?_
        rw [Path.target]
        exact h₁ _ hs (segPath_mem_segment z pᵢ s)
      · rintro rfl
        rw [Path.target]
        exact hi
    tine₂_mem_iff := fun s => by
      constructor
      · intro hs
        refine segPath_injective hzj ?_
        rw [Path.target]
        exact h₂ _ hs (segPath_mem_segment z pⱼ s)
      · rintro rfl
        rw [Path.target]
        exact hj
    handle_tine₁ := fun _ _ hs => eq_zero_of_segPath_eq hzd hr₁ hs
    handle_tine₂ := fun _ _ hs => eq_zero_of_segPath_eq hzd hr₂ hs
    tine₁_tine₂ := fun _ _ hs => eq_zero_of_segPath_eq hzi hr₃ hs }

/-- A point of the segment from `z` to `w`, in coordinates. -/
theorem exists_of_mem_segment {z w p : ℂ} (h : p ∈ segment ℝ z w) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ p.re = z.re + θ * (w.re - z.re) ∧
      p.im = z.im + θ * (w.im - z.im) := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, hθ, rfl⟩ := h
  exact ⟨θ, hθ.1, hθ.2, by simp, by simp⟩

/-- Two vectors of the plane with a negative cross product or scalar product pattern: if the
real parts have opposite signs, or one of them vanishes while the other does not, the vectors
do not span the same ray. -/
theorem not_sameRay_of_re {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → r₁ * v.re ≠ r₂ * w.re) : ¬ SameRay ℝ v w := by
  rintro (h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hr⟩)
  · exact hv h0
  · exact hw h0
  · refine h r₁ r₂ hr₁ hr₂ ?_
    simpa using congrArg Complex.re hr

/-- The marked points of the examples: `-1/2`, `0` and `1/2` on the real axis. -/
noncomputable def examplePunctures : Finset ℂ :=
  {-1 / 2, 0, 1 / 2}

/-- The marked points of the examples are real. -/
theorem im_eq_zero_of_mem_examplePunctures {p : ℂ} (hp : p ∈ examplePunctures) : p.im = 0 := by
  simp only [examplePunctures, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp

/-- **A fork below the marked points.**  Let `D` be a convex set that has `-i/2`, `-1/2` and
`1/2` in its interior and `-i` on its boundary.  With the marked points `-1/2`, `0`, `1/2`, the
vertex `z = -i/2` lies below the marked points; the handle runs straight down to the boundary
point `-i`, and the tines run straight up to `-1/2` and `1/2`. -/
noncomputable def downFork (hD : Convex ℝ D) (hz : -Complex.I / 2 ∈ interior D)
    (hd : -Complex.I ∈ D) (hd' : -Complex.I ∉ interior D) (h₁ : (-1 / 2 : ℂ) ∈ interior D)
    (h₂ : (1 / 2 : ℂ) ∈ interior D) : ForkEdges D examplePunctures (-Complex.I) :=
  ofSegments hD (z := -Complex.I / 2) (pᵢ := -1 / 2) (pⱼ := 1 / 2) hz hd hd' h₁ h₂
    (by simp [examplePunctures])
    (by simp [examplePunctures])
    (fun p hp hseg => by
      obtain ⟨θ, h0, -, -, him⟩ := exists_of_mem_segment hseg
      rw [im_eq_zero_of_mem_examplePunctures hp] at him
      simp at him
      linarith)
    (fun p hp hseg => by
      obtain ⟨θ, -, -, hre, him⟩ := exists_of_mem_segment hseg
      rw [im_eq_zero_of_mem_examplePunctures hp] at him
      simp at hre him
      have hθ : θ = 1 := by linarith
      apply Complex.ext
      · rw [hre, hθ]; simp
      · rw [im_eq_zero_of_mem_examplePunctures hp]; simp)
    (fun p hp hseg => by
      obtain ⟨θ, -, -, hre, him⟩ := exists_of_mem_segment hseg
      rw [im_eq_zero_of_mem_examplePunctures hp] at him
      simp at hre him
      have hθ : θ = 1 := by linarith
      apply Complex.ext
      · rw [hre, hθ]; simp
      · rw [im_eq_zero_of_mem_examplePunctures hp]; simp)
    (not_sameRay_of_re (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      fun r₁ r₂ _ h₂ => by
        simp
        positivity)
    (not_sameRay_of_re (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      fun r₁ r₂ _ h₂ => by
        simp
        positivity)
    (not_sameRay_of_re (by norm_num [Complex.ext_iff]) (by norm_num [Complex.ext_iff])
      fun r₁ r₂ h₁ h₂ => by
        simp
        intro h
        nlinarith)

/-- **The fork of Figure 1** in the closed unit disc, with the marked points `-1/2`, `0`, `1/2`
and the boundary point `-i`: the vertex `-i/2` below the marked points, joined by straight edges
to `-i`, `-1/2` and `1/2`. -/
noncomputable def figureOne : ForkEdges (Metric.closedBall 0 1) examplePunctures (-Complex.I) :=
  downFork (convex_closedBall 0 1)
    (by rw [interior_closedBall 0 one_ne_zero]; simp; norm_num)
    (by simp)
    (by rw [interior_closedBall 0 one_ne_zero]; simp)
    (by rw [interior_closedBall 0 one_ne_zero]; simp; norm_num)
    (by rw [interior_closedBall 0 one_ne_zero]; simp; norm_num)

/-- The closed unit disc with three marked points on the real axis carries a fork. -/
theorem nonempty_closedBall :
    Nonempty (ForkEdges (Metric.closedBall 0 1) examplePunctures (-Complex.I)) :=
  ⟨figureOne⟩

/-- The vertices of the fork of Figure 1. -/
theorem figureOne_vertices :
    figureOne.z = -Complex.I / 2 ∧ figureOne.pᵢ = -1 / 2 ∧ figureOne.pⱼ = 1 / 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The fork of Figure 1 passes between the marked points: it does not contain the marked
point `0`. -/
theorem zero_notMem_carrier_figureOne : (0 : ℂ) ∉ figureOne.carrier := by
  intro h
  have h' : (0 : ℂ) ∈ figureOne.carrier ∩ (examplePunctures : Set ℂ) :=
    ⟨h, by simp [examplePunctures]⟩
  rw [carrier_inter_marked, figureOne_vertices.2.1, figureOne_vertices.2.2] at h'
  norm_num at h'

/-- The closed square with side `2` centred at the origin. -/
def square : Set ℂ :=
  Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1

/-- The square is convex. -/
theorem convex_square : Convex ℝ square := by
  intro x hx y hy a b ha hb hab
  simp only [square, Complex.mem_reProdIm, mem_Icc, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hx hy ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The interior of the square. -/
theorem interior_square : interior square = Ioo (-1 : ℝ) 1 ×ℂ Ioo (-1 : ℝ) 1 := by
  rw [square, Complex.interior_reProdIm, interior_Icc]

/-- **A fork in a disc that is not round**: the same straight fork in the closed square, whose
boundary point `-i` is the midpoint of the lower side. -/
noncomputable def squareFork : ForkEdges square examplePunctures (-Complex.I) :=
  downFork convex_square
    (by rw [interior_square, Complex.mem_reProdIm]; simp; norm_num)
    (by rw [square, Complex.mem_reProdIm]; simp)
    (by rw [interior_square, Complex.mem_reProdIm]; simp)
    (by rw [interior_square, Complex.mem_reProdIm]; simp; norm_num)
    (by rw [interior_square, Complex.mem_reProdIm]; simp; norm_num)

/-- The closed square with three marked points on the real axis carries a fork. -/
theorem nonempty_square : Nonempty (ForkEdges square examplePunctures (-Complex.I)) :=
  ⟨squareFork⟩

/-- No fork of the closed unit disc has its handle end at the centre. -/
theorem isEmpty_closedBall_zero : IsEmpty (ForkEdges (Metric.closedBall 0 1) examplePunctures 0) :=
  isEmpty_of_mem _ _ _ (by simp [examplePunctures])

/-- No fork of the closed unit disc has its handle end at the interior point `i/2`. -/
theorem isEmpty_closedBall_interior :
    IsEmpty (ForkEdges (Metric.closedBall 0 1) examplePunctures (Complex.I / 2)) :=
  isEmpty_of_notMem_frontier _ _ _ (by
    rw [frontier_closedBall 0 one_ne_zero]
    simp)

/-- With a single marked point the closed unit disc carries no fork. -/
theorem isEmpty_closedBall_singleton :
    IsEmpty (ForkEdges (Metric.closedBall 0 1) {0} (-Complex.I)) :=
  isEmpty_of_card_lt_two _ _ _ (by simp)

end ForkEdges

/-! ### The fork as a set of points -/

namespace Fork

open Set unitInterval ForkEdges

variable {D : Set ℂ} {P : Finset ℂ} {d : ℂ}

/-- The fork that three edges cover. -/
def ofEdges (E : ForkEdges D P d) : Fork D P d :=
  ⟨E.carrier, E.z, E.pᵢ, E.pⱼ, E.handle, E.tine₁, E.tine₂, E.isForkEdges, rfl⟩

/-- **A fork is its set of points**: two forks with the same points are equal. -/
theorem carrier_injective : Function.Injective (carrier : Fork D P d → Set ℂ) := by
  rintro ⟨c, h⟩ ⟨c', h'⟩ (rfl : c = c')
  rfl

/-- Every fork is covered by three edges. -/
theorem ofEdges_surjective : Function.Surjective (ofEdges : ForkEdges D P d → Fork D P d) := by
  rintro ⟨c, z, pᵢ, pⱼ, handle, tine₁, tine₂, h, rfl⟩
  exact ⟨ofIsForkEdges h, rfl⟩

/-- Two systems of edges give the same fork exactly when they cover the same set. -/
theorem ofEdges_eq_ofEdges_iff {E E' : ForkEdges D P d} :
    ofEdges E = ofEdges E' ↔ E.carrier = E'.carrier :=
  ⟨fun h => congrArg carrier h, fun h => carrier_injective h⟩

/-- **The order of the tines is no part of a fork**: exchanging the tines gives another system
of edges and the same fork. -/
theorem ofEdges_swap (E : ForkEdges D P d) : ofEdges E.swap = ofEdges E ∧ E.swap ≠ E :=
  ⟨carrier_injective E.carrier_swap, fun h => E.pᵢ_ne_pⱼ (congrArg ForkEdges.pⱼ h)⟩

/-- A fork lies in `D`. -/
theorem subset (F : Fork D P d) : F.carrier ⊆ D := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.carrier_subset

/-- A fork meets the boundary of `D` in the point `d` alone. -/
theorem inter_frontier (F : Fork D P d) : F.carrier ∩ frontier D = {d} := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.carrier_inter_frontier

/-- A fork meets the marked points in exactly two of them. -/
theorem ncard_inter_marked (F : Fork D P d) : (F.carrier ∩ (P : Set ℂ)).ncard = 2 := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [show (ofEdges E).carrier = E.carrier from rfl, E.carrier_inter_marked]
  exact Set.ncard_pair E.pᵢ_ne_pⱼ

/-- The point `d` of the boundary is a point of every fork. -/
theorem d_mem_carrier (F : Fork D P d) : d ∈ F.carrier := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.vertices_subset_carrier (by simp)

/-- The point `d` of a fork lies on the boundary of `D`. -/
theorem boundaryPoint_mem_frontier (F : Fork D P d) : d ∈ frontier D := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.d_mem_frontier

/-- The point `d` of a fork is no marked point. -/
theorem boundaryPoint_notMem_marked (F : Fork D P d) : d ∉ P := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.d_notMem

/-- A fork needs two marked points. -/
theorem two_le_card_marked (F : Fork D P d) : 2 ≤ P.card := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.two_le_card

/-- The marked points of a fork are interior points of `D`. -/
theorem inter_marked_subset_interior (F : Fork D P d) :
    F.carrier ∩ (P : Set ℂ) ⊆ interior D := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [show (ofEdges E).carrier = E.carrier from rfl, E.carrier_inter_marked]
  rintro x (rfl | rfl)
  · exact E.pᵢ_mem_interior
  · exact E.pⱼ_mem_interior

/-- A fork is a compact subset of the plane. -/
theorem isCompact (F : Fork D P d) : IsCompact F.carrier := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.isCompact_carrier

/-- A fork is path-connected. -/
theorem isPathConnected (F : Fork D P d) : IsPathConnected F.carrier := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  exact E.isPathConnected_carrier

/-- The vertex of a fork: the common end of its three edges. -/
noncomputable def vertex (F : Fork D P d) : ℂ :=
  (ofEdges_surjective F).choose.z

/-- The handle of a fork, as a set: the edge that ends at `d`. -/
noncomputable def handle (F : Fork D P d) : Set ℂ :=
  range (ofEdges_surjective F).choose.handle

/-- The tine edge of a fork, as a set: the union of the two other edges. -/
noncomputable def tineEdge (F : Fork D P d) : Set ℂ :=
  range (ofEdges_surjective F).choose.tinePath

/-- **The vertex of a fork does not depend on the edges that cover it.** -/
theorem vertex_ofEdges (E : ForkEdges D P d) : (ofEdges E).vertex = E.z :=
  z_eq_of_carrier_eq (congrArg carrier (ofEdges_surjective (ofEdges E)).choose_spec)

/-- **The handle of a fork does not depend on the edges that cover it.** -/
theorem handle_ofEdges (E : ForkEdges D P d) : (ofEdges E).handle = range E.handle :=
  range_handle_eq_of_carrier_eq (congrArg carrier (ofEdges_surjective (ofEdges E)).choose_spec)

/-- **The tine edge of a fork does not depend on the edges that cover it.** -/
theorem tineEdge_ofEdges (E : ForkEdges D P d) : (ofEdges E).tineEdge = range E.tinePath :=
  range_tinePath_eq_of_carrier_eq
    (congrArg carrier (ofEdges_surjective (ofEdges E)).choose_spec)

/-- A fork is the union of its handle and its tine edge. -/
theorem handle_union_tineEdge (F : Fork D P d) : F.handle ∪ F.tineEdge = F.carrier := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [handle_ofEdges, tineEdge_ofEdges]
  exact E.carrier_eq.symm

/-- The handle and the tine edge of a fork meet in its vertex alone. -/
theorem handle_inter_tineEdge (F : Fork D P d) : F.handle ∩ F.tineEdge = {F.vertex} := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [handle_ofEdges, tineEdge_ofEdges, vertex_ofEdges]
  exact E.range_handle_inter_range_tinePath

/-- The handle is the edge that contains `d`: the tine edge does not contain it. -/
theorem d_mem_handle (F : Fork D P d) : d ∈ F.handle ∧ d ∉ F.tineEdge := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [handle_ofEdges, tineEdge_ofEdges, E.range_tinePath]
  exact ⟨⟨1, by simp⟩, fun h => h.elim E.d_notMem_range_tine.1 E.d_notMem_range_tine.2⟩

/-- The two marked points of a fork lie on its tine edge. -/
theorem inter_marked_subset_tineEdge (F : Fork D P d) :
    F.carrier ∩ (P : Set ℂ) ⊆ F.tineEdge := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [tineEdge_ofEdges, show (ofEdges E).carrier = E.carrier from rfl, E.carrier_inter_marked,
    E.range_tinePath]
  rintro x (rfl | rfl)
  · exact Or.inl ⟨1, by simp⟩
  · exact Or.inr ⟨1, by simp⟩

/-- The vertex of a fork is no marked point. -/
theorem vertex_notMem_marked (F : Fork D P d) : F.vertex ∉ P := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [vertex_ofEdges]
  exact E.z_notMem

/-- **The vertex is the only branch point of a fork**: removing a point other than the vertex
leaves a union of two connected sets. -/
theorem exists_isPreconnected_union_eq_diff (F : Fork D P d) {x : ℂ} (hx : x ∈ F.carrier)
    (hxz : x ≠ F.vertex) :
    ∃ A B : Set ℂ, IsPreconnected A ∧ IsPreconnected B ∧ F.carrier \ {x} = A ∪ B := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [vertex_ofEdges] at hxz
  have h0 : ∀ {w : ℂ} (γ : Path E.z w) (s : I), x = γ s → s ≠ 0 := fun γ s hs h0 =>
    hxz (by rw [hs, h0, γ.source])
  rcases hx with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
  · exact exists_isPreconnected_union_eq E.handle E.tine₁ E.tine₂ E.handle_injective
      E.handle_tine₁ E.handle_tine₂ (h0 _ s rfl)
  · obtain ⟨A, B, hA, hB, hAB⟩ := exists_isPreconnected_union_eq E.tine₁ E.handle E.tine₂
      E.tine₁_injective (fun s s' h => (E.eq_zero_of_handle_eq_tine₁ h.symm).2) E.tine₁_tine₂
      (h0 _ s rfl)
    refine ⟨A, B, hA, hB, ?_⟩
    rw [← hAB, union_comm (range E.tine₁)]
    rfl
  · obtain ⟨A, B, hA, hB, hAB⟩ := exists_isPreconnected_union_eq E.tine₂ E.handle E.tine₁
      E.tine₂_injective (fun s s' h => (E.eq_zero_of_handle_eq_tine₂ h.symm).2)
      (fun s s' h => (E.eq_zero_of_tine₁_eq_tine₂ h.symm).2) (h0 _ s rfl)
    refine ⟨A, B, hA, hB, ?_⟩
    rw [← hAB, union_comm (range E.tine₂), union_right_comm]
    rfl

/-- **The vertex separates the three ends of a fork**: a connected subset of a fork that misses
the vertex contains at most one of the boundary point and the marked points. -/
theorem subsingleton_inter_ends (F : Fork D P d) {S : Set ℂ} (hS : IsPreconnected S)
    (hsub : S ⊆ F.carrier) (hz : F.vertex ∉ S) : (S ∩ insert d (P : Set ℂ)).Subsingleton := by
  obtain ⟨E, rfl⟩ := ofEdges_surjective F
  rw [vertex_ofEdges] at hz
  obtain ⟨h₁, h₂, h₃⟩ := E.not_two_ends_of_isPreconnected hS hsub hz
  have key : ∀ x ∈ S ∩ insert d (P : Set ℂ), x = d ∨ x = E.pᵢ ∨ x = E.pⱼ := by
    rintro x ⟨hxS, hx | hx⟩
    · exact Or.inl hx
    · have hxP : x ∈ E.carrier ∩ (P : Set ℂ) := ⟨hsub hxS, hx⟩
      rw [E.carrier_inter_marked] at hxP
      exact Or.inr hxP
  intro x hx y hy
  rcases key x hx with rfl | rfl | rfl <;> rcases key y hy with rfl | rfl | rfl
  · rfl
  · exact absurd ⟨hx.1, hy.1⟩ h₁
  · exact absurd ⟨hx.1, hy.1⟩ h₂
  · exact absurd ⟨hy.1, hx.1⟩ h₁
  · rfl
  · exact absurd ⟨hx.1, hy.1⟩ h₃
  · exact absurd ⟨hy.1, hx.1⟩ h₂
  · exact absurd ⟨hy.1, hx.1⟩ h₃
  · rfl

/-- The image of a fork under a homeomorphism `h` of the plane is a fork in the image of `D`,
with respect to the images of the marked points and of the boundary point. -/
noncomputable def image (h : ℂ ≃ₜ ℂ) (F : Fork D P d) :
    Fork (h '' D) (P.map h.toEquiv.toEmbedding) (h d) :=
  ⟨h '' F.carrier, by
    obtain ⟨E, rfl⟩ := ofEdges_surjective F
    have hE := (ofEdges (E.map h)).exists_edges
    rwa [show (ofEdges (E.map h)).carrier = h '' (ofEdges E).carrier from E.carrier_map h] at hE⟩

/-- The image of the fork of three edges is the fork of their images. -/
theorem image_ofEdges (h : ℂ ≃ₜ ℂ) (E : ForkEdges D P d) :
    (ofEdges E).image h = ofEdges (E.map h) :=
  carrier_injective (E.carrier_map h).symm

/-- A set carries a fork exactly when it carries three edges of a fork. -/
theorem nonempty_iff : Nonempty (Fork D P d) ↔ Nonempty (ForkEdges D P d) :=
  ⟨fun ⟨F⟩ => ⟨(ofEdges_surjective F).choose⟩, fun ⟨E⟩ => ⟨ofEdges E⟩⟩

/-- The closed unit disc with the marked points `-1/2`, `0`, `1/2` carries a fork with the
boundary point `-i`, and so does the closed square. -/
theorem nonempty_unitDisc :
    Nonempty (Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I)) :=
  nonempty_iff.2 ForkEdges.nonempty_closedBall

/-- The closed square with the marked points `-1/2`, `0`, `1/2` carries a fork with the
boundary point `-i`: the disc need not be round. -/
theorem nonempty_squareDisc : Nonempty (Fork square examplePunctures (-Complex.I)) :=
  nonempty_iff.2 ForkEdges.nonempty_square

/-- The open unit disc carries no fork: a fork reaches the boundary. -/
theorem isEmpty_openDisc (P : Finset ℂ) (d : ℂ) : IsEmpty (Fork (Metric.ball 0 1) P d) :=
  not_nonempty_iff.1 fun h => (ForkEdges.isEmpty_ball P d).false (nonempty_iff.1 h).some

/-- With a single marked point the closed unit disc carries no fork. -/
theorem isEmpty_unitDisc_singleton : IsEmpty (Fork (Metric.closedBall 0 1) {0} (-Complex.I)) :=
  not_nonempty_iff.1 fun h => ForkEdges.isEmpty_closedBall_singleton.false (nonempty_iff.1 h).some

/-- No fork of the closed unit disc contains the interior point `i/2` as its boundary point. -/
theorem isEmpty_unitDisc_interior :
    IsEmpty (Fork (Metric.closedBall 0 1) examplePunctures (Complex.I / 2)) :=
  not_nonempty_iff.1 fun h => ForkEdges.isEmpty_closedBall_interior.false (nonempty_iff.1 h).some

/-- The straight path from `a` to `b` covers the segment from `a` to `b`. -/
theorem range_segPath (a b : ℂ) : range (segPath a b) = segment ℝ a b := by
  rw [segment_eq_image']
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, s.2, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨⟨θ, hθ⟩, rfl⟩

/-- **The fork of Figure 1** in the closed unit disc, with the marked points `-1/2`, `0`, `1/2`
and the boundary point `-i`. -/
noncomputable def ofFigureOne : Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I) :=
  ofEdges ForkEdges.figureOne

/-- The fork of Figure 1 is the union of the three segments from `-i/2` to `-i`, `-1/2` and
`1/2`. -/
theorem carrier_ofFigureOne : ofFigureOne.carrier =
    segment ℝ (-Complex.I / 2) (-Complex.I) ∪ segment ℝ (-Complex.I / 2) (-1 / 2) ∪
      segment ℝ (-Complex.I / 2) (1 / 2) := by
  rw [← range_segPath, ← range_segPath, ← range_segPath]
  rfl

/-- The vertex of the fork of Figure 1 is `-i/2`, its handle is the segment down to `-i` and its
tine edge is the union of the segments up to `-1/2` and `1/2`. -/
theorem vertex_ofFigureOne : ofFigureOne.vertex = -Complex.I / 2 ∧
    ofFigureOne.handle = segment ℝ (-Complex.I / 2) (-Complex.I) ∧
    ofFigureOne.tineEdge =
      segment ℝ (-Complex.I / 2) (-1 / 2) ∪ segment ℝ (-Complex.I / 2) (1 / 2) := by
  refine ⟨vertex_ofEdges _, ?_, ?_⟩
  · rw [ofFigureOne, handle_ofEdges, ← range_segPath]
    rfl
  · rw [ofFigureOne, tineEdge_ofEdges, ForkEdges.range_tinePath, ← range_segPath, ← range_segPath]
    rfl

/-- The handle of Figure 1 alone is no fork: it meets no marked point. -/
theorem not_exists_carrier_eq_handle :
    ¬ ∃ F : Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I),
      F.carrier = segment ℝ (-Complex.I / 2) (-Complex.I) := by
  rintro ⟨F, hF⟩
  have h2 := F.ncard_inter_marked
  have hempty : segment ℝ (-Complex.I / 2) (-Complex.I) ∩ (examplePunctures : Set ℂ) = ∅ := by
    ext p
    simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false]
    rintro ⟨hseg, hp⟩
    obtain ⟨θ, h0, -, -, him⟩ := exists_of_mem_segment hseg
    rw [im_eq_zero_of_mem_examplePunctures hp] at him
    simp at him
    linarith
  rw [hF, hempty, Set.ncard_empty] at h2
  exact absurd h2 (by norm_num)

/-- The tine edge of Figure 1 alone is no fork: it does not reach the boundary point. -/
theorem not_exists_carrier_eq_tines :
    ¬ ∃ F : Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I),
      F.carrier = segment ℝ (-Complex.I / 2) (-1 / 2) ∪ segment ℝ (-Complex.I / 2) (1 / 2) := by
  rintro ⟨F, hF⟩
  have hd := F.d_mem_carrier
  rw [hF] at hd
  rcases hd with hd | hd
  · obtain ⟨θ, h0, -, -, him⟩ := exists_of_mem_segment hd
    simp at him
    linarith
  · obtain ⟨θ, h0, -, -, him⟩ := exists_of_mem_segment hd
    simp at him
    linarith

/-- The fork of Figure 1 with a third tine to the marked point `0` is no fork: it meets three
marked points. -/
theorem not_exists_carrier_eq_trident :
    ¬ ∃ F : Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I),
      F.carrier = ofFigureOne.carrier ∪ segment ℝ (-Complex.I / 2) 0 := by
  rintro ⟨F, hF⟩
  have h2 := F.ncard_inter_marked
  have hsub : (examplePunctures : Set ℂ) ⊆ F.carrier := by
    rw [hF]
    intro p hp
    simp only [examplePunctures, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (ForkEdges.figureOne.vertices_subset_carrier (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (right_mem_segment ℝ _ _)
    · exact Or.inl (ForkEdges.figureOne.vertices_subset_carrier (Or.inr (Or.inr (Or.inr rfl))))
  have h3 : (examplePunctures : Set ℂ).ncard = 3 := by
    rw [Set.ncard_coe_finset, examplePunctures, Finset.card_insert_of_notMem, Finset.card_pair]
    · norm_num
    · simp
      norm_num
  rw [inter_eq_right.2 hsub, h3] at h2
  exact absurd h2 (by norm_num)

/-- An arc through four vertices is no fork: in the path from `-i` through `-i/2` and `-1/2` to
`1/2`, a tree whose third edge joins the two marked points `-1/2` and `1/2`, no point is an end
of all three edges. -/
theorem not_exists_carrier_eq_arc :
    ¬ ∃ F : Fork (Metric.closedBall 0 1) {-1 / 2, 1 / 2} (-Complex.I),
      F.carrier = segment ℝ (-Complex.I) (-Complex.I / 2) ∪
        segment ℝ (-Complex.I / 2) (-1 / 2) ∪ segment ℝ (-1 / 2) (1 / 2) := by
  rintro ⟨F, hF⟩
  by_cases hv : F.vertex ∈ segment ℝ (-1 / 2 : ℂ) (1 / 2)
  · have hne : F.vertex ≠ -1 / 2 := fun h => F.vertex_notMem_marked (by rw [h]; simp)
    have hS : IsPreconnected (segment ℝ (-Complex.I) (-Complex.I / 2) ∪
        segment ℝ (-Complex.I / 2) (-1 / 2)) :=
      IsPreconnected.union (-Complex.I / 2) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
    have hz : F.vertex ∉ segment ℝ (-Complex.I) (-Complex.I / 2) ∪
        segment ℝ (-Complex.I / 2) (-1 / 2) := by
      obtain ⟨θ, -, -, -, him⟩ := exists_of_mem_segment hv
      simp at him
      rintro (h | h)
      · obtain ⟨θ', h0, h1, -, him'⟩ := exists_of_mem_segment h
        rw [him] at him'
        simp at him'
        nlinarith
      · obtain ⟨θ', h0, h1, hre', him'⟩ := exists_of_mem_segment h
        rw [him] at him'
        simp at hre' him'
        have hθ' : θ' = 1 := by linarith
        refine hne (Complex.ext ?_ ?_)
        · rw [hre', hθ']
          simp
        · rw [him]
          simp
    have h := F.subsingleton_inter_ends hS (by rw [hF]; exact subset_union_left) hz
      ⟨Or.inl (left_mem_segment ℝ _ _), by simp⟩ ⟨Or.inr (right_mem_segment ℝ _ _), by simp⟩
    have h' := congrArg Complex.re h
    norm_num at h'
  · have h := F.subsingleton_inter_ends (convex_segment (-1 / 2 : ℂ) (1 / 2)).isPreconnected
      (by rw [hF]; exact subset_union_right) hv
      ⟨left_mem_segment ℝ _ _, by simp⟩ ⟨right_mem_segment ℝ _ _, by simp⟩
    have h' := congrArg Complex.re h
    norm_num at h'

/-- The closed unit disc itself is no fork: it meets the boundary in more than one point. -/
theorem not_exists_carrier_eq_closedBall :
    ¬ ∃ F : Fork (Metric.closedBall 0 1) examplePunctures (-Complex.I),
      F.carrier = Metric.closedBall 0 1 := by
  rintro ⟨F, hF⟩
  have h : Complex.I ∈ F.carrier ∩ frontier (Metric.closedBall (0 : ℂ) 1) := by
    rw [hF, frontier_closedBall 0 one_ne_zero]
    simp
  rw [F.inter_frontier] at h
  have h' := congrArg Complex.im (mem_singleton_iff.1 h)
  norm_num at h'

end Fork

end Braid

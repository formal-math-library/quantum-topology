/-
The sides that meet at a point of the boundary of a foam.
-/
import Canon.Lemmas.Checks.GlFoam.SingularPoints
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Points of the boundary of a foam

At a point of the boundary of a foam either two sides of the boundary meet, which belong to one
facet, or three, at the end of one binding, which belong to the three facets along this binding.

## Main statements

* `Checks.FoamDegree.card_thickAt_eq_ncard`: the bindings at a vertex are the branch points of its
  link.
* `Checks.FoamDegree.card_rimAt`: the number of boundary sides at a point of the boundary.
* `Checks.FoamDegree.exists_rimAt_eq_pair`, `Checks.FoamDegree.exists_rimAt_eq`: these sides and
  their facets.
-/

namespace Checks.FoamDegree

open GlFoam Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The other end of a side at a vertex. -/
theorem exists_neighbour {v : α} {s : F.Side} (hs : v ∈ edge F.vertex s) :
    ∃ z : neighbours F.vertex v, edge F.vertex s = s(v, (z : α)) := by
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hs
  exact ⟨⟨z, s, hz⟩, hz⟩

/-- The bindings at a vertex are as many as the branch points of its link. -/
theorem card_thickAt_eq_ncard (v : α) :
    (F.thickAt v).card = (branchPoints (linkGraph F.vertex v)).ncard := by
  choose z hz using fun (s : F.Side) (hs : s ∈ (F.thickAt v : Set F.Side)) =>
    exists_neighbour (mem_thickAt.1 (Finset.mem_coe.1 hs)).1
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun s hs => z s hs) (fun s hs => ?_) (fun s s' hs hs' h => ?_)
    fun x hx => ?_
  · exact (mem_branchPoints_iff _ (hz s hs)).2 (mem_thickAt.1 (Finset.mem_coe.1 hs)).2.1
  · exact eq_of_thick (mem_thickAt.1 (Finset.mem_coe.1 hs)).2
      (mem_thickAt.1 (Finset.mem_coe.1 hs')).2 (by rw [hz s hs, hz s' hs', h])
  · obtain ⟨s, hs⟩ := x.2
    obtain ⟨p, hp, e⟩ := exists_thick_along ((mem_branchPoints_iff x hs).1 hx)
      (hs ▸ Sym2.mem_mk_left v (x : α))
    exact ⟨p, Finset.mem_coe.2 hp,
      Subtype.ext (Sym2.congr_right.1 ((hz p _).symm.trans (e.symm.trans hs)))⟩

/-- A vertex with a side belongs to the triangles. -/
theorem mem_points_of_mem_edge {v : α} {s : F.Side} (hs : v ∈ edge F.vertex s) :
    v ∈ points F.vertex :=
  mem_points_of_neighbour (exists_neighbour hs).choose

/-- At an inner point there are no, two or four bindings. -/
theorem card_thickAt_of_isInner {v : α} (hv : IsInner F v) :
    (F.thickAt v).card = 0 ∨ (F.thickAt v).card = 2 ∨ (F.thickAt v).card = 4 := by
  rcases (F.thickAt v).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · simp [h]
  have hp := mem_points_of_mem_edge (mem_thickAt.1 hs).1
  rw [card_thickAt_eq_ncard]
  exact ((F.link v hp).resolve_right fun h => by
    obtain ⟨s, hs, hsv⟩ := (F.isBoundaryLink_iff hp).1 h
    exact hv s hsv hs).2.2.2.1

/-- A point of the boundary has the link of a boundary point. -/
theorem isBoundaryLink_of_not_isInner {v : α} (hv : ¬ IsInner F v) :
    IsBoundaryLink (linkGraph F.vertex v) := by
  simp only [IsInner, not_forall, not_not] at hv
  obtain ⟨s, hs, hb⟩ := hv
  exact (F.isBoundaryLink_iff (mem_points_of_mem_edge hs)).2 ⟨s, hb, hs⟩

/-- At a point of the boundary at most one binding ends. -/
theorem card_thickAt_le_one {v : α} (hv : ¬ IsInner F v) : (F.thickAt v).card ≤ 1 := by
  rw [card_thickAt_eq_ncard]
  exact (isBoundaryLink_of_not_isInner hv).2.2.2

/-- A vertex with two or more thick sides is an inner point. -/
theorem isInner_of_two_le {v : α} (h : 2 ≤ (F.thickAt v).card) : IsInner F v :=
  by_contra fun hv => absurd (card_thickAt_le_one hv) (by omega)

open scoped Classical in
/-- The sides of the boundary at a vertex. -/
noncomputable def rimAt (F : Foam α) (v : α) : Finset F.Side :=
  Finset.univ.filter fun s => v ∈ edge F.vertex s ∧ IsBoundary F.vertex s

/-- Membership in the boundary sides at a vertex. -/
theorem mem_rimAt {v : α} {s : F.Side} :
    s ∈ rimAt F v ↔ v ∈ edge F.vertex s ∧ IsBoundary F.vertex s := by
  simp [rimAt]

/-- A side of the boundary is the only side along its edge. -/
theorem eq_of_isBoundary {s s' : F.Side} (hs : IsBoundary F.vertex s)
    (h : edge F.vertex s' = edge F.vertex s) : s' = s :=
  Finset.card_le_one.1 (le_of_eq hs) s' (mem_sidesAlong.2 h) s (mem_sidesAlong_self s)

/-- **At a point of the boundary there are two sides of the boundary, or three if a binding ends
there.** -/
theorem card_rimAt {v : α} (hv : ¬ IsInner F v) :
    (rimAt F v).card = (F.thickAt v).card + 2 := by
  classical
  have := (finite_neighbours F v).fintype
  have hT := (isBoundaryLink_of_not_isInner hv).1
  have deg : ∀ (z : neighbours F.vertex v) (s : F.Side), edge F.vertex s = s(v, (z : α)) →
      (linkGraph F.vertex v).degree z = (sidesAlong F.vertex s).card := fun z s hs => by
    rw [← ncard_neighborSet z hs, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      SimpleGraph.card_neighborSet_eq_degree]
  have hA : (rimAt F v).card =
      (Finset.univ.filter fun z => (linkGraph F.vertex v).degree z = 1).card := by
    choose z hz using fun (s : F.Side) (hs : s ∈ rimAt F v) =>
      exists_neighbour (mem_rimAt.1 hs).1
    refine Finset.card_bij (fun s hs => z s hs) (fun s hs => ?_) (fun s hs s' hs' h => ?_)
      fun x hx => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (deg _ s (hz s hs)).trans (mem_rimAt.1 hs).2⟩
    · exact eq_of_isBoundary (mem_rimAt.1 hs').2 (by rw [hz s hs, hz s' hs', h])
    · obtain ⟨s, hs⟩ := x.2
      have hsv : s ∈ rimAt F v := mem_rimAt.2 ⟨hs ▸ Sym2.mem_mk_left v (x : α),
        (deg x s hs).symm.trans (Finset.mem_filter.1 hx).2⟩
      exact ⟨s, hsv, Subtype.ext (Sym2.congr_right.1 ((hz s hsv).symm.trans hs))⟩
  have hB : (F.thickAt v).card =
      (Finset.univ.filter fun z => (linkGraph F.vertex v).degree z = 3).card := by
    rw [card_thickAt_eq_ncard, branchPoints, Set.ncard_eq_toFinset_card']
    refine congrArg Finset.card (Finset.ext fun z => ?_)
    rw [Set.mem_toFinset, Set.mem_ofPred_eq, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      SimpleGraph.card_neighborSet_eq_degree, Finset.mem_filter, and_iff_right (Finset.mem_univ z)]
  have hsum : ∑ z, (linkGraph F.vertex v).degree z + (rimAt F v).card =
      2 * Fintype.card (neighbours F.vertex v) + (F.thickAt v).card := by
    rw [hA, hB, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, mul_comm,
      ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    obtain ⟨s, hs⟩ := z.2
    have h1 := F.sides_le s
    have h2 : 0 < (sidesAlong F.vertex s).card := Finset.card_pos.2 ⟨s, mem_sidesAlong_self s⟩
    rw [deg z s hs]
    split_ifs <;> omega
  have h1 := (linkGraph F.vertex v).sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  omega

/-- **At a point of the boundary with no binding two sides of the boundary bound one sector**, to
which all corners there belong. -/
theorem exists_rimAt_eq_pair {v : α} (hv : ¬ IsInner F v) (h : F.thickAt v = ∅) :
    ∃ x y, rimAt F v = {x, y} ∧ x ≠ y ∧ label x = label y ∧
      ∀ c : F.Side, tail F.vertex c = v → label c = label x := by
  have rim : ∀ {s : F.Side}, v ∈ edge F.vertex s → ¬ Triangulation.IsRegular F.vertex s →
      s ∈ rimAt F v := fun {s} hs hr => mem_rimAt.2 ⟨hs, (binding_or_boundary hr).resolve_left
    fun hb => by
      obtain ⟨p, hp, -⟩ := exists_thick_along hb hs
      exact absurd (h ▸ hp) (Finset.notMem_empty p)⟩
  obtain ⟨x, y, hxy⟩ : ∃ x y : F.Side, Across v x y := by
    simp only [IsInner, not_forall, not_not] at hv
    obtain ⟨s, hs, hb⟩ := hv
    rcases Sym2.mem_iff.1 hs with rfl | rfl
    · exact ⟨s, exists_across (not_isRegular_of_isBoundary hb)⟩
    · obtain ⟨x, hx⟩ := exists_across' (not_isRegular_of_isBoundary hb)
      exact ⟨x, s, hx⟩
  have hne : x ≠ y := fun e => hxy.edge_ne (by rw [e])
  have hset : rimAt F v = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact rim hxy.mem_start hxy.start_side
      · exact rim hxy.mem_end hxy.end_side
    · rw [card_rimAt hv, h, Finset.card_pair hne, Finset.card_empty]
  refine ⟨x, y, hset, hne, hxy.label_eq, fun c hc => ?_⟩
  obtain ⟨x', hx', e⟩ := exists_start_of_corner hxy.start_side hxy.mem_start hc
  have hx'v := (tail_eq_of_surfacePoint e).trans hc
  have hm := rim (hx'v ▸ Sym2.mem_mk_left _ _) hx'
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm
  have hx'x : x' = x := hm.resolve_right fun e => tail_ne_head y (by rw [← e, hx'v, e, hxy.head_eq])
  rw [← hx'x]
  exact congrArg F.thickness (facet_eq_of_surfacePoint e).symm

/-- **At a point of the boundary where a binding ends there is one side of the boundary in each of
the three facets along it**, and no other facet. -/
theorem exists_rimAt_eq {v : α} (hv : ¬ IsInner F v) {p : F.Side} (hp : F.thickAt v = {p}) :
    ∃ m : F.Side → F.Side, Set.InjOn m (sidesAlong F.vertex p) ∧
      rimAt F v = (sidesAlong F.vertex p).image m ∧
      (∀ b ∈ sidesAlong F.vertex p, label (m b) = label b) ∧
      ∀ c : F.Side, tail F.vertex c = v → label c ≤ label p := by
  have hpv := mem_thickAt.1 (hp ▸ Finset.mem_singleton_self p)
  -- a side of the boundary across the sector of a side along the binding
  have key : ∀ b ∈ sidesAlong F.vertex p, ∃ m ∈ rimAt F v, Across v b m ∨ Across v m b := by
    intro b hb
    have hbe := mem_sidesAlong.1 hb
    have hbv : v ∈ edge F.vertex b := hbe ▸ hpv.1
    have hbr := not_isRegular_of_isBinding ((isBinding_congr hbe).2 hpv.2.1)
    have rim : ∀ {m : F.Side}, v ∈ edge F.vertex m → ¬ Triangulation.IsRegular F.vertex m →
        edge F.vertex m ≠ edge F.vertex b → m ∈ rimAt F v := fun {m} hm hr hne =>
      mem_rimAt.2 ⟨hm, (binding_or_boundary hr).resolve_left fun hb => by
        obtain ⟨q, hq, e⟩ := exists_thick_along hb hm
        rw [hp, Finset.mem_singleton] at hq
        exact hne (by rw [e, hq, hbe])⟩
    rcases Sym2.mem_iff.1 hbv with rfl | rfl
    · obtain ⟨m, hm⟩ := exists_across hbr
      exact ⟨m, rim hm.mem_end hm.end_side hm.edge_ne.symm, Or.inl hm⟩
    · obtain ⟨m, hm⟩ := exists_across' hbr
      exact ⟨m, rim hm.mem_start hm.start_side hm.edge_ne, Or.inr hm⟩
  choose! m hm hbm using key
  have hinj : Set.InjOn m (sidesAlong F.vertex p) := by
    intro b hb b' hb' e
    rcases hbm b hb with h | h <;> rcases hbm b' hb' with h' | h'
    · exact h.left_unique (e ▸ h')
    · exact absurd (h'.tail_eq.trans h.head_eq.symm) (e ▸ tail_ne_head (m b'))
    · exact absurd (h.tail_eq.trans h'.head_eq.symm) (e ▸ tail_ne_head (m b))
    · exact h.right_unique (e ▸ h')
  have hset : rimAt F v = (sidesAlong F.vertex p).image m := by
    refine (Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hm) ?_).symm
    rw [card_rimAt hv, hp, Finset.card_singleton, Finset.card_image_of_injOn hinj]
    exact hpv.2.1.ge
  have hl : ∀ b ∈ sidesAlong F.vertex p, label (m b) = label b := fun b hb =>
    (hbm b hb).elim (fun h => h.label_eq.symm) fun h => h.label_eq
  refine ⟨m, hinj, hset, hl, fun c hc => ?_⟩
  obtain ⟨x, hx, e⟩ := exists_start_of_corner (not_isRegular_of_isBinding hpv.2.1) hpv.1 hc
  have hxv : v ∈ edge F.vertex x := ((tail_eq_of_surfacePoint e).trans hc) ▸ Sym2.mem_mk_left _ _
  have hle : ∀ b ∈ sidesAlong F.vertex p, label b ≤ label p := fun b hb => by
    by_cases h : b = p
    · rw [h]
    · exact (label_lt hpv.2 (mem_sidesAlong.1 hb) h).le
  refine (Eq.le (congrArg F.thickness (facet_eq_of_surfacePoint e).symm)).trans ?_
  rcases binding_or_boundary hx with hb | hb
  · obtain ⟨q, hq, e'⟩ := exists_thick_along hb hxv
    rw [hp, Finset.mem_singleton] at hq
    exact hle x (mem_sidesAlong.2 (hq ▸ e'))
  · have hxr := mem_rimAt.2 ⟨hxv, hb⟩
    rw [hset] at hxr
    obtain ⟨b, hbp, rfl⟩ := Finset.mem_image.1 hxr
    exact (hl b hbp).le.trans (hle b hbp)

end Checks.FoamDegree

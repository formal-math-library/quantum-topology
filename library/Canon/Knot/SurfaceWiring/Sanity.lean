/-
Tests of the wirings of a planar surface into a planar surface: discs are planar surfaces, the
ends of the arcs of a wiring, the diagrams that it completes, its crossings, and wirings of a disc
into a larger disc, an annulus and the plane.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Knot.PlaneCurves
import Canon.Knot.SurfaceWiring

/-!
# Tests of wirings of planar surfaces

* Planar surfaces: closed discs, closed annuli and the empty set are planar surfaces; a point, a
  circle and the whole plane are not.
* The arcs of a wiring have their ends exactly at the distinguished points, each of which is the end
  of exactly one arc; apart from these ends the diagram of a wiring avoids the smaller surface and
  the boundary of the larger one.
* A wiring completes the oriented diagrams in the smaller surface: where a strand of the diagram
  arrives a strand of the wiring sets off, and conversely, so that no arc joins the starts of two
  strands.
* At each crossing exactly one strand passes over.
* Examples: the wiring without strands, four radial arcs between concentric discs, two outwards and
  two inwards, an arc crossed by a closed curve, with either strand over, an arc with both ends on
  the larger disc, and the closure of one strand, an arc with both ends on the smaller disc, in an
  annulus, where it runs around the hole, and in the plane.
-/

namespace Knot.SurfaceWiringSanity

open Set Metric PlaneCurve
open scoped ContDiff Real

/-! ### Planar surfaces -/

/-- A closed disc is a planar surface. -/
theorem isPlanarSurface_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPlanarSurface (closedBall c r) :=
  closedBall_planar c hr

/-- The empty set is a planar surface. -/
theorem isPlanarSurface_empty : IsPlanarSurface (∅ : Set ℂ) :=
  ⟨isCompact_empty, by simp, 0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    fun k => k.elim0, by simp⟩

/-- A planar surface is closed. -/
theorem isClosed_of_isPlanarSurface {F : Set ℂ} (h : IsPlanarSurface F) : IsClosed F :=
  h.1.isClosed

/-- A planar surface without interior points is empty: curves and points are not surfaces. -/
theorem eq_empty_of_interior_eq_empty {F : Set ℂ} (h : IsPlanarSurface F)
    (h0 : interior F = ∅) : F = ∅ := by
  rw [← h.2.1, h0, closure_empty]

/-- A closed annulus is a planar surface; its boundary consists of two circles. -/
theorem isPlanarSurface_annulus {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    IsPlanarSurface (closedBall (0 : ℂ) r' \ ball 0 r) :=
  annulus_planar hr hrr'

/-- A circle is not a planar surface: it is compact and it is its own frontier, one simple closed
curve, but it has no interior points. -/
theorem not_isPlanarSurface_sphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ IsPlanarSurface (sphere c r) := fun h =>
  (NormedSpace.sphere_nonempty.2 hr.le).ne_empty
    (eq_empty_of_interior_eq_empty h (interior_sphere c hr.ne'))

/-- A point is not a planar surface. -/
theorem not_isPlanarSurface_singleton (z : ℂ) : ¬ IsPlanarSurface ({z} : Set ℂ) := fun h =>
  singleton_ne_empty z (eq_empty_of_interior_eq_empty h (interior_singleton z))

/-- The plane is not a planar surface: it is not compact. -/
theorem not_isPlanarSurface_univ : ¬ IsPlanarSurface (univ : Set ℂ) := fun h =>
  noncompact_univ ℂ h.1

/-- A disc with its centre removed is not a planar surface: it is not closed. -/
theorem not_isPlanarSurface_punctured : ¬ IsPlanarSurface (closedBall (0 : ℂ) 1 \ {0}) := by
  intro h
  have h0 : (0 : ℂ) ∈ closure (closedBall (0 : ℂ) 1 \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨((min (ε / 2) 1 : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact min_le_right _ _
    · rw [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (lt_min (by positivity) one_pos).ne'
    · rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
  rw [h.1.isClosed.closure_eq] at h0
  exact h0.2 rfl

/-! ### The ends of the arcs of a wiring -/

variable {F Qin Qout F' Qin' Qout' : Set ℂ}

/-- The surfaces of a wiring are closed. -/
theorem isClosed_surface (h : IsPlanarSurface F ∨ F = univ) : IsClosed F :=
  h.elim isClosed_of_isPlanarSurface fun h => h ▸ isClosed_univ

/-- An arc of a wiring begins at an output of the smaller surface or at an input of the larger
one. -/
theorem arc_zero_mem (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) :
    W.arc i 0 ∈ Qout ∪ Qin' :=
  W.range_arc_zero ▸ mem_range_self i

/-- An arc of a wiring ends at an input of the smaller surface or at an output of the larger one. -/
theorem arc_one_mem (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) :
    W.arc i 1 ∈ Qin ∪ Qout' :=
  W.range_arc_one ▸ mem_range_self i

/-- The ends of the arcs of a wiring are the distinguished points of the two surfaces. -/
theorem range_arc_ends (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    range (fun i => W.arc i 0) ∪ range (fun i => W.arc i 1) = Qin ∪ Qout ∪ (Qin' ∪ Qout') := by
  rw [W.range_arc_zero, W.range_arc_one]
  ext p
  simp only [mem_union]
  tauto

/-- The ends of an arc of a wiring are distinguished points. -/
theorem arc_end_mem (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : W.arc i t ∈ Qin ∪ Qout ∪ (Qin' ∪ Qout') := by
  rw [← range_arc_ends W]
  rcases ht with rfl | rfl
  exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]

/-- The two ends of an arc of a wiring are different points. -/
theorem arc_zero_ne_arc_one (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) :
    W.arc i 0 ≠ W.arc i 1 := fun h =>
  zero_ne_one (W.arc_ends_injective i i 0 (by simp) 1 (by simp) h).2

/-- Every distinguished point of the two surfaces is an end of exactly one arc of a wiring: there
is exactly one arc `i` and one parameter `s`, equal to `0` or `1`, with `W.arc i s = p`. -/
theorem existsUnique_arc_end (W : SurfaceWiring F Qin Qout F' Qin' Qout') {p : ℂ}
    (hp : p ∈ Qin ∪ Qout ∪ (Qin' ∪ Qout')) :
    ∃! x : Fin W.arcs × ℝ, x.2 ∈ ({0, 1} : Set ℝ) ∧ W.arc x.1 x.2 = p := by
  rw [← range_arc_ends W] at hp
  rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨(i, 0), ⟨by simp, rfl⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := W.arc_ends_injective y.1 i y.2 hy.1 0 (by simp) hy.2
    exact Prod.ext h1 h2
  · refine ⟨(i, 1), ⟨by simp, rfl⟩, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := W.arc_ends_injective y.1 i y.2 hy.1 1 (by simp) hy.2
    exact Prod.ext h1 h2

/-- No point is at once an input and an output of the two surfaces of a wiring. -/
theorem disjoint_marked (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    Disjoint (Qin ∪ Qin') (Qout ∪ Qout') := by
  have h : Disjoint (Qout ∪ Qin') (Qin ∪ Qout') := by
    rw [← W.range_arc_zero, ← W.range_arc_one, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨i', h⟩
    exact one_ne_zero (W.arc_ends_injective i' i 1 (by simp) 0 (by simp) h).2
  have h' := W.marked_disjoint
  simp only [disjoint_union_left, disjoint_union_right] at h h' ⊢
  exact ⟨⟨h.1.1.symm, h'.1.2.symm⟩, h'.2.1, h.2.2⟩

/-- The two surfaces of a wiring have finitely many distinguished points. -/
theorem finite_marked (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    (Qin ∪ Qout ∪ (Qin' ∪ Qout')).Finite := by
  rw [← range_arc_ends W]
  exact (finite_range _).union (finite_range _)

/-- The arcs of a wiring pair the points where they begin, the outputs of the smaller surface and
the inputs of the larger one, with the other distinguished points. -/
theorem ncard_marked (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    Qout.ncard + Qin'.ncard = W.arcs ∧ Qin.ncard + Qout'.ncard = W.arcs := by
  have hf := finite_marked W
  have key : ∀ s ∈ ({0, 1} : Set ℝ), (range fun i => W.arc i s).ncard = W.arcs := fun s hs => by
    rw [← image_univ, ncard_image_of_injective _ fun i i' h =>
      (W.arc_ends_injective i i' s hs s hs h).1, ncard_univ, Nat.card_fin]
  have h := W.marked_disjoint
  simp only [disjoint_union_left, disjoint_union_right] at h
  simp only [finite_union] at hf
  exact ⟨by rw [← key 0 (by simp), W.range_arc_zero, ncard_union_eq h.1.2 hf.1.2 hf.2.1],
    by rw [← key 1 (by simp), W.range_arc_one, ncard_union_eq h.2.1 hf.1.1 hf.2.2]⟩

/-- A wiring of surfaces without distinguished points has no arcs. -/
theorem arcs_eq_zero (W : SurfaceWiring F ∅ ∅ F' ∅ ∅) : W.arcs = 0 := by
  simpa using (ncard_marked W).1.symm

/-- There is no wiring unless the first surface lies in the second. -/
theorem isEmpty_of_not_subset (h : ¬ F ⊆ F') : IsEmpty (SurfaceWiring F Qin Qout F' Qin' Qout') :=
  ⟨fun W => h W.subset⟩

/-- There is no wiring of the unit disc into the disc of radius `3` when the point `1` is the
only distinguished point. -/
theorem isEmpty_unit_one :
    IsEmpty (SurfaceWiring (closedBall (0 : ℂ) 1) ∅ {1} (closedBall (0 : ℂ) 3) ∅ ∅) :=
  ⟨fun W => by
    have h := ncard_marked W
    simp only [ncard_singleton, ncard_empty] at h
    omega⟩

/-- Two inputs of a disc are not joined by an arc: there is no wiring when they are the only
distinguished points. -/
theorem isEmpty_two_inputs :
    IsEmpty (SurfaceWiring (closedBall (8 : ℂ) 7) {⟨3 / 2, 3 * √3 / 2⟩, ⟨3 / 2, -(3 * √3 / 2)⟩} ∅
      (closedBall (0 : ℂ) 16 \ ball 0 (1 / 2)) ∅ ∅) := by
  refine ⟨fun W => ?_⟩
  have h : (⟨3 / 2, 3 * √3 / 2⟩ : ℂ) ∈ range fun i => W.arc i 1 := by
    rw [W.range_arc_one]
    exact Or.inl (Or.inl rfl)
  obtain ⟨i, -⟩ := h
  exact (arc_zero_mem W i).elim id id

/-- There is no wiring when a distinguished point, here the centre of the unit disc, is not on
the boundary. -/
theorem isEmpty_unit_centre :
    IsEmpty (SurfaceWiring (closedBall (0 : ℂ) 1) {0} {1} (closedBall (0 : ℂ) 3) {3} {4}) := by
  refine ⟨fun W => ?_⟩
  have h := W.marked_subset (Or.inl rfl : (0 : ℂ) ∈ _)
  rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_self] at h
  exact zero_ne_one h

/-- There is no wiring of a circle into a disc: a circle is not a surface. -/
theorem isEmpty_circle :
    IsEmpty (SurfaceWiring (sphere (0 : ℂ) 1) ∅ ∅ (closedBall (0 : ℂ) 3) ∅ ∅) :=
  ⟨fun W => W.isPlanarSurface.elim (not_isPlanarSurface_sphere 0 one_pos) fun h => by
    simpa using h.symm.subset (mem_univ (0 : ℂ))⟩

/-- The distinguished points of the smaller surface of a wiring are points of that surface. -/
theorem marked_subset_inner (W : SurfaceWiring F Qin Qout F' Qin' Qout') : Qin ∪ Qout ⊆ F :=
  W.marked_subset.trans (isClosed_surface W.isPlanarSurface).frontier_subset

/-- The distinguished points of the larger surface of a wiring are points of that surface. -/
theorem marked_subset_outer (W : SurfaceWiring F Qin Qout F' Qin' Qout') : Qin' ∪ Qout' ⊆ F' :=
  W.marked_subset'.trans (isClosed_surface W.isPlanarSurface').frontier_subset

/-- A wiring into the plane closes the diagrams in the smaller surface up: the plane has no
distinguished points. -/
theorem marked_plane (W : SurfaceWiring F Qin Qout univ Qin' Qout') : Qin' = ∅ ∧ Qout' = ∅ := by
  have h := W.marked_subset'
  rwa [frontier_univ, subset_empty_iff, union_empty_iff] at h

/-! ### The diagrams that a wiring completes -/

/-- Property. A wiring completes the oriented diagrams in the smaller surface, whose arcs `β` begin
at its inputs and end at its outputs. A strand of the diagram or of the wiring that does not end at
an output of the larger surface goes on, in its direction, as exactly one other strand, and one that
does not begin at an input of the larger surface comes from exactly one. -/
theorem existsUnique_next (W : SurfaceWiring F Qin Qout F' Qin' Qout') {m : ℕ} {β : Fin m → ℝ → ℂ}
    (h0 : range (fun i => β i 0) = Qin) (h1 : range (fun i => β i 1) = Qout)
    (hβ : ∀ i i', ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ), β i s = β i' t → i = i' ∧ s = t)
    (a : Fin m ⊕ Fin W.arcs) :
    (Sum.elim β W.arc a 1 ∈ Qout' ∨ ∃! b, Sum.elim β W.arc b 0 = Sum.elim β W.arc a 1) ∧
      (Sum.elim β W.arc a 0 ∈ Qin' ∨ ∃! b, Sum.elim β W.arc b 1 = Sum.elim β W.arc a 0) := by
  have hW := W.arc_ends_injective
  have key : ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ), s ≠ t →
      (∀ i, β i t ∈ range (fun j => W.arc j s) → ∃! b, Sum.elim β W.arc b s = β i t) ∧
      ∀ j, W.arc j t ∈ range (fun i => β i s) → ∃! b, Sum.elim β W.arc b s = W.arc j t := by
    refine fun s hs t ht hst =>
      ⟨fun i ⟨j, hj⟩ => ⟨.inr j, hj, ?_⟩, fun j ⟨i, hi⟩ => ⟨.inl i, hi, ?_⟩⟩
    · rintro (i' | j') hb
      exacts [absurd (hβ i' i s hs t ht hb).2 hst,
        congrArg _ (hW j' j s hs s hs (Eq.trans hb hj.symm)).1]
    · rintro (i' | j') hb
      exacts [congrArg _ (hβ i' i s hs s hs (Eq.trans hb hi.symm)).1,
        absurd (hW j' j s hs t ht hb).2 hst]
  have k0 := key 0 (by simp) 1 (by simp) zero_ne_one
  have k1 := key 1 (by simp) 0 (by simp) one_ne_zero
  rcases a with i | j
  · exact ⟨Or.inr (k0.1 i (W.range_arc_zero ▸ Or.inl (h1 ▸ mem_range_self i))),
      Or.inr (k1.1 i (W.range_arc_one ▸ Or.inl (h0 ▸ mem_range_self i)))⟩
  · exact ⟨(arc_one_mem W j).symm.imp_right fun h => k0.2 j (by rwa [h0]),
      (arc_zero_mem W j).symm.imp_right fun h => k1.2 j (by rwa [h1])⟩

/-- The arcs of a framed tangle in the thickened surface, seen from above, are the arcs of an
oriented diagram to which `existsUnique_next` applies. -/
theorem surfaceTangle_ends {L : Homfly.FramedCurves} (hL : Homfly.IsSurfaceTangle F Qin Qout L) :
    let β : Fin L.1 → ℝ → ℂ := fun i t => Homfly.shadow ((L.2.2.1 i).1 t)
    range (fun i => β i 0) = Qin ∧ range (fun i => β i 1) = Qout ∧
      ∀ i i', ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ), β i s = β i' t → i = i' ∧ s = t := by
  obtain ⟨-, -, hinj, -, -, -, -, h0, h1, -⟩ := hL
  have hsh : ∀ w, Homfly.shadow (Homfly.onPlane w) = w := fun w => rfl
  have hend : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ),
      Homfly.onPlane (Homfly.shadow ((L.2.2.1 i).1 s)) = (L.2.2.1 i).1 s := by
    rintro i s (rfl | rfl)
    · obtain ⟨w, -, hw⟩ := h0.subset (mem_range_self i)
      exact hw ▸ congrArg _ (hsh w)
    · obtain ⟨w, -, hw⟩ := h1.subset (mem_range_self i)
      exact hw ▸ congrArg _ (hsh w)
  refine ⟨?_, ?_, fun i i' s hs t ht h =>
    hinj i i' s (pair_subset_Icc hs) t (pair_subset_Icc ht) ?_⟩
  · rw [show (fun i => Homfly.shadow ((L.2.2.1 i).1 0)) = Homfly.shadow ∘ fun i => (L.2.2.1 i).1 0
      from rfl, range_comp, h0, image_image]
    simp only [hsh, image_id']
  · rw [show (fun i => Homfly.shadow ((L.2.2.1 i).1 1)) = Homfly.shadow ∘ fun i => (L.2.2.1 i).1 1
      from rfl, range_comp, h1, image_image]
    simp only [hsh, image_id']
  · rw [← hend i s hs, ← hend i' t ht]
    exact congrArg _ h

/-- Non-example. No arc of a wiring joins two inputs of the smaller surface, where strands of the
diagrams in it begin, or two outputs. -/
theorem not_joins (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) :
    ¬ (W.arc i 0 ∈ Qin ∧ W.arc i 1 ∈ Qin) ∧ ¬ (W.arc i 0 ∈ Qout ∧ W.arc i 1 ∈ Qout) := by
  have h := disjoint_marked W
  have h' := W.marked_disjoint
  simp only [disjoint_union_left, disjoint_union_right] at h h'
  constructor
  · rintro ⟨h0, -⟩
    exact (arc_zero_mem W i).elim (disjoint_left.1 h.1.1 h0) (disjoint_left.1 h'.1.1 h0)
  · rintro ⟨-, h1⟩
    exact (arc_one_mem W i).elim (disjoint_right.1 h.1.1 h1) (disjoint_left.1 h'.2.2 h1)

/-! ### The position of the strands of a wiring -/

/-- The arcs of a wiring lie in the larger surface. -/
theorem arc_mem_outer (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arc i t ∈ F' := by
  have hF := (isClosed_surface W.isPlanarSurface).frontier_subset
  have hF' := (isClosed_surface W.isPlanarSurface').frontier_subset
  have hP : Qin ∪ Qout ∪ (Qin' ∪ Qout') ⊆ F' :=
    union_subset (W.marked_subset.trans (hF.trans W.subset)) (W.marked_subset'.trans hF')
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · exact hP (arc_end_mem W i (.inl rfl))
  · rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact hP (arc_end_mem W i (.inr rfl))
    · exact interior_subset (W.arc_mem i t ⟨h0, h1⟩).1

/-- An arc of a wiring meets the boundaries of the two surfaces exactly at its two ends. -/
theorem arc_mem_frontier_iff (W : SurfaceWiring F Qin Qout F' Qin' Qout') (i : Fin W.arcs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : W.arc i t ∈ frontier F ∪ frontier F' ↔ t = 0 ∨ t = 1 := by
  have hP : Qin ∪ Qout ∪ (Qin' ∪ Qout') ⊆ frontier F ∪ frontier F' :=
    union_subset_union W.marked_subset W.marked_subset'
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hm := W.arc_mem i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    rcases h with h | h
    · exact hm.2 ((isClosed_surface W.isPlanarSurface).frontier_subset h)
    · exact h.2 hm.1
  · rintro (rfl | rfl)
    · exact hP (arc_end_mem W i (.inl rfl))
    · exact hP (arc_end_mem W i (.inr rfl))

/-- The closed curves of a wiring do not meet the boundaries of the two surfaces. -/
theorem circle_notMem_frontier (W : SurfaceWiring F Qin Qout F' Qin' Qout') (j : Fin W.circles)
    (t : ℝ) : W.circle j t ∉ frontier F ∪ frontier F' := by
  have hm := W.circle_mem j t
  rintro (h | h)
  · exact hm.2 ((isClosed_surface W.isPlanarSurface).frontier_subset h)
  · exact h.2 hm.1

/-- The points of the diagram of a wiring: the points of its arcs and closed curves. -/
def points (W : SurfaceWiring F Qin Qout F' Qin' Qout') : Set ℂ :=
  (⋃ i, W.arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (W.circle j)

/-- The diagram of a wiring lies in the larger surface and does not meet the interior of the
smaller one. -/
theorem points_subset (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    points W ⊆ F' \ interior F := by
  have hF' := (isClosed_surface W.isPlanarSurface').frontier_subset
  rintro p (hp | hp)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    refine ⟨arc_mem_outer W i ht, fun hint => ?_⟩
    by_cases hf : W.arc i t ∈ frontier F ∪ frontier F'
    · rcases hf with hf | hf
      · exact hf.2 hint
      · exact hf.2 (interior_mono W.subset hint)
    · have hne : ¬ (t = 0 ∨ t = 1) := fun h => hf ((arc_mem_frontier_iff W i ht).2 h)
      rw [not_or] at hne
      exact (W.arc_mem i t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩).2
        (interior_subset hint)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨interior_subset (W.circle_mem j t).1, fun hint =>
      (W.circle_mem j t).2 (interior_subset hint)⟩

/-- The diagram of a wiring meets the boundaries of the two surfaces exactly in their
distinguished points. -/
theorem points_inter_frontier (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    points W ∩ (frontier F ∪ frontier F') = Qin ∪ Qout ∪ (Qin' ∪ Qout') := by
  apply Subset.antisymm
  · rintro p ⟨hp | hp, hf⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact arc_end_mem W i ((arc_mem_frontier_iff W i ht).1 hf)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact absurd hf (circle_notMem_frontier W j t)
  · intro p hp
    refine ⟨?_, union_subset_union W.marked_subset W.marked_subset' hp⟩
    rw [← range_arc_ends W] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, 0, by simp, rfl⟩)
    · exact Or.inl (mem_iUnion.2 ⟨i, 1, by simp, rfl⟩)

/-! ### The crossings of a wiring -/

/-- The strands of the diagram of a wiring: its arcs and its closed curves. -/
def strand (W : SurfaceWiring F Qin Qout F' Qin' Qout') : Fin W.arcs ⊕ Fin W.circles → ℝ → ℂ :=
  Sum.elim W.arc W.circle

/-- The crossings of the diagram of a wiring: the points that its strands meet at two different
parameters. -/
def crossings (W : SurfaceWiring F Qin Qout F' Qin' Qout') : Set ℂ :=
  {p | ∃ a b, ∃ s ∈ strandDomain a, ∃ t ∈ strandDomain b,
    (a, s) ≠ (b, t) ∧ strand W a s = p ∧ strand W b t = p}

/-- Where two strands of a wiring cross, exactly one of them passes over: exactly one parameter
that belongs to `over` gives the point of the crossing. -/
theorem existsUnique_over (W : SurfaceWiring F Qin Qout F' Qin' Qout')
    {a b : Fin W.arcs ⊕ Fin W.circles} {s t : ℝ} (hs : s ∈ strandDomain a)
    (ht : t ∈ strandDomain b) (hne : (a, s) ≠ (b, t))
    (h : Sum.elim W.arc W.circle a s = Sum.elim W.arc W.circle b t) :
    ∃! x : (Fin W.arcs ⊕ Fin W.circles) × ℝ,
      x ∈ W.over ∧ Sum.elim W.arc W.circle x.1 x.2 = Sum.elim W.arc W.circle a s := by
  have key : ∀ a b s t, s ∈ strandDomain a → t ∈ strandDomain b → (a, s) ≠ (b, t) →
      Sum.elim W.arc W.circle a s = Sum.elim W.arc W.circle b t → (a, s) ∈ W.over →
      (b, t) ∉ W.over → ∃! x : (Fin W.arcs ⊕ Fin W.circles) × ℝ,
        x ∈ W.over ∧ Sum.elim W.arc W.circle x.1 x.2 = Sum.elim W.arc W.circle a s := by
    intro a b s t hs ht hne h ha hb
    refine ⟨(a, s), ⟨ha, rfl⟩, fun y hy => ?_⟩
    by_contra hya
    have hyb : y ≠ (b, t) := fun e => hb (e ▸ hy.1)
    exact W.no_triple a b y.1 s hs t ht y.2 (W.over_subset y hy.1).1 hne (Ne.symm hya)
      (Ne.symm hyb) h hy.2.symm
  rcases W.over_xor a b s hs t ht hne h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact key a b s t hs ht hne h ha hb
  · have h' := key b a t s ht hs (Ne.symm hne) h.symm hb ha
    rwa [← h] at h'

/-- At each crossing of a wiring exactly one strand passes over: exactly one of the parameters at
which the strands meet the crossing belongs to `over`. -/
theorem existsUnique_over_of_mem_crossings (W : SurfaceWiring F Qin Qout F' Qin' Qout') {p : ℂ}
    (hp : p ∈ crossings W) :
    ∃! x : (Fin W.arcs ⊕ Fin W.circles) × ℝ, x ∈ W.over ∧ strand W x.1 x.2 = p := by
  obtain ⟨a, b, s, hs, t, ht, hne, rfl, h⟩ := hp
  exact existsUnique_over W hs ht hne h.symm

/-- The parameters in `over` are parameters of crossings. -/
theorem strand_mem_crossings (W : SurfaceWiring F Qin Qout F' Qin' Qout')
    {x : (Fin W.arcs ⊕ Fin W.circles) × ℝ} (hx : x ∈ W.over) :
    strand W x.1 x.2 ∈ crossings W := by
  obtain ⟨h1, b, t, ht, hne, h⟩ := W.over_subset x hx
  exact ⟨x.1, b, x.2, h1, t, ht, hne, rfl, h.symm⟩

/-- In a wiring without crossings no strand passes over another. -/
theorem over_eq_empty (W : SurfaceWiring F Qin Qout F' Qin' Qout') (h : crossings W = ∅) :
    W.over = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have h' := strand_mem_crossings W hx
  rwa [h] at h'

/-- A strand of a wiring meets the boundaries of the two surfaces only at the ends of the arcs. -/
theorem exists_end_of_mem_frontier (W : SurfaceWiring F Qin Qout F' Qin' Qout')
    {a : Fin W.arcs ⊕ Fin W.circles} {s : ℝ} (hs : s ∈ strandDomain a)
    (h : strand W a s ∈ frontier F ∪ frontier F') :
    ∃ i, a = Sum.inl i ∧ s ∈ ({0, 1} : Set ℝ) := by
  rcases a with i | j
  · exact ⟨i, rfl, (arc_mem_frontier_iff W i hs).1 h⟩
  · exact absurd h (circle_notMem_frontier W j s)

/-- The crossings of a wiring do not lie on the boundaries of the two surfaces. -/
theorem crossings_disjoint_frontier (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    Disjoint (crossings W) (frontier F ∪ frontier F') := by
  rw [Set.disjoint_left]
  rintro p ⟨a, b, s, hs, t, ht, hne, rfl, h⟩ hf
  obtain ⟨i, rfl, hs'⟩ := exists_end_of_mem_frontier W hs hf
  obtain ⟨i', rfl, ht'⟩ := exists_end_of_mem_frontier W ht (by rw [h]; exact hf)
  obtain ⟨e1, e2⟩ := W.arc_ends_injective i i' s hs' t ht' h.symm
  exact hne (by rw [e1, e2])

/-- No distinguished point is a crossing of a wiring. -/
theorem crossings_disjoint_marked (W : SurfaceWiring F Qin Qout F' Qin' Qout') :
    Disjoint (crossings W) (Qin ∪ Qout ∪ (Qin' ∪ Qout')) :=
  (crossings_disjoint_frontier W).mono_right (union_subset_union W.marked_subset W.marked_subset')

/-- Different strands of a wiring are different curves: no strand is repeated. -/
theorem strand_ne (W : SurfaceWiring F Qin Qout F' Qin' Qout') {a b : Fin W.arcs ⊕ Fin W.circles}
    (hab : a ≠ b) : strand W a ≠ strand W b := by
  intro h
  have h0 : ∀ d : Fin W.arcs ⊕ Fin W.circles, (0 : ℝ) ∈ strandDomain d := by
    rintro (i | j)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_lt_one⟩
  have hli := W.transverse a b 0 (h0 a) 0 (h0 b) (fun e => hab (Prod.ext_iff.1 e).1)
    (congrFun h 0)
  have he : ![deriv (strand W a) 0, deriv (strand W b) 0] 0 =
      ![deriv (strand W a) 0, deriv (strand W b) 0] 1 := by
    show deriv (strand W a) 0 = deriv (strand W b) 0
    rw [h]
  exact zero_ne_one (hli.injective he)

/-! ### Examples -/

/-- The wiring without strands of a surface without distinguished points into a surface that
contains it, for example of a disc into the plane; the two surfaces may be equal. -/
noncomputable def emptyWiring (hF : IsPlanarSurface F ∨ F = univ)
    (hF' : IsPlanarSurface F' ∨ F' = univ) (h : F ⊆ F') : SurfaceWiring F ∅ ∅ F' ∅ ∅ where
  isPlanarSurface := hF
  isPlanarSurface' := hF'
  subset := h
  marked_subset := by simp
  marked_subset' := by simp
  marked_disjoint := by simp
  arcs := 0
  circles := 0
  arc := fun i => i.elim0
  circle := fun j => j.elim0
  over := ∅
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun j => j.elim0
  arc_mem := fun i => i.elim0
  circle_mem := fun j => j.elim0
  range_arc_zero := by simp
  range_arc_one := by simp
  arc_ends_injective := fun i => i.elim0
  transverse := fun a => isEmptyElim a
  no_triple := fun a => isEmptyElim a
  over_xor := fun a => isEmptyElim a
  over_subset := fun x hx => absurd hx (notMem_empty x)

/-- The radial arcs between the circles of radii `r` and `r'` over the points `1` and `i` run
outwards, those over `-1` and `-i` inwards. -/
noncomputable def ray (r r' : ℝ) (k : Fin 4) (t : ℝ) : ℂ :=
  spoke r r' k (if k < 2 then t else 1 - t)

/-- The parameters of the radial arcs that run inwards are reversed. -/
theorem rayTime_mem {k : Fin 4} {t : ℝ} :
    (t ∈ Icc (0 : ℝ) 1 → (if k < 2 then t else 1 - t) ∈ Icc (0 : ℝ) 1) ∧
      (t ∈ Ioo (0 : ℝ) 1 → (if k < 2 then t else 1 - t) ∈ Ioo (0 : ℝ) 1) := by
  split_ifs
  · exact ⟨id, id⟩
  · exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩

/-- The radial arcs are smooth immersions. -/
theorem ray_spec {r r' : ℝ} (hrr' : r < r') (k : Fin 4) :
    ContDiff ℝ ∞ (ray r r' k) ∧ ∀ t, deriv (ray r r' k) t ≠ 0 := by
  by_cases hk : k < 2
  · have h : ray r r' k = spoke r r' k := funext fun t => by rw [ray, if_pos hk]
    exact h ▸ ⟨contDiff_spoke r r' k, deriv_spoke_ne_zero hrr' k⟩
  · have h : ray r r' k = fun t => spoke r r' k (1 - t) := funext fun t => by rw [ray, if_neg hk]
    refine h ▸ ⟨(contDiff_spoke r r' k).comp (contDiff_const.sub contDiff_id), fun t => ?_⟩
    rw [deriv_comp_const_sub, neg_ne_zero]
    exact deriv_spoke_ne_zero hrr' k _

/-- The radial arcs are embedded and do not meet. -/
theorem ray_injective {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') {k k' : Fin 4} {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : ray r r' k t = ray r r' k' t') :
    k = k' ∧ t = t' := by
  obtain ⟨rfl, h'⟩ := spoke_injective hr hrr' (rayTime_mem.1 ht) (rayTime_mem.1 ht') h
  split_ifs at h'
  exacts [⟨rfl, h'⟩, ⟨rfl, sub_right_injective h'⟩]

/-- The four radial arcs between the circles of radii `r` and `r'` do not meet. -/
theorem ray_no_crossing {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') {a b : Fin 4 ⊕ Fin 0}
    {s t : ℝ} (hs : s ∈ strandDomain a) (ht : t ∈ strandDomain b)
    (h : Sum.elim (ray r r') (fun j : Fin 0 => j.elim0) a s =
      Sum.elim (ray r r') (fun j : Fin 0 => j.elim0) b t) : (a, s) = (b, t) := by
  rcases a with k | j
  · rcases b with k' | j'
    · obtain ⟨e1, e2⟩ := ray_injective hr hrr' hs ht h
      rw [e1, e2]
    · exact j'.elim0
  · exact j.elim0

/-- Four radial arcs wire the disc of radius `r` about the origin, with two inputs and two outputs,
into the concentric disc of radius `r'`: the distinguished points are the four points of each
boundary circle on the real and the imaginary axis, the arcs are the radial segments that join them,
and each arc joins an output to an output or an input to an input. -/
noncomputable def radial {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    SurfaceWiring (closedBall (0 : ℂ) r) {-(r : ℂ), -(r * Complex.I)} {(r : ℂ), r * Complex.I}
      (closedBall (0 : ℂ) r') {-(r' : ℂ), -(r' * Complex.I)} {(r' : ℂ), r' * Complex.I} where
  isPlanarSurface := .inl (isPlanarSurface_closedBall 0 hr)
  isPlanarSurface' := .inl (isPlanarSurface_closedBall 0 (hr.trans hrr'))
  subset := closedBall_subset_closedBall hrr'.le
  marked_subset := by
    rw [frontier_closedBall _ hr.ne']
    rintro p ((rfl | rfl) | (rfl | rfl)) <;> simp [abs_of_pos hr]
  marked_subset' := by
    rw [frontier_closedBall _ (hr.trans hrr').ne']
    rintro p ((rfl | rfl) | (rfl | rfl)) <;> simp [abs_of_pos (hr.trans hrr')]
  marked_disjoint := by
    have h : ∀ r : ℝ, 0 < r →
        ∀ p ∈ ({-(r : ℂ), -(r * Complex.I)} : Set ℂ) ∪ {(r : ℂ), r * Complex.I}, ‖p‖ = r := by
      rintro r hr p ((rfl | rfl) | (rfl | rfl)) <;> simp [abs_of_pos hr]
    exact disjoint_left.2 fun p hp hp' =>
      hrr'.ne ((h r hr p hp).symm.trans (h r' (hr.trans hrr') p hp'))
  arcs := 4
  circles := 0
  arc := ray r r'
  circle := fun j => j.elim0
  over := ∅
  arc_contDiff := fun k => (ray_spec hrr' k).1
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun k t _ => (ray_spec hrr' k).2 t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_mem := fun k t ht => by
    rw [interior_closedBall _ (hr.trans hrr').ne']
    exact spoke_mem_shell hr hrr' k (rayTime_mem.2 ht)
  circle_mem := fun j => j.elim0
  range_arc_zero := by
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [ray, spoke_zero, spoke_one]
    · rintro ((rfl | rfl) | (rfl | rfl))
      exacts [⟨0, by simp [ray, spoke_zero]⟩, ⟨1, by simp [ray, spoke_zero]⟩,
        ⟨2, by simp [ray, spoke_one]⟩, ⟨3, by simp [ray, spoke_one]⟩]
  range_arc_one := by
    ext p
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [ray, spoke_zero, spoke_one]
    · rintro ((rfl | rfl) | (rfl | rfl))
      exacts [⟨2, by simp [ray, spoke_zero]⟩, ⟨3, by simp [ray, spoke_zero]⟩,
        ⟨0, by simp [ray, spoke_one]⟩, ⟨1, by simp [ray, spoke_one]⟩]
  arc_ends_injective := fun k k' s hs t ht h =>
    ray_injective hr hrr' (pair_subset_Icc hs) (pair_subset_Icc ht) h
  transverse := fun a b s hs t ht hne h => absurd (ray_no_crossing hr hrr' hs ht h) hne
  no_triple := fun a b d s hs t ht u hu hne _ _ h =>
    absurd (ray_no_crossing hr hrr' hs ht h) hne
  over_xor := fun a b s hs t ht hne h => absurd (ray_no_crossing hr hrr' hs ht h) hne
  over_subset := fun x hx => absurd hx (notMem_empty x)

/-- The four radial arcs have no crossings. -/
theorem crossings_radial {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    crossings (radial hr hrr') = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨a, b, s, hs, t, ht, hne, h1, h2⟩
  exact hne (ray_no_crossing hr hrr' hs ht (h1.trans h2.symm))

/-- The points of the diagram of the four radial arcs: the points `ρ i ^ k` with `r ≤ ρ ≤ r'`,
the part between the two boundary circles of the real and the imaginary axis. -/
theorem points_radial {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    points (radial hr hrr') =
      {z : ℂ | ∃ k : Fin 4, ∃ ρ ∈ Icc r r', z = (ρ : ℂ) * Complex.I ^ (k : ℕ)} := by
  have hd := sub_pos.2 hrr'
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨(k : Fin 4), t, ht, rfl⟩ := mem_iUnion.1 hz
      have ht' := (rayTime_mem (k := k)).1 ht
      exact ⟨k, r + (if k < 2 then t else 1 - t) * (r' - r), ⟨by nlinarith [ht'.1],
        by nlinarith [ht'.2]⟩, rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hz
      exact j.elim0
  · rintro ⟨k, ρ, hρ, rfl⟩
    have ht : (ρ - r) / (r' - r) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hρ.1]) hd.le, (div_le_one hd).2 (by linarith [hρ.2])⟩
    refine Or.inl (mem_iUnion.2 ⟨k, if k < 2 then (ρ - r) / (r' - r) else 1 - (ρ - r) / (r' - r),
      rayTime_mem.1 ht, ?_⟩)
    have h : (if k < 2 then if k < 2 then (ρ - r) / (r' - r) else 1 - (ρ - r) / (r' - r)
        else 1 - if k < 2 then (ρ - r) / (r' - r) else 1 - (ρ - r) / (r' - r)) =
          (ρ - r) / (r' - r) := by
      split_ifs <;> ring
    show axisArc r (r' - r) _ * Complex.I ^ (k : ℕ) = _
    rw [h, axisArc, div_mul_cancel₀ _ hd.ne', add_sub_cancel]

/-- An arc crossed by a closed curve wires the unit disc into the disc of radius `3`: the arc is
the segment of the real axis from the output `1` to the output `3`, and the closed curve is the
circle of radius `2` about the origin, which crosses the arc at the point `2`. The closed curve
passes over the arc when `u` is true and under it otherwise. -/
noncomputable def ringed (u : Bool) :
    SurfaceWiring (closedBall (0 : ℂ) 1) ∅ {1} (closedBall (0 : ℂ) 3) ∅ {3} where
  isPlanarSurface := .inl (isPlanarSurface_closedBall 0 one_pos)
  isPlanarSurface' := .inl (isPlanarSurface_closedBall 0 three_pos)
  subset := closedBall_subset_closedBall (by norm_num)
  marked_subset := by
    rw [empty_union, frontier_closedBall _ one_ne_zero, singleton_subset_iff, mem_sphere,
      dist_zero_right, norm_one]
  marked_subset' := by
    rw [empty_union, frontier_closedBall _ three_ne_zero, singleton_subset_iff, mem_sphere,
      dist_zero_right]
    norm_num
  marked_disjoint := by norm_num
  arcs := 1
  circles := 1
  arc := fun _ => axisArc 1 2
  circle := fun _ => roundCircle 0 2
  over := if u then {(Sum.inr 0, 0)} else {(Sum.inl 0, 1 / 2)}
  arc_contDiff := fun _ => contDiff_axisArc 1 2
  circle_contDiff := fun _ => contDiff_roundCircle 0 2
  circle_periodic := fun _ => roundCircle_periodic 0 2
  arc_deriv_ne_zero := fun _ t _ => deriv_axisArc_ne_zero 1 two_ne_zero t
  circle_deriv_ne_zero := fun _ t => deriv_roundCircle_ne_zero 0 two_ne_zero t
  arc_mem := fun _ t ht => by
    rw [interior_closedBall _ three_ne_zero, mem_sdiff, mem_ball, mem_closedBall,
      dist_zero_right, norm_axisArc, not_le, abs_of_pos (by linarith [ht.1])]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  circle_mem := fun _ t => by
    rw [interior_closedBall _ three_ne_zero, mem_sdiff, mem_ball, mem_closedBall,
      dist_roundCircle]
    norm_num
  range_arc_zero := by
    rw [range_const, axisArc_zero]
    norm_num
  range_arc_one := by
    rw [range_const, axisArc_one]
    norm_num
  arc_ends_injective := fun i i' s _ t _ h =>
    ⟨Subsingleton.elim i i', axisArc_injective 1 two_ne_zero h⟩
  transverse := fun a b s hs t ht hne h => ringStrand_transverse hs ht hne h
  no_triple := fun a b d s hs t ht u hu hab had hbd h =>
    ringStrand_no_triple hs ht hu hab had hbd h
  over_xor := fun a b s hs t ht hne h => by
    rcases ringStrand_eq_iff hs ht hne h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      cases u <;> simp [Xor]
  over_subset := fun x hx => by
    cases u
    · rw [if_neg (by simp), mem_singleton_iff] at hx
      subst hx
      exact ⟨⟨by norm_num, by norm_num⟩, Sum.inr 0, 0, ⟨le_rfl, one_pos⟩, by simp,
        ringStrand_inr_zero.symm⟩
    · rw [if_pos rfl, mem_singleton_iff] at hx
      subst hx
      exact ⟨⟨le_rfl, one_pos⟩, Sum.inl 0, 1 / 2, ⟨by norm_num, by norm_num⟩, by simp,
        ringStrand_inr_zero⟩

/-- The arc and the closed curve cross exactly once, at the point `2`. -/
theorem crossings_ringed (u : Bool) : crossings (ringed u) = {2} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨a, b, s, hs, t, ht, hne, rfl, h2⟩
    rcases ringStrand_eq_iff hs ht hne h2.symm with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · show axisArc 1 2 (1 / 2) = 2
      rw [axisArc]
      norm_num
    · show roundCircle 0 2 0 = 2
      rw [roundCircle_zero]
      norm_num
  · rintro rfl
    refine ⟨Sum.inl (0 : Fin 1), Sum.inr (0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 0,
      ⟨le_rfl, one_pos⟩, fun e => Sum.inl_ne_inr (Prod.ext_iff.1 e).1, ?_, ?_⟩
    · show axisArc 1 2 (1 / 2) = 2
      rw [axisArc]
      norm_num
    · show roundCircle 0 2 0 = 2
      rw [roundCircle_zero]
      norm_num

/-- When `u` is true the closed curve passes over the arc. -/
theorem mem_over_ringed_true :
    ((Sum.inr (0 : Fin 1), 0) : (Fin 1 ⊕ Fin 1) × ℝ) ∈ (ringed true).over :=
  mem_singleton _

/-- When `u` is false the arc passes over the closed curve. -/
theorem mem_over_ringed_false :
    ((Sum.inl (0 : Fin 1), 1 / 2) : (Fin 1 ⊕ Fin 1) × ℝ) ∈ (ringed false).over :=
  mem_singleton _

/-- The two choices of the strand that passes over give different wirings. -/
theorem over_ringed_ne : (ringed true).over ≠ (ringed false).over := by
  intro h
  have h1 : ((Sum.inr (0 : Fin 1), 0) : (Fin 1 ⊕ Fin 1) × ℝ) ∈ (ringed false).over := by
    rw [← h]
    exact mem_over_ringed_true
  have h2 : ((Sum.inr (0 : Fin 1), 0) : (Fin 1 ⊕ Fin 1) × ℝ) = (Sum.inl (0 : Fin 1), 1 / 2) := h1
  exact Sum.inr_ne_inl (Prod.ext_iff.1 h2).1

/-- A diagram that consists of one embedded arc has no crossings. -/
theorem arc_no_crossing {f : ℝ → ℂ} (hf : InjOn f (Icc (0 : ℝ) 1)) {a b : Fin 1 ⊕ Fin 0}
    {s t : ℝ} (hs : s ∈ strandDomain a) (ht : t ∈ strandDomain b)
    (h : Sum.elim (fun _ : Fin 1 => f) (fun j : Fin 0 => j.elim0) a s =
      Sum.elim (fun _ : Fin 1 => f) (fun j : Fin 0 => j.elim0) b t) : (a, s) = (b, t) := by
  rcases a with k | j
  · rcases b with k' | j'
    · rw [hf hs ht h, Subsingleton.elim k k']
    · exact j'.elim0
  · exact j.elim0

/-- An arc over a disc wires the unit disc, without distinguished points, into the disc of radius
`3` with the input `-3` and the output `3`: half of an ellipse, from `-3` over the point `2 i`
to `3`. Both ends of the arc lie on the boundary of the larger disc. -/
noncomputable def capWiring :
    SurfaceWiring (closedBall (0 : ℂ) 1) ∅ ∅ (closedBall (0 : ℂ) 3) {-3} {3} where
  isPlanarSurface := .inl (isPlanarSurface_closedBall 0 one_pos)
  isPlanarSurface' := .inl (isPlanarSurface_closedBall 0 three_pos)
  subset := closedBall_subset_closedBall (by norm_num)
  marked_subset := by simp
  marked_subset' := by
    rw [frontier_closedBall _ three_ne_zero]
    rintro p (rfl | rfl) <;> simp
  marked_disjoint := by simp
  arcs := 1
  circles := 0
  arc := fun _ => capArc
  circle := fun j => j.elim0
  over := ∅
  arc_contDiff := fun _ => contDiff_capArc
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_capArc_ne_zero t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_mem := fun _ t ht => by
    rw [interior_closedBall _ three_ne_zero]
    exact capArc_mem_shell ht
  circle_mem := fun j => j.elim0
  range_arc_zero := by rw [range_const, capArc_zero, empty_union]
  range_arc_one := by rw [range_const, capArc_one, empty_union]
  arc_ends_injective := fun i i' s hs t ht h =>
    ⟨Subsingleton.elim i i', capArc_injOn (pair_subset_Icc hs) (pair_subset_Icc ht) h⟩
  transverse := fun a b s hs t ht hne h => absurd (arc_no_crossing capArc_injOn hs ht h) hne
  no_triple := fun a b d s hs t ht u hu hne _ _ h =>
    absurd (arc_no_crossing capArc_injOn hs ht h) hne
  over_xor := fun a b s hs t ht hne h => absurd (arc_no_crossing capArc_injOn hs ht h) hne
  over_subset := fun x hx => absurd hx (notMem_empty x)

/-- There is a wiring of the unit disc into the disc of radius `3` whose only arc has both its ends
on the boundary of the larger disc. -/
theorem nonempty_cap :
    Nonempty (SurfaceWiring (closedBall (0 : ℂ) 1) ∅ ∅ (closedBall (0 : ℂ) 3) {-3} {3}) :=
  ⟨capWiring⟩

/-- The closure of one strand: a wiring of the disc of radius `7` about the point `8`, with one
output and one input, into a surface `F'` without distinguished points that contains the annulus
between the circles of radii `1 / 2` and `16` about the origin. The arc joins the output `3 / 2 + (3
√3 / 2) i` of the disc to the input `3 / 2 - (3 √3 / 2) i` the long way round the origin: it runs
along the circle of radius `3` about the origin, through the point `-3`. -/
noncomputable def closureWiring (hF' : IsPlanarSurface F' ∨ F' = univ)
    (h : closedBall (0 : ℂ) 16 \ ball 0 (1 / 2) ⊆ F') :
    SurfaceWiring (closedBall (8 : ℂ) 7) {⟨3 / 2, -(3 * √3 / 2)⟩} {⟨3 / 2, 3 * √3 / 2⟩} F' ∅ ∅ where
  isPlanarSurface := .inl (isPlanarSurface_closedBall 8 (by norm_num))
  isPlanarSurface' := hF'
  subset := fun z hz => by
    rw [mem_closedBall] at hz
    have h8 : dist (8 : ℂ) 0 = 8 := by
      rw [dist_zero_right]
      norm_num
    refine h ⟨?_, ?_⟩
    · rw [mem_closedBall]
      linarith [dist_triangle z 8 0]
    · rw [mem_ball, not_lt]
      linarith [dist_triangle (8 : ℂ) z 0, dist_comm z (8 : ℂ)]
  marked_subset := by
    rw [frontier_closedBall _ (by norm_num : (7 : ℝ) ≠ 0), ← closureArc_zero, ← closureArc_one]
    rintro p (rfl | rfl)
    · exact dist_closureArc_one
    · exact dist_closureArc_zero
  marked_subset' := by simp
  marked_disjoint := by simp
  arcs := 1
  circles := 0
  arc := fun _ => closureArc
  circle := fun j => j.elim0
  over := ∅
  arc_contDiff := fun _ => contDiff_closureArc
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => deriv_closureArc_ne_zero t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_mem := fun _ t ht => by
    refine ⟨interior_mono h ?_, by rw [mem_closedBall, not_le]; exact lt_dist_closureArc ht⟩
    rw [interior_annulus (by norm_num) (by norm_num), mem_sdiff, mem_ball, mem_closedBall,
      dist_zero_right, norm_closureArc]
    norm_num
  circle_mem := fun j => j.elim0
  range_arc_zero := by rw [range_const, closureArc_zero, union_empty]
  range_arc_one := by rw [range_const, closureArc_one, union_empty]
  arc_ends_injective := fun i i' s hs t ht h =>
    ⟨Subsingleton.elim i i', closureArc_injOn (pair_subset_Icc hs) (pair_subset_Icc ht) h⟩
  transverse := fun a b s hs t ht hne h => absurd (arc_no_crossing closureArc_injOn hs ht h) hne
  no_triple := fun a b d s hs t ht u hu hne _ _ h =>
    absurd (arc_no_crossing closureArc_injOn hs ht h) hne
  over_xor := fun a b s hs t ht hne h => absurd (arc_no_crossing closureArc_injOn hs ht h) hne
  over_subset := fun x hx => absurd hx (notMem_empty x)

/-- A disc with an input and an output can be wired into an annulus, by an arc that goes around the
hole of the annulus and has both its ends on the boundary of the disc. -/
theorem nonempty_closure :
    Nonempty (SurfaceWiring (closedBall (8 : ℂ) 7) {⟨3 / 2, -(3 * √3 / 2)⟩} {⟨3 / 2, 3 * √3 / 2⟩}
      (closedBall (0 : ℂ) 16 \ ball 0 (1 / 2)) ∅ ∅) :=
  ⟨closureWiring (.inl (isPlanarSurface_annulus (by norm_num) (by norm_num))) subset_rfl⟩

/-- A disc with an input and an output can be wired into the plane. -/
theorem nonempty_plane :
    Nonempty (SurfaceWiring (closedBall (8 : ℂ) 7) {⟨3 / 2, -(3 * √3 / 2)⟩} {⟨3 / 2, 3 * √3 / 2⟩}
      univ ∅ ∅) :=
  ⟨closureWiring (.inr rfl) (subset_univ _)⟩

/-- The arc of the closure wiring lies on the circle of radius `3` about the origin. -/
theorem points_closureWiring_subset (hF' : IsPlanarSurface F' ∨ F' = univ)
    (h : closedBall (0 : ℂ) 16 \ ball 0 (1 / 2) ⊆ F') :
    points (closureWiring hF' h) ⊆ sphere (0 : ℂ) 3 := by
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    rw [mem_sphere, dist_zero_right]
    exact norm_closureArc t
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- The arc of the closure wiring passes through the point `-3`, on the far side of the hole of
the annulus, while the disc lies to the right of the hole, in the half plane of the points of real
part at least `1`. -/
theorem neg_three_mem_points_closureWiring (hF' : IsPlanarSurface F' ∨ F' = univ)
    (h : closedBall (0 : ℂ) 16 \ ball 0 (1 / 2) ⊆ F') :
    (-3 : ℂ) ∈ points (closureWiring hF' h) ∧ closedBall (8 : ℂ) 7 ⊆ {z : ℂ | 1 ≤ z.re} := by
  refine ⟨Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩,
    closureArc_half⟩), fun z hz => ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hz
  have h := (Complex.abs_re_le_norm (z - 8)).trans hz
  rw [Complex.sub_re, abs_le] at h
  have h8 : (8 : ℂ).re = 8 := rfl
  show 1 ≤ z.re
  linarith [h.1]

/-! ### Wirings into the plane -/

/-- A wiring into a surface without distinguished points is a wiring into the whole plane. -/
noncomputable def toPlane {F Qin Qout F' : Set ℂ} (W : SurfaceWiring F Qin Qout F' ∅ ∅) :
    SurfaceWiring F Qin Qout univ ∅ ∅ :=
  { W with
    isPlanarSurface' := .inr rfl
    subset := subset_univ F
    marked_subset' := by simp
    arc_mem := fun i t ht => ⟨by simp, (W.arc_mem i t ht).2⟩
    circle_mem := fun j t => ⟨by simp, (W.circle_mem j t).2⟩ }

/-- The plane has no boundary, so it has no distinguished points. -/
theorem isEmpty_marked_plane {F Qin Qout Qin' Qout' : Set ℂ} (h : (Qin' ∪ Qout').Nonempty) :
    IsEmpty (SurfaceWiring F Qin Qout univ Qin' Qout') :=
  ⟨fun W => h.ne_empty (subset_empty_iff.1 (W.marked_subset'.trans frontier_univ.subset))⟩

end Knot.SurfaceWiringSanity

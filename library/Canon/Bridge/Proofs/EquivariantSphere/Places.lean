/-
The places of a placed pattern in the polyhedron.
-/
import Canon.Bridge.Proofs.EquivariantSphere.BadPattern
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone

/-!
# Places as points of the edges

The place `t` on an edge is the point of that edge with barycentric coordinates `1 - t` and `t`.
Different points of a placed pattern have different places, each inside its edge.

## Main results

* `EquivariantSphere.location_mem_cell`, `EquivariantSphere.eq_location`: the chart of an edge.
* `EquivariantSphere.injOn_place`: places tell the points of a placed pattern apart.
-/

open Set

noncomputable section

namespace EquivariantSphere

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {e : Finset V} {x : Finset V × ℤ} {w : V → ℝ}

/-- An edge is listed from the lesser to the greater end. -/
theorem exists_lt_of_card_two (he : e.card = 2) : ∃ a b, a < b ∧ e = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he
  rcases hab.lt_or_gt with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, Finset.pair_comm _ _⟩

/-- A place in the unit interval gives a point of the edge. -/
theorem location_mem_cell (he : e.card = 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    location e t ∈ cell e := by
  refine ⟨fun v hv => location_of_notMem t hv, fun v => ?_, ?_⟩
  · unfold location
    split_ifs <;> linarith [ht.1, ht.2]
  · obtain ⟨a, b, hab, rfl⟩ := exists_lt_of_card_two he
    rw [Finset.sum_pair hab.ne, location_add_location hab.ne]

/-- A point of an edge is the place of its coordinate at the greater end. -/
theorem eq_location {a b : V} (hab : a < b) (hw : w ∈ cell ({a, b} : Finset V)) :
    w = location {a, b} (w b) := by
  have hs := hw.2.2
  rw [Finset.sum_pair hab.ne] at hs
  funext v
  by_cases hv : v ∈ ({a, b} : Finset V)
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · rw [location_lower hab]
      linarith
    · rw [Finset.mem_singleton] at hv
      rw [hv, location_upper hab]
  · rw [location_of_notMem _ hv, hw.1 v hv]

/-- The place of a point lies on its edge. -/
theorem place_mem_cell (hu : IsPlacing P u) (hx : x ∈ P.pts) : place u x ∈ cell x.1 :=
  location_mem_cell (P.card_fst hx) ⟨(hu.pos x hx).le, (hu.lt_one x hx).le⟩

/-- The place of a point has positive coordinates exactly at the ends of its edge. -/
theorem place_eq_zero_iff (hu : IsPlacing P u) (hx : x ∈ P.pts) {v : V} :
    place u x v = 0 ↔ v ∉ x.1 := by
  refine ⟨fun h hv => ?_, fun h => location_of_notMem _ h⟩
  simp only [place, location, if_pos hv] at h
  split_ifs at h <;> linarith [hu.pos x hx, hu.lt_one x hx]

/-- An edge whose cell has the place of a point contains its edge. -/
theorem subset_of_place_mem_cell (hu : IsPlacing P u) (hx : x ∈ P.pts) {F : Finset V}
    (h : place u x ∈ cell F) : x.1 ⊆ F := fun v hv => by
  by_contra hF
  exact (place_eq_zero_iff hu hx).1 (h.1 v hF) hv

/-- The place of a point on a larger simplex is on its rim. -/
theorem place_mem_rim (hu : IsPlacing P u) (hx : x ∈ P.pts) {F : Finset V} (h : x.1 ⊆ F)
    (hF : 2 < F.card) : place u x ∈ rim F := by
  obtain ⟨v, hv, hvx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show x.1.card < F.card by rw [P.card_fst hx]; exact hF)
  exact ⟨cell_mono h (place_mem_cell hu hx), v, hv, (place_eq_zero_iff hu hx).2 hvx⟩

/-- Different points of a placed pattern have different places. -/
theorem injOn_place (hu : IsPlacing P u) : InjOn (place u) P.pts := by
  intro x hx z hz h
  have he : x.1 = z.1 := Finset.eq_of_subset_of_card_le
    (subset_of_place_mem_cell hu hx (h ▸ place_mem_cell hu hz))
    (by rw [P.card_fst hx, P.card_fst hz])
  refine hu.eq_of_eq hx hz he ?_
  obtain ⟨a, b, hab, hab'⟩ := exists_lt_of_card_two (P.card_fst hx)
  have := congrFun h b
  rwa [place, place, ← he, hab', location_upper hab, location_upper hab] at this

end EquivariantSphere

end

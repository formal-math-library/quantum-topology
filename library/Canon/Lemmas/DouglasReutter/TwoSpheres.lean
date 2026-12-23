/-
Two boundaries of 5-simplices glued along a tetrahedron, as an oriented triangulation.
-/
import Canon.Triangulation.Simplex
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two 4-spheres glued along a tetrahedron

The boundaries of the 5-simplices on the vertices `0, 1, 2, 3, 4, 5` and `0, 1, 2, 3, 6, 7`
share exactly the simplices of the tetrahedron `0123`.  With the signs `(-1) ^ ∑ v`, the sum
over the vertices of a 4-simplex, the 4-simplices form a cycle, and four of them lie on `0123`:
an oriented triangulation that is no pseudomanifold.

* `DouglasReutter.TwoSpheres.triangulation`, `DouglasReutter.TwoSpheres.orientation`.
* `DouglasReutter.TwoSpheres.not_natCard_cofaces_le_two`: a tetrahedron lies on more than two
  4-simplices.
-/

namespace DouglasReutter.TwoSpheres

/-- The six vertices of each of the two 5-simplices. -/
def vertices : Fin 2 → Finset (Fin 8) := ![{0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 6, 7}]

/-- The complex of the two boundaries. -/
def complex : AbstractSimplicialComplex (Fin 8) where
  faces := {s | s.Nonempty ∧ ∃ a, s ⊆ vertices a ∧ s.card ≤ 5}
  isRelLowerSet_faces := fun s hs => by
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    obtain ⟨a, ha, hc⟩ := hs.2
    exact ⟨a, hts.trans ha, (Finset.card_le_card hts).trans hc⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    revert v
    decide

/-- The triangulation of the realization of the complex. -/
noncomputable abbrev triangulation : TriangulationB complex.stdRealization :=
  TriangulationB.ofHomeomorph complex (Homeomorph.refl _)

/-- The twelve 4-simplices. -/
def facets : Finset (Finset (Fin 8)) :=
  (vertices 0).powersetCard 5 ∪ (vertices 1).powersetCard 5

/-- A 4-simplex of the complex is one of the twelve facets. -/
theorem mem_facets_iff {s : Finset (Fin 8)} :
    s ∈ facets ↔ s ∈ complex.faces ∧ s.card = 4 + 1 := by
  simp only [facets, Finset.mem_union, Finset.mem_powersetCard]
  constructor
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
    · exact ⟨⟨Finset.card_pos.1 (by omega), 0, h, hc.le⟩, hc⟩
    · exact ⟨⟨Finset.card_pos.1 (by omega), 1, h, hc.le⟩, hc⟩
  · rintro ⟨⟨-, a, h, -⟩, hc⟩
    fin_cases a
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨h, hc⟩

/-- The sign of a 4-simplex: the parity of the sum of its vertices. -/
def sign (s : Finset (Fin 8)) : ℤˣ := (-1) ^ (∑ v ∈ s, (v : ℕ))

/-- The incidence of a simplex with a face, written over the vertices of the simplex. -/
def incidence (s t : Finset (Fin 8)) : ℤ :=
  ∑ v ∈ s, if s.erase v = t then (-1) ^ (s.filter (· < v)).card * (sign s : ℤ) else 0

set_option maxRecDepth 10000 in
/-- The signed facets cancel on every set of vertices. -/
theorem sum_incidence_eq_zero : ∀ t : Finset (Fin 8), ∑ s ∈ facets, incidence s t = 0 := by
  decide +kernel

/-- The position of a vertex of a simplex counts the vertices below it. -/
theorem card_filter_lt_vertex (s : triangulation.Simplex 4) (i : Fin 5) :
    (s.1.filter (· < s.vertex i)).card = i := by
  have h : s.1.filter (· < s.vertex i) = (Finset.Iio i).map s.vertex.toEmbedding := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hv, hlt⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ((Finset.map_orderEmbOfFin_univ s.1 s.2.2).symm ▸ hv)
      exact ⟨j, s.vertex.lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, s.vertex.lt_iff_lt.2 hj⟩
  rw [h, Finset.card_map, Fin.card_Iio]

/-- The orientation of the two spheres. -/
noncomputable def orientation : triangulation.Orientation 4 where
  sign s := sign s.1
  boundary_eq_zero t _ := by
    have hinner : ∀ s : triangulation.Simplex 4,
        (∑ i : Fin (4 + 1), if s.1.erase (s.vertex i) = t then
          (-1 : ℤ) ^ (i : ℕ) * (sign s.1 : ℤ) else 0) = incidence s.1 t := fun s => by
      have hsum : incidence s.1 t = ∑ i : Fin (4 + 1), if s.1.erase (s.vertex i) = t then
          (-1 : ℤ) ^ (s.1.filter (· < s.vertex i)).card * (sign s.1 : ℤ) else 0 := by
        unfold incidence
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2.2]
        rw [Finset.sum_map]
        simp only [Finset.map_orderEmbOfFin_univ]
        rfl
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [card_filter_lt_vertex s i]
    have := TriangulationB.Simplex.instFintype triangulation 4
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun s _ => hinner s]
    refine Eq.trans ?_ (sum_incidence_eq_zero t)
    exact Finset.sum_bij (fun s _ => s.1) (fun s _ => mem_facets_iff.2 s.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun s hs => ⟨⟨s, mem_facets_iff.1 hs⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

/-- The tetrahedron `0123` lies on more than two 4-simplices. -/
theorem not_natCard_cofaces_le_two :
    ¬ ∀ t : triangulation.Simplex 3,
      Nat.card {s : triangulation.Simplex 4 // t.1 ⊆ s.1} ≤ 2 := by
  intro h
  let t : triangulation.Simplex 3 :=
    ⟨{0, 1, 2, 3}, ⟨⟨0, by decide⟩, 0, by decide, by decide⟩, by decide⟩
  let x : Fin 3 → Fin 8 := ![4, 5, 6]
  let f : Fin 3 → {s : triangulation.Simplex 4 // t.1 ⊆ s.1} := fun j =>
    ⟨⟨insert (x j) {0, 1, 2, 3}, (mem_facets_iff.1 (by revert j; decide)).1,
      (mem_facets_iff.1 (by revert j; decide)).2⟩, Finset.subset_insert _ _⟩
  have hf : Function.Injective f := fun i j hij => by
    have h' : insert (x i) ({0, 1, 2, 3} : Finset (Fin 8)) = insert (x j) {0, 1, 2, 3} :=
      congrArg (fun s => s.1.1) hij
    revert h'
    revert i j
    decide
  have h3 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have h2 := h t
  omega

end DouglasReutter.TwoSpheres

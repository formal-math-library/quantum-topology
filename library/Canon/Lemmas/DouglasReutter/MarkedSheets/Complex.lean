/-
Four cones on the boundary of a 4-simplex with an edge between two apices: the facets, two
orientations and the finite facts about them.
-/
import Canon.Lemmas.DouglasReutter.SingularManifoldExamples

/-!
# The complex of the marked sheets

The cones from the apices `5, 6, 7, 8` over the boundary of the simplex `01234` and the edge
`56`, with two orientations: the signs of the cones at `5` and `6` agree in `alike` and differ in
`unlike`.
-/

noncomputable section

namespace AbstractSimplicialComplex.SingularExamples.MarkedSheets

/-- The vertices of the rim. -/
def rim : Finset (Fin 9) := {0, 1, 2, 3, 4}

/-- The facets: the cones over the facets of the rim, and the edge. -/
def facets : Finset (Finset (Fin 9)) :=
  insert {5, 6} (((rim.powersetCard 4) ×ˢ {5, 6, 7, 8}).image fun p => insert p.2 p.1)

theorem facets_cover : ∀ v : Fin 9, ∃ s ∈ facets, v ∈ s := by decide +kernel

/-- The four sheets with the edge. -/
abbrev complex : AbstractSimplicialComplex (Fin 9) := ofFacets facets facets_cover

/-- The signs of the cones, positive on the sheets at `5` and at `a`. -/
def signs (a : Fin 9) (s : Finset (Fin 9)) : ℤˣ :=
  (if 5 ∈ s ∨ a ∈ s then 1 else -1) * (-1) ^ (∑ v ∈ s.filter (· < 5), (v : ℕ))

theorem card_le_five : ∀ s ∈ facets, s.card ≤ 5 := by decide +kernel

set_option maxRecDepth 10000 in
/-- The orientation in which the marked sheets have the same sign. -/
def alike : (TriangulationB.ofHomeomorph complex (Homeomorph.refl _)).Orientation 4 :=
  orientationOfSigns facets facets_cover card_le_five (signs 6) (by decide +kernel)

set_option maxRecDepth 10000 in
/-- The orientation in which the marked sheets have opposite signs. -/
def unlike : (TriangulationB.ofHomeomorph complex (Homeomorph.refl _)).Orientation 4 :=
  orientationOfSigns facets facets_cover card_le_five (signs 7) (by decide +kernel)

theorem card_le_of_mem {t : Finset (Fin 9)} (ht : t ∈ complex.faces) : t.card ≤ 5 :=
  ht.2.elim fun s hs => (Finset.card_le_card hs.2).trans (card_le_five s hs.1)

theorem mem_facets_of_card {t : Finset (Fin 9)} (ht : t ∈ complex.faces) (h5 : t.card = 4 + 1) :
    t ∈ facets :=
  ht.2.elim fun s hs =>
    Finset.eq_of_subset_of_card_le hs.2 ((card_le_five s hs.1).trans h5.ge) ▸ hs.1

theorem edge_mem_faces : ({5, 6} : Finset (Fin 9)) ∈ complex.faces :=
  ⟨Finset.insert_nonempty _ _, _, Finset.mem_insert_self _ _, subset_rfl⟩

theorem not_five_six : ∀ s ∈ facets, s.card = 4 + 1 → ¬(5 ∈ s ∧ 6 ∈ s) := by decide +kernel

theorem not_both_groups : ∀ s ∈ facets, (5 ∈ s ∨ 6 ∈ s) → 7 ∉ s ∧ 8 ∉ s := by decide +kernel

theorem exists_rim_facet : ∀ s ∈ facets, ∃ g ∈ rim.powersetCard 4, s ∩ rim ⊆ g := by decide +kernel

theorem eq_edge_or_card : ∀ s ∈ facets, s = {5, 6} ∨ s.card = 4 + 1 := by decide +kernel

theorem mem_rim_or_five_le : ∀ v : Fin 9, v ∈ rim ∨ 5 ≤ v := by decide +kernel

theorem not_five_le : ∀ v ∈ rim, ¬5 ≤ v := by decide +kernel

theorem five_le_cases : ∀ v : Fin 9, 5 ≤ v → v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by decide +kernel

theorem card_cofaces_le_two : ∀ g ∈ (Finset.univ : Finset (Fin 9)).powersetCard 4, ¬g ⊆ rim →
    (facets.filter fun F => F.card = 4 + 1 ∧ g ⊆ F).card ≤ 2 := by decide +kernel

theorem exists_apex : ∀ F ∈ facets, F.card = 4 + 1 → ∀ g ∈ F.powersetCard 4, g ⊆ rim →
    ∃ b ∈ F, 5 ≤ b ∧ F = insert b g := by decide +kernel

theorem insert_mem_facets : ∀ g ∈ rim.powersetCard 4, ∀ b : Fin 9, 5 ≤ b →
    insert b g ∈ facets ∧ (insert b g).card = 4 + 1 := by decide +kernel

theorem signs_mul : ∀ g ∈ rim.powersetCard 4,
    signs 6 (insert 5 g) * signs 6 (insert 6 g) = 1 ∧
      signs 7 (insert 5 g) * signs 7 (insert 6 g) = -1 := by decide +kernel

end AbstractSimplicialComplex.SingularExamples.MarkedSheets

end

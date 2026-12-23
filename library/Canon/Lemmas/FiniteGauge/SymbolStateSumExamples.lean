/-
Triangulations in which every triangle lies on a tetrahedron, and complexes on three vertices.
-/
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.FacetComplex
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring

/-!
# Examples for the state sum of 6j-symbols

The comparison of the state sum of 6j-symbols with the state sum over the flat colourings needs
every triangle of the triangulation to lie on a tetrahedron.  This holds

* on the boundary of the `4`-simplex (`TriangulationB.simplexBoundaryB.exists_subset_simplex`),
* on the complex spanned by a table of tetrahedra (`TriangulationB.ofFacets.exists_subset_simplex`),
* on the triangulation of the `3`-sphere by the boundary of the `4`-simplex
  (`Manifold.sphereTriangulation_exists_subset_simplex`).

A complex on three vertices in which every pair of vertices is an edge has three edges and no
tetrahedron (`TriangulationB.natCard_simplex_one_of_three`,
`TriangulationB.isEmpty_simplex_three_of_three`).

No declaration of this file is a notion of a source.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- On the boundary of the `4`-simplex every triangle lies on a tetrahedron. -/
theorem simplexBoundaryB.exists_subset_simplex {K : AbstractSimplicialComplex (Fin 5)}
    (hK : ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (t : (TriangulationB.ofHomeomorph K e).Simplex 2) :
    ∃ s : (TriangulationB.ofHomeomorph K e).Simplex 3, t.1 ⊆ s.1 := by
  have hne : t.1 ≠ Finset.univ := fun h => by
    have h5 : (Finset.univ : Finset (Fin 5)).card = 3 := h ▸ t.2.2
    rw [Finset.card_univ, Fintype.card_fin] at h5
    exact absurd h5 (by decide)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ t.1 := by
    by_contra hall
    exact hne (Finset.eq_univ_iff_forall.2 fun a => by_contra fun ha => hall ⟨a, ha⟩)
  exact ⟨simplexBoundaryB.facetOf hK e a, fun v hv =>
    Finset.mem_erase.2 ⟨fun h => ha (h ▸ hv), Finset.mem_univ v⟩⟩

/-- On the complex spanned by a table of facets every simplex lies on a facet. -/
theorem ofFacets.exists_subset_simplex {n m d : ℕ} {V : Fin m → Fin (d + 1) → Fin n}
    {hV : ∀ v, ∃ i j, V i j = v} (hmono : ∀ i, StrictMono (V i)) {k : ℕ}
    (t : (TriangulationB.ofFacets V hV).Simplex k) :
    ∃ s : (TriangulationB.ofFacets V hV).Simplex d, t.1 ⊆ s.1 := by
  obtain ⟨i, hi⟩ := t.2.1.2
  refine ⟨ofFacets.facet hmono i, fun v hv => ?_⟩
  obtain ⟨j, rfl⟩ := hi v hv
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- A complex on three vertices in which every pair of vertices is an edge has three edges. -/
theorem natCard_simplex_one_of_three (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s.card = 2 → s ∈ K.faces) (e : K.stdRealization ≃ₜ X) :
    Nat.card ((TriangulationB.ofHomeomorph K e).Simplex 1) = 3 := by
  let ψ : (TriangulationB.ofHomeomorph K e).Simplex 1 ≃ {s : Finset (Fin 3) // s.card = 2} :=
    ⟨fun t => ⟨t.1, t.2.2⟩, fun s => ⟨s.1, hK s.1 s.2, s.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr ψ, Nat.card_eq_fintype_card]
  decide

/-- A complex on three vertices has no tetrahedron. -/
theorem isEmpty_simplex_three_of_three (K : AbstractSimplicialComplex (Fin 3))
    (e : K.stdRealization ≃ₜ X) : IsEmpty ((TriangulationB.ofHomeomorph K e).Simplex 3) :=
  ⟨fun s => absurd (s.2.2 ▸ (Finset.card_le_univ s.1).trans_eq (Fintype.card_fin 3))
    (by decide)⟩

end TriangulationB

/-- On the triangulation of the `3`-sphere by the boundary of the `4`-simplex every triangle lies
on a tetrahedron. -/
theorem Manifold.sphereTriangulation_exists_subset_simplex
    (t : (Manifold.sphereTriangulation 3).Simplex 2) :
    ∃ s : (Manifold.sphereTriangulation 3).Simplex 3, t.1 ⊆ s.1 :=
  TriangulationB.simplexBoundaryB.exists_subset_simplex
    (K := AbstractSimplicialComplex.simplexBoundaryB 3) (fun _ => Iff.rfl) (Homeomorph.refl _) t

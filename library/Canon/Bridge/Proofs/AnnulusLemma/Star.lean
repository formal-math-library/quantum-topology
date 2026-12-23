/-
The closed simplices of a covering, by carriers.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.RimTriangles

/-!
# Closed lifted simplices

The points whose carrier lies in a lifted face are the closed lifted simplex: a compact path
connected set, over the outside when the face lies in a triangle on a single tetrahedron. Carriers
of the points of a compact set have finitely many vertices.

## Main results

* `TorusTheorem.isPathConnected_setOf_carrier_subset`: closed simplices are path connected.
* `TorusTheorem.mem_outside_of_carrier_subset`: those of the boundary.
* `TorusTheorem.finite_setOf_carrier`: finitely many vertices near a compact set.
-/

open Set Topology Geometry Filter
open Canon (openFace openFace_subset_convexHull)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron IsSimplexLift liftedFaces outside)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  (h : IsCoveredPolyhedron p K K ρ coord) (hfull : ρ '' K.space = univ)

include h hfull

/-- The closed lifted simplex on a lift is made of the points with carrier in it. -/
theorem setOf_carrier_subset_eq {s : Finset E} (hs : s ∈ K.faces) {σ : E → T}
    (hσ : IsSimplexLift p ρ s σ) :
    {x | carrier p K ρ x ⊆ s.image σ} = σ '' convexHull ℝ (s : Set E) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨r, hr, τ, hτ, y, hy, rfl⟩ := h.exists_lift_through (z := x) (hfull ▸ mem_univ (p x))
    rw [mem_ofPred_eq, carrier_eq h hr hτ hy] at hx
    have hrs : r ⊆ s := by
      rw [← h.image_coord (h.subset hr) hτ, ← h.image_coord (h.subset hs) hσ]
      exact Finset.image_subset_image hx
    obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hr
    have hu' := subset_convexHull ℝ (r : Set E) hu
    refine ⟨y, convexHull_mono (Finset.coe_subset.2 hrs) (openFace_subset_convexHull r hy), ?_⟩
    refine h.eqOn_lift (hσ.mono hrs) hτ hu' ?_ (openFace_subset_convexHull r hy)
    have hτu : τ u ∈ s.image σ := hx (Finset.mem_image_of_mem τ hu)
    obtain ⟨u', hu's, he⟩ := Finset.mem_image.1 hτu
    have : u' = u := by
      rw [← h.coord_lift (h.subset hs) hσ (subset_convexHull ℝ _ hu's), he,
        h.coord_lift (h.subset hr) hτ hu']
    rw [← this, he, this]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hrs, hr, hyr⟩ := Canon.exists_mem_openFace hy
    rw [mem_ofPred_eq, carrier_eq h (K.down_closed hs hrs hr) (hσ.mono hrs) hyr]
    exact Finset.image_subset_image hrs

/-- A closed lifted simplex is path connected. -/
theorem isPathConnected_setOf_carrier_subset {a : Finset T} (ha : a ∈ liftedFaces p K ρ) :
    IsPathConnected {x | carrier p K ρ x ⊆ a} := by
  obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
  rw [setOf_carrier_subset_eq h hfull hs hσ]
  exact ((convex_convexHull ℝ (s : Set E)).isPathConnected
    (convexHull_nonempty_iff.2 (K.nonempty_of_mem_faces hs))).image' hσ.1

/-- A closed lifted triangle of the boundary lies over the outside. -/
theorem mem_outside_of_carrier_subset [FiniteDimensional ℝ E] {t : LiftedCell p K ρ 2}
    (ht : (cellCofaces h 2 t).card = 1) {x : T} (hx : carrier p K ρ x ⊆ t.1) :
    p x ∈ outside K ρ := by
  obtain ⟨s, hs, σ, hσ, hts⟩ := t.2.1
  have hbt := (card_cellCofaces_eq_one_iff h t).1 ht
  rw [hts, h.image_coord (h.subset hs) hσ] at hbt
  have hx' : x ∈ {x | carrier p K ρ x ⊆ s.image σ} := hts ▸ hx
  rw [setOf_carrier_subset_eq h hfull hs hσ] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  rw [hσ.2 y hy, mem_outside_iff h (K.convexHull_subset_space hs hy)]
  exact Canon.convexHull_subset_plBoundary h.finite_K h.manifold hbt hy

/-- The carriers of the points of a compact set have finitely many vertices. -/
theorem finite_setOf_carrier [FiniteDimensional ℝ E] {C : Set T} (hC : IsCompact C) :
    {v | ∃ x ∈ C, v ∈ carrier p K ρ x}.Finite := by
  have hne := carrier_nonempty h hfull
  choose m hm using hne
  obtain ⟨S, -, hS⟩ := hC.elim_nhds_subcover
    (fun x => {z | m x ∈ carrier p K ρ z}) fun x _ =>
      (isOpen_setOf_mem_carrier h hfull (m x)).mem_nhds (hm x)
  refine (S.finite_toSet.biUnion fun x _ => ((finite_setOf_mem h (m x) (k := 3)).biUnion
    fun q _ => q.1.finite_toSet)).subset ?_
  rintro v ⟨x', hx', hv⟩
  obtain ⟨x, hx, hxx⟩ : ∃ x ∈ S, m x ∈ carrier p K ρ x' := by simpa using hS hx'
  obtain ⟨q, hq, hcq⟩ := h.exists_mem_tetrahedra (carrier_mem h hfull x')
  exact mem_biUnion hx (mem_biUnion (x := ⟨q, hq⟩) (hcq hxx) (hcq hv))

end TorusTheorem

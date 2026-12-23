/-
Lifted triangles of the boundary round a vertex.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.VertexPotential
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The triangles of the boundary round a vertex

A lifted triangle has a single lifted tetrahedron exactly when it lies over a boundary triangle.
The boundary triangles form a surface, so those of the covering round one vertex are joined
through edges at the vertex.

## Main results

* `TorusTheorem.card_cellCofaces_eq_one_iff`: triangles over boundary triangles.
* `TorusTheorem.reflTransGen_rimTriangle`: those round a vertex are joined.
-/

open Set Topology Geometry
open Canon (topFaces mem_topFaces)
open Canon.TriangleSurface (boundaryTriangles mem_boundaryTriangles)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces)

variable {M T E : Type*} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  (h : IsCoveredPolyhedron p K K ρ coord)

include h

/-- A lifted triangle has one lifted tetrahedron exactly when it is over a boundary triangle. -/
theorem card_cellCofaces_eq_one_iff (t : LiftedCell p K ρ 2) :
    (cellCofaces h 2 t).card = 1 ↔
      t.1.image (coord ∘ p) ∈ boundaryTriangles (topFaces h.finite_K 3) := by
  set s := t.1.image (coord ∘ p) with hs
  have hs3 : s.card = 3 := by rw [hs, Finset.card_image_of_injOn (h.injOn_coord t.2.1), t.2.2]
  suffices e : (cellCofaces h 2 t).card = ((topFaces h.finite_K 3).filter (s ⊆ ·)).card by
    rw [mem_boundaryTriangles, and_iff_right hs3, Canon.TriangleSurface.degree, e]
  refine Finset.card_bij (fun q _ => q.1.image (coord ∘ p)) (fun q hq => ?_) (fun q hq q' hq' e =>
    Subtype.ext ((h.exists_unique_above t.2.1 (h.image_coord_mem q'.2.1)
      (Finset.image_subset_image ((mem_cellCofaces h).1 hq'))).unique
      ⟨q.2.1, (mem_cellCofaces h).1 hq, e⟩ ⟨q'.2.1, (mem_cellCofaces h).1 hq', rfl⟩))
    fun b hb => ?_
  · exact Finset.mem_filter.2 ⟨(mem_topFaces h.finite_K).2 ⟨h.image_coord_mem q.2.1, by
      rw [Finset.card_image_of_injOn (h.injOn_coord q.2.1), q.2.2]⟩,
      Finset.image_subset_image ((mem_cellCofaces h).1 hq)⟩
  · obtain ⟨hb, hsb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hbK, hbc⟩ := (mem_topFaces h.finite_K).1 hb
    obtain ⟨q, hq, htq, hqb⟩ := (h.exists_unique_above t.2.1 hbK hsb).exists
    exact ⟨⟨q, hq, by rw [← Finset.card_image_of_injOn (h.injOn_coord hq), hqb, hbc]⟩,
      (mem_cellCofaces h).2 htq, hqb⟩

/-- The triangles with one tetrahedron round a vertex are joined through edges at the vertex. -/
theorem reflTransGen_rimTriangle [FiniteDimensional ℝ E] {v : T} {t t' : LiftedCell p K ρ 2}
    (ht : (cellCofaces h 2 t).card = 1) (ht' : (cellCofaces h 2 t').card = 1) (hv : v ∈ t.1)
    (hv' : v ∈ t'.1) :
    Relation.ReflTransGen (fun s s' => (cellCofaces h 2 s).card = 1 ∧
      (cellCofaces h 2 s').card = 1 ∧ v ∈ s.1 ∧ v ∈ s'.1 ∧
      ∃ w, w ≠ v ∧ w ∈ s.1 ∧ w ∈ s'.1) t t' := by
  set c := coord ∘ p with hc
  obtain ⟨hS, -⟩ := Canon.TriangleSurface.isSurface_boundaryTriangles
    (Canon.isThreeManifoldComplex_topFaces h.finite_K h.manifold)
    (Canon.hasVertexLinks_topFaces h.finite_K h.manifold)
  have hvl : ({v} : Finset T) ∈ liftedFaces p K ρ := IsCoveredPolyhedron.down_closed t.2.1
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hup : ∀ u ∈ boundaryTriangles (topFaces h.finite_K 3), c v ∈ u →
      ∃ s : LiftedCell p K ρ 2, v ∈ s.1 ∧ s.1.image c = u ∧ (cellCofaces h 2 s).card = 1 := by
    intro u hu hvu
    obtain ⟨huK, huc, -⟩ := (Canon.mem_boundaryTriangles_topFaces h.finite_K).1 hu
    obtain ⟨s, hs, hvs, hsu⟩ := (h.exists_unique_above hvl huK
      (show ({v} : Finset T).image (coord ∘ p) ⊆ u by simpa [hc] using hvu)).exists
    let s' : LiftedCell p K ρ 2 :=
      ⟨s, hs, by rw [← Finset.card_image_of_injOn (h.injOn_coord hs), hsu, huc]⟩
    exact ⟨s', Finset.singleton_subset_iff.1 hvs, hsu,
      (card_cellCofaces_eq_one_iff h s').2 (by rw [show s'.1.image (coord ∘ p) = u from hsu];
                                                exact hu)⟩
  have huniq : ∀ {s s' : LiftedCell p K ρ 2}, v ∈ s.1 → v ∈ s'.1 → s.1.image c = s'.1.image c →
      s = s' := fun {s s'} hs hs' e => Subtype.ext ((h.exists_unique_above hvl
        (h.image_coord_mem s'.2.1) (Finset.image_subset_image (Finset.singleton_subset_iff.2 hs')))
      |>.unique ⟨s.2.1, Finset.singleton_subset_iff.2 hs, e⟩
        ⟨s'.2.1, Finset.singleton_subset_iff.2 hs', rfl⟩)
  have hu := (card_cellCofaces_eq_one_iff h t).1 ht
  have hu' := (card_cellCofaces_eq_one_iff h t').1 ht'
  have hpath := hS.star_connected (c v) _ hu (Finset.mem_image_of_mem c hv) _ hu'
    (Finset.mem_image_of_mem c hv')
  suffices key : ∀ u, Relation.ReflTransGen
      (Canon.TriangleSurface.Adj (boundaryTriangles (topFaces h.finite_K 3)) (c v ∈ ·))
      (t.1.image c) u → ∀ s : LiftedCell p K ρ 2, v ∈ s.1 → s.1.image c = u →
      (cellCofaces h 2 s).card = 1 → Relation.ReflTransGen _ t s from
    key _ hpath t' hv' rfl ht'
  intro u hpath
  induction hpath with
  | refl => exact fun s hs e _ => huniq hs hv e ▸ .refl
  | @tail u₁ u₂ _ hr ih =>
    intro s hs e hs1
    obtain ⟨hu₁, -, f, hf, hvf, hf1, hf2⟩ := hr
    obtain ⟨s₁, hvs₁, hs₁, hs₁1⟩ := hup u₁ hu₁ (hf1 hvf)
    refine (ih s₁ hvs₁ hs₁ hs₁1).tail ⟨hs₁1, hs1, hvs₁, hs, ?_⟩
    obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (show 1 < f.card by
      rw [(Canon.TriangleSurface.mem_edges.1 hf).1]; omega) (c v)
    obtain ⟨w, hw, hwa⟩ := Finset.mem_image.1 (hs₁.symm ▸ hf1 ha)
    obtain ⟨w', hw', hwa'⟩ := Finset.mem_image.1 (e.symm ▸ hf2 ha)
    have hedge : ∀ {s : LiftedCell p K ρ 2} {w : T}, v ∈ s.1 → w ∈ s.1 →
        ({v, w} : Finset T) ∈ liftedFaces p K ρ := fun {s w} hv hw =>
      IsCoveredPolyhedron.down_closed s.2.1 (by simp [Finset.insert_subset_iff, hv, hw])
        (Finset.insert_nonempty _ _)
    obtain rfl : w = w' := by
      have he : ({v, w} : Finset T) = {v, w'} := (h.exists_unique_above hvl
        (h.image_coord_mem (hedge hvs₁ hw)) (Finset.image_subset_image (by simp))).unique
        ⟨hedge hvs₁ hw, by simp, rfl⟩
        ⟨hedge hs hw', by simp, by
          simp [Finset.image_insert, show coord (p w') = coord (p w) from hwa'.trans hwa.symm]⟩
      have hmem : w ∈ ({v, w'} : Finset T) := he ▸ by simp
      rcases Finset.mem_insert.1 hmem with e' | e'
      · exact absurd (by rw [← hwa, e']) hav
      · exact Finset.mem_singleton.1 e'
    exact ⟨w, fun e' => hav (by rw [← hwa, e']), hw, hw'⟩

end TorusTheorem

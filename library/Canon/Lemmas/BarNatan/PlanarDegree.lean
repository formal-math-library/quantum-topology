/-
The degree of a cobordism is additive under the operations of planar arc diagrams.
-/
import Canon.Lemmas.BarNatan.Degree
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.PlanarRelations

/-!
# The degree under planar operations

The degree of a cobordism, its Euler characteristic minus half the number of its boundary points,
is additive under the operation of a planar arc diagram: the cobordism obtained by placing
cobordisms into the cylinders over the holes of the diagram has the sum of their degrees.  The
curtains over the arcs of the diagram and the cylinders over its closed arcs contribute nothing.

## Main results

* `BarNatan.ArcDiagram.degree_map`: the degree of a planar composition of cobordisms is the sum
  of the degrees of the cobordisms in the holes.
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {O O' : ∀ i, Smoothing (ks i)}

/-- Two places of a planar composition have the same component exactly when they are glued. -/
theorem mapCls_eq_iff (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (u v : D.MapVertex O O') : D.mapCls C u = D.mapCls C v ↔ (D.mapGlue C).r v u := by
  constructor
  · intro h
    exact (D.mem_mapCls C).1 (h ▸ (D.mem_mapCls C).2 ((D.mapGlue C).refl u))
  · intro h
    ext w
    rw [D.mem_mapCls C, D.mem_mapCls C]
    exact ⟨fun h' => (D.mapGlue C).trans h h',
      fun h' => (D.mapGlue C).trans ((D.mapGlue C).symm h) h'⟩

/-- **The degree is additive under planar operations**: the cobordism obtained by placing the
cobordisms `C i` into the cylinders over the holes of a planar arc diagram has degree the sum of
the degrees of the `C i`. -/
theorem degree_map (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (C : ∀ i, Cobordism (O i) (O' i)) :
    (D.map C).degree = ∑ i, (C i).degree := by
  obtain ⟨t, ht⟩ := hD.exists_isCheckerboard fun i => (O i).even
  have hw := D.weight_map t ht (hD.smoothing_pair O) (hD.smoothing_pair O') C
  have h1 : ∑ r ∈ Finset.univ.image (D.map C).cls, partWeight _ _ (r.sup (D.map C).genus) r =
      ∑ K ∈ Finset.univ.image (fun x => D.mapCls C (D.outPort O O' x)), D.mapWeight C K := by
    rw [Cobordism.sum_partWeight_univ]
    symm
    refine Finset.sum_image' _ fun x _ => ?_
    rw [← hw x, ← Cobordism.sum_mass_cls]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    rw [Finset.mem_filter, cls_map, Finset.mem_filter, mapCls_eq_iff, D.mem_mapCls C]
  have h2 : ∀ K ∈ Finset.univ.image (fun x => D.mapCls C (D.outPort O O' x)),
      D.mapWeight C K = ∑ i, ∑ p with D.mapCls C (D.holePort O O' i p) = K, (C i).mass p := by
    intro K hK
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
    unfold mapWeight
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(C i).sum_partWeight_eq_sum_mass _ (fun p hp q hpq => by
      rw [Finset.mem_filter, D.mem_mapCls C] at hp ⊢
      exact ⟨Finset.mem_univ _, (D.mapGlue C).trans hp.2 (Relation.EqvGen.rel _ _
        (Or.inl ⟨i, p, q, rfl, rfl, hpq⟩))⟩)]
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    rw [mapCls_eq_iff, D.mem_mapCls C]
  have h3 : ∀ i, ∑ K ∈ Finset.univ.image (fun x => D.mapCls C (D.outPort O O' x)),
      ∑ p with D.mapCls C (D.holePort O O' i p) = K, (C i).mass p = ∑ p, (C i).mass p := by
    intro i
    refine Finset.sum_fiberwise_of_maps_to (fun p _ => ?_) _
    obtain ⟨x, hx⟩ := D.exists_mapGlue_outPort C (D.holePort O O' i p)
    exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, (D.mapCls_eq_iff C _ _).2 hx⟩
  have h4 : (((D.map C).closed).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum =
      ∑ i, (((C i).closed).map fun g : ℕ => 2 - 2 * (g : ℤ)).sum := by
    change (Multiset.map _ (∑ i, (C i).closed)).sum = _
    exact map_sum (Multiset.sumAddMonoidHom.comp
      (Multiset.mapAddMonoidHom fun g : ℕ => 2 - 2 * (g : ℤ))) _ _
  unfold Cobordism.degree
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm, Finset.sum_congr rfl fun i _ => h3 i, h4,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => ((C i).sum_partWeight_univ).symm

end ArcDiagram

end BarNatan

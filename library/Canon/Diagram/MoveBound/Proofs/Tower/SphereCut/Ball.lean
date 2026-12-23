/-
A triangulated convex body in space as an abstract triangulation.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.PlacedComplex
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Exactness
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Mathlib.Analysis.Convex.Contractible

/-!
# The triangulation of a convex body

A finite complex in space whose space is a convex body is a triangulation of it on numbered
vertices.  Its tetrahedra form an oriented exact pseudo-manifold, and any two of its vertices are
the ends of a chain of edges mod two.

## Main results

* `LowDimensionalTopology.Tower.exists_ballTriangulation`: the triangulation.
* `LowDimensionalTopology.Tower.isEmbeddedAt_ballTriangulation`: the vertices place the tetrahedra in space.
* `LowDimensionalTopology.Tower.exists_chain`: the chain of edges.
-/

open Set Topology Geometry
open scoped Manifold ContDiff

namespace LowDimensionalTopology.Tower

open Canon

open Classical in
/-- **The triangulation of a convex body by a complex in space.** -/
theorem exists_ballTriangulation
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
    (hc : Convex ℝ K.space) (hne : (interior K.space).Nonempty) :
    ∃ (T : Triangulation K.space) (ι : Fin T.numVertices ↪ EuclideanSpace ℝ (Fin 3)),
      (∀ s, s ∈ T.complex.faces ↔ s.map ι ∈ K.faces) ∧
      (∀ x, (T.spaceHomeo x : EuclideanSpace ℝ (Fin 3)) = ∑ i, x.1 i • ι i) ∧
      T.tetraComplex.IsPseudoManifold ∧ (∃ ε, T.tetraComplex.IsOrientation ε) ∧
      T.tetraComplex.IsExact ∧ IsPLManifoldSet 3 T.geometricComplex.space ∧
      T.numTetrahedra ≤ hK.toFinset.card := by
  have hsmooth : IsSmoothComplex K (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    ⟨hK, injOn_id _, fun s _ => ⟨id, univ, isOpen_univ, subset_univ _, contMDiffOn_id,
      fun _ _ => rfl, fun x _ w _ hw => by rw [mfderiv_id] at hw; exact hw⟩⟩
  obtain ⟨T₀, ι, hface, hpoint⟩ := hsmooth.exists_triangulation
  let T : Triangulation K.space :=
    ⟨T₀.numVertices, T₀.complex, T₀.homeo.trans (Homeomorph.setCongr (image_id _))⟩
  have hb : Bornology.IsBounded K.space :=
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hclosed : IsClosed K.space :=
    hK.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hM : IsTopologicalManifoldWithBoundary 3 K.space :=
    isTopologicalManifoldWithBoundary_of_convex hc hclosed hne hb
  have hX := T.isPLManifoldSet_geometricComplex hM
  refine ⟨T, ι, hface, fun x => hpoint _, T.isPseudoManifold_tetraComplex hM,
    T.exists_isOrientation_of_injective isOrientableManifold_euclideanSpace continuous_subtype_val
      Subtype.val_injective, ?_, hX, ?_⟩
  · have : ContractibleSpace K.space := hc.contractibleSpace (hne.mono interior_subset)
    have : LocallyPathConnectedSpace K.space := hc.locallyPathConnectedSpace
    obtain ⟨y, hy⟩ : (frontier K.space).Nonempty := nonempty_frontier_iff.2
      ⟨hne.mono interior_subset, fun h => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3))
        (h ▸ hb)⟩
    let b : K.space := ⟨y, hclosed.frontier_subset hy⟩
    have hbd : (T.spaceHomeo.symm b).1 ∈ plBoundary 3 T.geometricComplex.space :=
      (T.mem_plBoundary_iff hM _).2 <| by
        rw [Homeomorph.apply_symm_apply]
        exact (mem_manifoldBoundary_convex_iff hc hclosed hne b).2 hy
    obtain ⟨F, hF, hFb⟩ := Triangulation.exists_isBoundaryTriangle_of_mem_plBoundary hX hbd
    exact T.isExact_tetraComplex_of_boundary (fun s hs => Triangulation.exists_tet_superset hX hs)
      (ContinuousMap.const Unit b) () (fun _ => ⟨F, hF, hFb⟩) fun G _ ψ _ =>
      MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, MonoidHom.one_apply]
  · refine Finset.card_le_card_of_injOn (fun s => s.map ι) (fun s hs => ?_)
      fun s _ t _ h => Finset.map_injective ι h
    obtain ⟨-, hs, -⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_coe.2 (hK.mem_toFinset.2 ((hface s).1 hs))

/-- The numbered vertices realise the tetrahedra in space. -/
theorem isEmbeddedAt_ballTriangulation {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Triangulation K.space}
    {ι : Fin T.numVertices ↪ EuclideanSpace ℝ (Fin 3)}
    (hT : ∀ x, (T.spaceHomeo x : EuclideanSpace ℝ (Fin 3)) = ∑ i, x.1 i • ι i) :
    T.tetraComplex.IsEmbeddedAt ι := by
  intro s hs t ht w w' hw hw' he
  have key : ∀ {s w}, s ∈ T.tetraComplex.tets → PLDisc.IsWeight s w →
      ∃ x : T.geometricComplex.space, x.1 = w ∧
        (T.spaceHomeo x : EuclideanSpace ℝ (Fin 3)) = ∑ v ∈ s, w v • ι v := fun {s w} hs hw => by
    have hsum := fun v (_ : v ∈ Finset.univ) (hv : v ∉ s) => hw.eq_zero v hv
    refine ⟨⟨w, ?_⟩, rfl, (hT _).trans ?_⟩
    · rw [T.space_geometricComplex]
      exact mem_iUnion₂.2 ⟨s, (T.mem_tets.1 hs).1,
        ⟨(show (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 from
          ⟨hw.nonneg, (Finset.sum_subset (Finset.subset_univ s) hsum).symm.trans hw.sum_eq⟩),
          hw.eq_zero⟩⟩
    · exact (Finset.sum_subset (Finset.subset_univ s) fun v hv hvs => by
        show w v • ι v = 0
        rw [hsum v hv hvs, zero_smul]).symm
  obtain ⟨x, hx, hxs⟩ := key hs hw
  obtain ⟨y, hy, hys⟩ := key ht hw'
  rw [← hx, ← hy, T.spaceHomeo.injective (Subtype.ext (hxs.trans (he.trans hys.symm)))]

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

open Classical in
/-- **A chain of edges between two vertices** of a connected triangulated manifold. -/
theorem exists_chain [PreconnectedSpace M] (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (p q : Fin T.numVertices) :
    ∃ μ : Finset (Finset (Fin T.numVertices)), μ ⊆ T.tetraComplex.edges ∧
      ∀ f : Fin T.numVertices → ZMod 2, ∑ e ∈ μ, ∑ v ∈ e, f v = f p + f q := by
  let R : Set (Fin T.numVertices) := {v | ∃ μ ⊆ T.tetraComplex.edges,
    ∀ f : Fin T.numVertices → ZMod 2, ∑ e ∈ μ, ∑ v ∈ e, f v = f p + f v}
  suffices hR : ∀ v, v ∈ R from hR q
  have hp : p ∈ R := ⟨∅, Finset.empty_subset _, fun f => by simp [CharTwo.add_self_eq_zero]⟩
  have hstep : ∀ v ∈ R, ∀ w, ({v, w} : Finset _) ∈ T.complex.faces → w ∈ R := by
    rintro v ⟨μ, hμ, hbd⟩ w he
    by_cases hvw : v = w
    · exact hvw ▸ ⟨μ, hμ, hbd⟩
    have hedge : ({v, w} : Finset _) ∈ T.tetraComplex.edges :=
      (Triangulation.mem_edges_iff hX).2 ⟨he, Finset.card_pair hvw⟩
    refine ⟨symmDiff μ {{v, w}}, fun a ha => ?_, fun f => ?_⟩
    · rcases Finset.mem_symmDiff.1 ha with h | h
      exacts [hμ h.1, Finset.mem_singleton.1 h.1 ▸ hedge]
    have hsum : ∑ e ∈ symmDiff μ {{v, w}}, ∑ v ∈ e, f v =
        (∑ e ∈ μ, ∑ v ∈ e, f v) + (f v + f w) := by
      rw [← Finset.sum_pair hvw]
      by_cases hm : ({v, w} : Finset _) ∈ μ
      · rw [show symmDiff μ {{v, w}} = μ.erase {v, w} by
          ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]; grind,
          ← Finset.sum_erase_add _ _ hm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [show symmDiff μ {{v, w}} = insert {v, w} μ by
          ext a; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]; grind,
          Finset.sum_insert hm, add_comm]
    rw [hsum, hbd, add_assoc, ← add_assoc (f v), CharTwo.add_self_eq_zero, zero_add]
  intro v
  by_contra hv
  -- the faces with a vertex reached and the others split the space
  have hsame : ∀ s ∈ T.complex.faces, ∀ a ∈ s, ∀ b ∈ s, a ∈ R → b ∈ R := fun s hs a ha b hb h =>
    hstep a h b ((T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (Finset.insert_nonempty a _))
  let part : (Fin T.numVertices → Prop) → Set (Fin T.numVertices → ℝ) := fun P =>
    ⋃ s ∈ {s | s ∈ T.complex.faces ∧ ∀ a ∈ s, P a}, closedSimplex s
  have hcl : ∀ P, IsClosed (part P) := fun P =>
    (Set.toFinite _).isClosed_biUnion fun s _ => isClosed_closedSimplex s
  have hmem : ∀ a : Fin T.numVertices, unitVertex a ∈ closedSimplex {a} := fun a => by
    rw [← convexHull_map_unitVertex]
    exact subset_convexHull ℝ _ (by simp)
  have hpre : IsPreconnected T.geometricComplex.space := by
    have : PreconnectedSpace T.geometricComplex.space :=
      ⟨by simpa using T.spaceHomeo.symm.isPreconnected_image.2 (isPreconnected_univ (α := M))⟩
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hin : ∀ a, unitVertex a ∈ T.geometricComplex.space := fun a => by
    rw [T.space_geometricComplex]
    exact mem_iUnion₂.2 ⟨{a}, T.complex.singleton_mem a, hmem a⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hpre (part (· ∈ R)) (part (· ∉ R))
    (hcl _) (hcl _) (fun y hy => by
      rw [T.space_geometricComplex] at hy
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
      by_cases h : ∃ a ∈ s, a ∈ R
      · obtain ⟨a, ha, haR⟩ := h
        exact .inl (mem_iUnion₂.2 ⟨s, ⟨hs, fun b hb => hsame s hs a ha b hb haR⟩, hys⟩)
      · exact .inr (mem_iUnion₂.2 ⟨s, ⟨hs, fun b hb hbR => h ⟨b, hb, hbR⟩⟩, hys⟩))
    ⟨_, hin p, mem_iUnion₂.2
      ⟨{p}, ⟨T.complex.singleton_mem p, fun a ha => Finset.mem_singleton.1 ha ▸ hp⟩, hmem p⟩⟩
    ⟨_, hin v, mem_iUnion₂.2
      ⟨{v}, ⟨T.complex.singleton_mem v, fun a ha => Finset.mem_singleton.1 ha ▸ hv⟩, hmem v⟩⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx'
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h i).symm.trans hxs.1.2)
  exact ht.2 a (by_contra fun h => ha (hxt.2 a h)) (hs.2 a (by_contra fun h => ha (hxs.2 a h)))

end LowDimensionalTopology.Tower

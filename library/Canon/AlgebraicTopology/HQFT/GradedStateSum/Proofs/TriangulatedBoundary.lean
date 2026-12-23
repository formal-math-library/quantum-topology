/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.Lemmas.Triangulation.SingularChainValue
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral
import Canon.Triangulation.TwistedBoundary

/-!
# Triangulated three-manifolds with boundary

In a triangulation of a compact three-manifold with boundary every face is in a tetrahedron, a
triangle is in one when its barycentre is on the boundary and in two when it is not, and the link
of an edge is connected.  Signs whose chain has its boundary carried by the boundary of the
manifold cancel along the inner triangles.

## Main definitions

* `TriangulationB.toPolyhedral`: the triangulation as a `Canon.Triangulation`.

## Main results

* `TriangulationB.exists_tetrahedron_superset`
* `TriangulationB.exists_apex_of_mem_boundary`, `TriangulationB.exists_two_apexes_of_notMem_boundary`
* `TriangulationB.exists_boundary_triangle_of_vertex_mem_boundary`
* `TriangulationB.connected_link_edge`
* `TriangulationB.neg_one_pow_mul_add_eq_zero_of_boundary_mem`
-/

open Finset AlgebraicTopology Canon
open scoped Manifold Topology

universe u

namespace TriangulationB

variable {M : Type u} [TopologicalSpace M] (T : TriangulationB M)

/-- The triangulation, read in the form of the polyhedral lemmas. -/
noncomputable abbrev toPolyhedral : Canon.Triangulation M where
  numVertices := T.numVertices
  complex := T.complex
  homeo := T.toHomeomorph

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

omit T in
/-- A compact space with charts in the half-space is a three-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_three : IsTopologicalManifoldWithBoundary 3 M :=
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology { x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0 })
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  Canon.isTopologicalManifoldWithBoundary_of_chartedSpace

/-- The realisation is a piecewise-linear manifold. -/
theorem isPLManifoldSet_toPolyhedral :
    IsPLManifoldSet 3 T.toPolyhedral.geometricComplex.space :=
  T.toPolyhedral.isPLManifoldSet_geometricComplex isTopologicalManifoldWithBoundary_three

/-- Every face is in a tetrahedron. -/
theorem exists_tetrahedron_superset {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    ∃ t ∈ T.faces, s ⊆ t ∧ t.card = 4 := by
  obtain ⟨t, ht, hst⟩ := Canon.Triangulation.exists_tet_superset T.isPLManifoldSet_toPolyhedral hs
  obtain ⟨htf, htc⟩ := T.toPolyhedral.mem_tets.1 ht
  exact ⟨t, htf, hst, htc⟩

/-- A face has four vertices or fewer. -/
theorem card_le_four_of_chartedSpace {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    s.card ≤ 4 :=
  Canon.Triangulation.card_le_four T.isPLManifoldSet_toPolyhedral hs

/-- A point of the realisation is on the boundary of the polyhedron exactly when its image is on
that of the manifold. -/
theorem mem_plBoundary_toPolyhedral_iff (y : T.complex.stdRealization) :
    (y : Fin T.numVertices → ℝ) ∈ plBoundary 3 T.toPolyhedral.geometricComplex.space ↔
      T.toHomeomorph y ∈ (𝓡∂ 3).boundary M := by
  rw [← Canon.manifoldBoundary_eq_boundary]
  exact T.toPolyhedral.mem_plBoundary_iff isTopologicalManifoldWithBoundary_three
    ⟨y.1, T.toPolyhedral.space_geometricComplex.symm ▸ y.2⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The barycentre of a face is inside the face. -/
theorem barycentreCoord_mem_openFace {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) :
    (T.barycentreCoord s hs : Fin T.numVertices → ℝ) ∈ openFace (s.map Canon.unitVertex) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 (T.nonempty_of_mem s hs))
  refine ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_pos.2 hc, ?_, ?_⟩
  · rw [Finset.sum_const, card_map, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  · funext i
    rw [Finset.sum_map]
    simp [barycentreCoord, Finset.sum_apply, Canon.unitVertex_apply]

/-- A triangle is in one tetrahedron when its barycentre is on the boundary, else in two. -/
theorem card_tetsAt_eq_ite {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces) (h3 : t.card = 3)
    [Decidable (T.barycentre t ht ∈ (𝓡∂ 3).boundary M)] :
    (T.toPolyhedral.tetraComplex.tetsAt t).card =
      if T.barycentre t ht ∈ (𝓡∂ 3).boundary M then 1 else 2 := by
  have hX := T.isPLManifoldSet_toPolyhedral
  have htri := (Canon.Triangulation.mem_triangles_iff hX).2 ⟨ht, h3⟩
  split_ifs with hb
  · obtain ⟨F, hF, htF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset hX ht
      (T.barycentreCoord_mem_openFace ht) ((T.mem_plBoundary_toPolyhedral_iff _).2 hb)
    have hF3 := ((Canon.Triangulation.mem_triangles_iff hX).1 hF.1).2
    obtain rfl : t = F := Finset.eq_of_subset_of_card_le htF (by omega)
    exact hF.2
  · refine (T.toPolyhedral.isPseudoManifold_tetraComplex
      isTopologicalManifoldWithBoundary_three).card_tetsAt_eq htri fun hF => hb ?_
    exact (T.mem_plBoundary_toPolyhedral_iff _).1 (Canon.Triangulation.closedSimplex_subset_plBoundary
      hX hF (barycentre_mem_closedFace (T.nonempty_of_mem t ht)))

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The apexes of a triangle and the tetrahedra at it. -/
theorem apex_iff_mem_tetsAt {t : Finset (Fin T.numVertices)} (h3 : t.card = 3)
    (x : Fin T.numVertices) :
    x ∉ t ∧ insert x t ∈ T.faces ↔
      x ∉ t ∧ insert x t ∈ T.toPolyhedral.tetraComplex.tetsAt t := by
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
  · exact Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2
      ⟨h, by rw [card_insert_of_notMem hx, h3]⟩, Finset.subset_insert x t⟩
  · exact (T.toPolyhedral.mem_tets.1 (Finset.mem_filter.1 h).1).1

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A tetrahedron at a triangle adds one vertex to it. -/
theorem exists_eq_insert_of_mem_tetsAt {t q : Finset (Fin T.numVertices)} (h3 : t.card = 3)
    (hq : q ∈ T.toPolyhedral.tetraComplex.tetsAt t) : ∃ a, a ∉ t ∧ q = insert a t := by
  obtain ⟨hq, hsub⟩ := Finset.mem_filter.1 hq
  obtain ⟨a, ha, h⟩ := (covBy_iff_exists_insert.1 (covBy_iff_card_sdiff_eq_one.2 ⟨hsub, by
    rw [card_sdiff_of_subset hsub, (T.toPolyhedral.mem_tets.1 hq).2, h3]⟩))
  exact ⟨a, ha, h.symm⟩

/-- A triangle with barycentre on the boundary has one apex. -/
theorem exists_apex_of_mem_boundary {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces)
    (h3 : t.card = 3) (hb : T.barycentre t ht ∈ (𝓡∂ 3).boundary M) :
    ∃ a, ∀ x, (x ∉ t ∧ insert x t ∈ T.faces) ↔ x = a := by
  classical
  obtain ⟨q, hq⟩ := card_eq_one.1 ((T.card_tetsAt_eq_ite ht h3).trans (if_pos hb))
  obtain ⟨a, ha, rfl⟩ := T.exists_eq_insert_of_mem_tetsAt h3 (hq ▸ Finset.mem_singleton_self q)
  refine ⟨a, fun x => ?_⟩
  rw [T.apex_iff_mem_tetsAt h3, hq, Finset.mem_singleton]
  exact ⟨fun h => (insert_inj h.1).1 h.2, fun h => by subst h; exact ⟨ha, rfl⟩⟩

/-- A triangle with barycentre off the boundary has two apexes. -/
theorem exists_two_apexes_of_notMem_boundary {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces)
    (h3 : t.card = 3) (hb : T.barycentre t ht ∉ (𝓡∂ 3).boundary M) :
    ∃ a b, a ≠ b ∧ ∀ x, (x ∉ t ∧ insert x t ∈ T.faces) ↔ (x = a ∨ x = b) := by
  classical
  obtain ⟨q, r, hqr, hq⟩ := card_eq_two.1 ((T.card_tetsAt_eq_ite ht h3).trans (if_neg hb))
  obtain ⟨a, ha, rfl⟩ := T.exists_eq_insert_of_mem_tetsAt h3 (q := q) (by rw [hq]; simp)
  obtain ⟨b, hb, rfl⟩ := T.exists_eq_insert_of_mem_tetsAt h3 (q := r) (by rw [hq]; simp)
  refine ⟨a, b, fun h => hqr (by rw [h]), fun x => ?_⟩
  rw [T.apex_iff_mem_tetsAt h3, hq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.2.imp (insert_inj h.1).1 (insert_inj h.1).1
  · rintro (rfl | rfl)
    · exact ⟨ha, Or.inl rfl⟩
    · exact ⟨hb, Or.inr rfl⟩

/-- A vertex on the boundary is on a triangle with barycentre on the boundary. -/
theorem exists_boundary_triangle_of_vertex_mem_boundary {v : Fin T.numVertices}
    (hv : T.vertex v ∈ (𝓡∂ 3).boundary M) :
    ∃ (t : Finset (Fin T.numVertices)) (ht : t ∈ T.faces),
      v ∈ t ∧ t.card = 3 ∧ T.barycentre t ht ∈ (𝓡∂ 3).boundary M := by
  have hX := T.isPLManifoldSet_toPolyhedral
  obtain ⟨F, hF, hvF⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset hX
    (T := T.toPolyhedral) (s := {v}) (T.singleton_mem v) (x := (T.complex.vertex v : Fin T.numVertices → ℝ)) (by
      rw [Finset.map_singleton, openFace_singleton, AbstractSimplicialComplex.coe_vertex]
      rfl) ((T.mem_plBoundary_toPolyhedral_iff _).2 hv)
  obtain ⟨hFf, hF3⟩ := (Canon.Triangulation.mem_triangles_iff hX).1 hF.1
  exact ⟨F, hFf, hvF (Finset.mem_singleton_self v), hF3,
    (T.mem_plBoundary_toPolyhedral_iff _).1 (Canon.Triangulation.closedSimplex_subset_plBoundary
      hX hF (barycentre_mem_closedFace (T.nonempty_of_mem F hFf)))⟩

/-- The link of an edge is connected. -/
theorem connected_link_edge {e : Finset (Fin T.numVertices)} (he : e ∈ T.faces) (h2 : e.card = 2)
    {a b : Fin T.numVertices}
    (ha : ({a} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link e).faces)
    (hb : ({b} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link e).faces) :
    Relation.ReflTransGen
      (fun x y => ({x, y} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link e).faces)
      a b := by
  classical
  have hX := T.isPLManifoldSet_toPolyhedral
  set R := fun x y =>
    ({x, y} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link e).faces
  have hadj : ∀ {q}, q ∈ T.toPolyhedral.tetraComplex.tetsAt e → ∀ {x y}, x ∈ q → x ∉ e →
      y ∈ q → y ∉ e → R x y := fun {q} hq {x y} hx hxe hy hye =>
    ⟨insert_nonempty _ _, by simp [hxe, hye],
      Canon.Triangulation.mem_faces_of_subset_tet (Finset.mem_filter.1 hq).1
        (union_subset (by simp [Finset.insert_subset_iff, hx, hy]) (Finset.mem_filter.1 hq).2)
        ((insert_nonempty _ _).mono subset_union_left)⟩
  have hex : ∀ {x}, ({x} : Finset _) ∈ (T.complex.toPreAbstractSimplicialComplex.link e).faces →
      x ∉ e ∧ ∃ q ∈ T.toPolyhedral.tetraComplex.tetsAt e, x ∈ q := fun {x} hx => by
    obtain ⟨t, ht, hsub⟩ := Canon.Triangulation.exists_tet_superset hX hx.2.2
    exact ⟨Finset.disjoint_singleton_left.1 hx.2.1, t,
      Finset.mem_filter.2 ⟨ht, subset_union_right.trans hsub⟩,
      hsub (Finset.mem_union_left _ (Finset.mem_singleton_self x))⟩
  obtain ⟨hae, s, hs, has⟩ := hex ha
  obtain ⟨hbe, t, ht, hbt⟩ := hex hb
  let d : Finset (Fin T.numVertices) → ZMod 2 := fun q =>
    if ∃ x ∈ q, x ∉ e ∧ Relation.ReflTransGen R a x then 1 else 0
  have hd := (T.toPolyhedral.isPseudoManifold_tetraComplex
    isTopologicalManifoldWithBoundary_three).star_connected e
      ((Canon.Triangulation.mem_edges_iff hX).2 ⟨he, h2⟩) d (fun F hF q hq r hr => ?_) s hs t ht
  · simp only [d, if_pos (show ∃ x ∈ s, x ∉ e ∧ Relation.ReflTransGen R a x from
      ⟨a, has, hae, .refl⟩)] at hd
    split_ifs at hd with h
    · obtain ⟨x, hx, hxe, hax⟩ := h
      exact hax.tail (hadj ht hx hxe hbt hbe)
    · exact absurd hd one_ne_zero
  · obtain ⟨hF, heF⟩ := Finset.mem_filter.1 hF
    obtain ⟨u, huF, hue⟩ := exists_mem_notMem_of_card_lt_card (show e.card < F.card by
      rw [h2, ((Canon.Triangulation.mem_triangles_iff hX).1 hF).2]; norm_num)
    have hiff : ∀ p ∈ T.toPolyhedral.tetraComplex.tetsAt F,
        d p = if Relation.ReflTransGen R a u then 1 else 0 := fun p hp => by
      obtain ⟨hp, hFp⟩ := Finset.mem_filter.1 hp
      have hp' : p ∈ T.toPolyhedral.tetraComplex.tetsAt e :=
        Finset.mem_filter.2 ⟨hp, heF.trans hFp⟩
      exact if_congr ⟨fun ⟨x, hx, hxe, hax⟩ => hax.tail (hadj hp' hx hxe (hFp huF) hue),
        fun h => ⟨u, hFp huF, hue, h⟩⟩ rfl rfl
    rw [hiff q hq, hiff r hr]

/-- Signs whose chain has its boundary in the boundary of the manifold cancel along every
triangle common to two tetrahedra. -/
theorem neg_one_pow_mul_add_eq_zero_of_boundary_mem (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary M 3 (T.signedChain ε) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 2)
    {s s' : T.Simplex 3} (hne : s ≠ s') {i i' : Fin 4}
    (h : s.1.erase (s.vertex i) = s'.1.erase (s'.vertex i')) :
    (-1) ^ (i : ℕ) * (ε s : ℤ) + (-1) ^ (i' : ℕ) * (ε s' : ℤ) = 0 := by
  classical
  set t : T.Simplex 2 := s.face i with ht
  have hmem : ∀ (u : T.Simplex 3) (j : Fin 4), u.vertex j ∈ u.1 := fun u j =>
    Finset.orderEmbOfFin_mem u.1 u.2.2 j
  have htets : ∀ (u : T.Simplex 3) (j : Fin 4), u.1.erase (u.vertex j) = t.1 →
      u.1 ∈ T.toPolyhedral.tetraComplex.tetsAt t.1 := fun u j hu =>
    Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2 ⟨u.2.1, u.2.2⟩, hu ▸ erase_subset _ _⟩
  have hs : s.1.erase (s.vertex i) = t.1 := rfl
  have hs' : s'.1.erase (s'.vertex i') = t.1 := h.symm
  have hsub : ({s.1, s'.1} : Finset _) ⊆ T.toPolyhedral.tetraComplex.tetsAt t.1 := by
    simp [Finset.insert_subset_iff, htets s i hs, htets s' i' hs']
  have hcard := card_le_card hsub
  rw [card_pair fun e => hne (Subtype.ext e), T.card_tetsAt_eq_ite t.2.1 t.2.2] at hcard
  have hb : T.barycentre t.1 t.2.1 ∉ (𝓡∂ 3).boundary M := fun hb => by
    rw [if_pos hb] at hcard
    omega
  -- the chain of the boundary has no simplex at the triangle
  have hzero : singularChainBoundary M 3 (T.signedChain ε) t.toSSet = 0 := by
    by_contra hc
    refine hb ?_
    have h' := (mem_singularChainsIn_iff _).1 hε t.toSSet (Finsupp.mem_support_iff.2 hc)
      stdSimplex.barycenter
    rw [← Simplex.toSingular_barycenter]
    have he : SingularSimplex.toMap t.toSSet = t.toSingular := by
      ext y
      exact congrArg (fun f : C(stdSimplex ℝ (Fin 3), M) => f y)
        (Equiv.apply_symm_apply _ t.toSingular)
    rwa [he] at h'
  rw [singularChainBoundary_signedChain ε, Finsupp.finsetSum_apply,
    Finset.sum_eq_single t (fun u _ hu => by
      rw [Finsupp.single_apply, if_neg fun e => hu (Simplex.injective_toSSet e)])
      (fun hu => absurd (Finset.mem_univ t) hu), Finsupp.single_eq_same] at hzero
  -- only the two tetrahedra are at it
  have heq : T.toPolyhedral.tetraComplex.tetsAt t.1 = {s.1, s'.1} :=
    (Finset.eq_of_subset_of_card_le hsub (by
      rw [card_pair fun e => hne (Subtype.ext e), T.card_tetsAt_eq_ite t.2.1 t.2.2,
        if_neg hb])).symm
  have key : ∀ (u : T.Simplex 3) (j : Fin 4), u.1.erase (u.vertex j) = t.1 →
      (u = s ∧ j = i) ∨ (u = s' ∧ j = i') := by
    intro u j hu
    have huniq : ∀ (r : T.Simplex 3) (j l : Fin 4), r.1.erase (r.vertex j) =
        r.1.erase (r.vertex l) → j = l := fun r j l e =>
      r.vertex.injective ((erase_inj r.1 (hmem r j)).1 e)
    have := heq ▸ htets u j hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e <;> obtain rfl := Subtype.ext e
    · exact Or.inl ⟨rfl, huniq u j i (hu.trans hs.symm)⟩
    · exact Or.inr ⟨rfl, huniq u j i' (hu.trans hs'.symm)⟩
  rw [Finset.sum_eq_add s s' hne (fun u _ hu => Finset.sum_eq_zero fun j _ => if_neg fun e => by
      rcases key u j e with ⟨e', -⟩ | ⟨e', -⟩
      · exact hu.1 e'
      · exact hu.2 e')
    (fun hs => absurd (Finset.mem_univ s) hs) (fun hs => absurd (Finset.mem_univ s') hs),
    Finset.sum_eq_single i (fun j _ hj => if_neg fun e => ?_)
      (fun hi => absurd (Finset.mem_univ i) hi), if_pos hs,
    Finset.sum_eq_single i' (fun j _ hj => if_neg fun e => ?_)
      (fun hi => absurd (Finset.mem_univ i') hi), if_pos hs'] at hzero
  · exact hzero
  · rcases key s' j e with ⟨e', -⟩ | ⟨-, e'⟩
    · exact hne e'.symm
    · exact hj e'
  · rcases key s j e with ⟨-, e'⟩ | ⟨e', -⟩
    · exact hj e'
    · exact hne e'

end TriangulationB

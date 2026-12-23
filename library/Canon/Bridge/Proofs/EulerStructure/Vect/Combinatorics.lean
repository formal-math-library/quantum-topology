/-
The combinatorics of a triangulation of a closed three-manifold.
-/
import Canon.Lemmas.EulerStructure.Vect.SingularField
import Canon.Lemmas.EulerStructure.SphereCanonical
import Canon.Other.Proofs.Lemmas.Manifold.PL.ThreeManifoldComplex
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The combinatorics of a triangulated closed three-manifold

Every simplex is the face of a tetrahedron, every triangle lies in two tetrahedra, the alternating
number of simplices vanishes, and the tetrahedra form a tree along triangles: all but the root
have a triangle towards a tetrahedron of smaller rank.

## Main results

* `EulerVect.isPure_of_manifold`, `EulerVect.card_tetrahedra_at_triangle`.
* `EulerVect.signedCellSum_one_eq_zero`: the Euler characteristic vanishes.
* `EulerVect.exists_tetrahedronTree`: the tree of tetrahedra.
-/

open Set AbstractSimplicialComplex Topology Topology.CWComplex
open scoped Manifold

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M]
  {T : TriangulationB M}

variable (M) in
/-- A closed manifold is a topological manifold with empty boundary. -/
theorem isTopologicalManifold_closed :
    Canon.IsTopologicalManifoldWithBoundary 3 M ∧ Canon.manifoldBoundary 3 M = ∅ :=
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  ⟨Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      Canon.manifoldInterior_eq_univ_of_chartedSpace,
    Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace⟩

/-- **Purity.**  Every simplex is the face of a tetrahedron. -/
theorem isPure_of_manifold : IsPure T := fun s hs => by
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  obtain ⟨t, ht, hst⟩ := Canon.Triangulation.exists_tet_superset
    (T'.isPLManifoldSet_geometricComplex (isTopologicalManifold_closed M).1) (T := T') hs
  obtain ⟨htf, htc⟩ := T'.mem_tets.1 ht
  let v : Fin 4 → Fin T.numVertices := fun i => t.orderEmbOfFin htc i
  have hv : Finset.univ.image v = t := by
    apply Finset.coe_injective
    simp [v]
  exact ⟨v, (t.orderEmbOfFin htc).injective, hv.symm ▸ htf, hv.symm ▸ hst⟩

open scoped Classical in
/-- Every triangle lies in exactly two tetrahedra. -/
theorem card_tetrahedra_at_triangle {F : Finset (Fin T.numVertices)} (hF : F ∈ T.faces)
    (hc : F.card = 3) :
    ((Finset.univ : Finset (Finset (Fin T.numVertices))).filter
      fun s => s ∈ T.faces ∧ s.card = 4 ∧ F ⊆ s).card = 2 := by
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  obtain ⟨hM, hb⟩ := isTopologicalManifold_closed M
  rw [← T'.card_tetsAt_eq_two hM hb hF hc]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  simp [Canon.TetraComplex.tetsAt, T'.mem_tets, T', and_assoc]

/-- The alternating number of simplices vanishes. -/
theorem signedCellSum_one_eq_zero :
    letI := T.cwComplex
    signedCellSum (fun _ : Σ n, cell (Set.univ : Set M) n => (1 : ℤ)) = 0 := by
  classical
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  obtain ⟨hM, hb⟩ := isTopologicalManifold_closed M
  have hsum := T'.card_edgeFaces_eq_add hM hb
  have htri := T'.card_triangleFaces_eq hM hb
  have hle : ∀ s ∈ T.faces, s.card ≤ 4 :=
    fun s hs => Canon.Triangulation.card_le_four (T := T')
      (T'.isPLManifoldSet_geometricComplex hM) hs
  rw [T.signedCellSum_eq_finsum_faces, finsum_eq_sum_of_fintype]
  have hmap : ∑ s : {s : Finset (Fin T.numVertices) // s ∈ T.faces},
      (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) =
        ∑ s ∈ Finset.univ.filter (· ∈ T.faces), (-1 : ℤ) ^ (s.card - 1) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ T.faces)) (fun s => by simp) fun s : Finset (Fin T.numVertices) =>
      (-1 : ℤ) ^ (s.card - 1) • (1 : ℤ)]
    simp
  rw [hmap, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range 4) (g := fun s => s.card - 1)
    fun s hs => Finset.mem_range.2 (by
      have := hle s (Finset.mem_filter.1 hs).2
      have := (T.nonempty_of_mem s (Finset.mem_filter.1 hs).2).card_pos
      omega)]
  have hk : ∀ k, (Finset.univ.filter (· ∈ T.faces)).filter (fun s => s.card - 1 = k) =
      T'.simplicesOfDim k := fun k => Finset.ext fun s => by
    simp only [Canon.Triangulation.simplicesOfDim, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1, by have := (T.nonempty_of_mem s h.1).card_pos; omega⟩,
      fun h => ⟨h.1, by omega⟩⟩
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s hs =>
    show (-1 : ℤ) ^ (s.card - 1) = (-1) ^ k by rw [(Finset.mem_filter.1 hs).2]]
  simp only [Finset.sum_const, hk, Finset.sum_range_succ, Finset.sum_range_zero, nsmul_eq_mul]
  have h1 : ((T'.simplicesOfDim 1).card : ℤ) =
      (T'.simplicesOfDim 0).card + (T'.simplicesOfDim 3).card := by exact_mod_cast hsum
  have h2 : ((T'.simplicesOfDim 2).card : ℤ) = 2 * (T'.simplicesOfDim 3).card := by
    exact_mod_cast htri
  norm_num
  linarith

/-- The tetrahedra at a vertex are joined through triangles at the vertex. -/
theorem reflTransGen_tetrahedra_at_vertex {s s' : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) (hsc : s.card = 4) (hs' : s' ∈ T.faces) (hsc' : s'.card = 4)
    {i : Fin T.numVertices} (hi : i ∈ s) (hi' : i ∈ s') :
    Relation.ReflTransGen (fun a b : Finset (Fin T.numVertices) => (a ∈ T.faces ∧ a.card = 4) ∧
      (b ∈ T.faces ∧ b.card = 4) ∧ 3 ≤ (a ∩ b).card) s s' := by
  classical
  let T' : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hQ := Canon.isThreeManifoldComplex_topFaces T'.finite_faces_geometricComplex
    (T'.isPLManifoldSet_geometricComplex (isTopologicalManifold_closed M).1)
  have hmem : ∀ a : Finset (Fin T.numVertices), a ∈ T.faces → a.card = 4 →
      a.map Canon.unitVertex ∈ Canon.topFaces T'.finite_faces_geometricComplex 3 :=
    fun a ha hac => (Canon.mem_topFaces _).2 ⟨⟨a, ha, rfl⟩, by simp [hac]⟩
  have h := hQ.star_connected {Canon.unitVertex i} (Finset.singleton_nonempty _) (by simp) _
    (hmem s hs hsc) (by simpa using hi) _ (hmem s' hs' hsc') (by simpa using hi')
  suffices ∀ q, Relation.ReflTransGen (Canon.TriangleSurface.TetAdj
      (Canon.topFaces T'.finite_faces_geometricComplex 3) {Canon.unitVertex i})
      (s.map Canon.unitVertex) q → ∀ b : Finset (Fin T.numVertices),
        b.map Canon.unitVertex = q → Relation.ReflTransGen
          (fun a b : Finset (Fin T.numVertices) => (a ∈ T.faces ∧ a.card = 4) ∧
            (b ∈ T.faces ∧ b.card = 4) ∧ 3 ≤ (a ∩ b).card) s b from this _ h _ rfl
  intro q hq
  induction hq with
  | refl => exact fun b hb => (Finset.map_injective _ hb) ▸ .refl
  | @tail p q _ hpq ih =>
    intro b hb
    obtain ⟨hp, hq, u, hu, -, hup, huq⟩ := hpq
    obtain ⟨⟨a, ha, rfl⟩, hac⟩ := (Canon.mem_topFaces _).1 hp
    obtain ⟨⟨b', hb', rfl⟩, hbc⟩ := (Canon.mem_topFaces _).1 hq
    obtain rfl := Finset.map_injective _ hb
    rw [Finset.card_map] at hac hbc
    refine (ih a rfl).tail ⟨⟨ha, hac⟩, ⟨hb', hbc⟩, ?_⟩
    rw [← Finset.card_map Canon.unitVertex, Finset.map_inter]
    exact hu.symm.le.trans (Finset.card_le_card (Finset.subset_inter hup huq))

omit [T2Space M] [CompactSpace M] [ChartedSpace E3 M] in
/-- A point in two simplices lies in a simplex of their common vertices. -/
theorem inter_nonempty_of_mem_simplex {s s' : Finset (Fin T.numVertices)} {x : M}
    (hx : x ∈ T.simplex s) (hx' : x ∈ T.simplex s') : (s ∩ s').Nonempty := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', e⟩ := hx'
  obtain rfl := T.toHomeomorph.injective e
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, (y' : Fin T.numVertices → ℝ) i ≠ 0 by rw [hy.1.2]; exact one_ne_zero)
  exact ⟨i, Finset.mem_inter.2 ⟨by_contra fun h => hi (hy.2 i h),
    by_contra fun h => hi (hy'.2 i h)⟩⟩

/-- **The tree of tetrahedra.**  For a connected manifold there are a root tetrahedron, a rank
and, for each other tetrahedron, a triangle of it which it shares with one of smaller rank. -/
theorem exists_tetrahedronTree [ConnectedSpace M] :
    ∃ (σ : Finset (Fin T.numVertices)) (rank : Finset (Fin T.numVertices) → ℕ)
      (tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices)),
      (σ ∈ T.faces ∧ σ.card = 4) ∧
      (∀ s ∈ T.faces, s.card = 4 → s ≠ σ → tri s ⊆ s ∧ (tri s).card = 3 ∧
        ∃ s' ∈ T.faces, s'.card = 4 ∧ tri s ⊆ s' ∧ rank s' < rank s) := by
  classical
  let V := {s : Finset (Fin T.numVertices) // s ∈ T.faces ∧ s.card = 4}
  let G : SimpleGraph V := SimpleGraph.fromRel fun a b => 3 ≤ (a.1 ∩ b.1).card
  have hpure := isPure_of_manifold (T := T)
  have hcov : ∀ x : M, ∃ a : V, x ∈ T.simplex a.1 := fun x => by
    obtain ⟨v, hv, hvT, hx⟩ := hpure.exists_tetra x
    exact ⟨⟨_, hvT, by simp [Finset.card_image_of_injective _ hv]⟩,
      _, hx, T.toHomeomorph.apply_symm_apply x⟩
  have hne : Nonempty V := ⟨(hcov (Classical.arbitrary M)).choose⟩
  obtain ⟨σ⟩ := hne
  have hstep : ∀ a b : V, 3 ≤ (a.1 ∩ b.1).card → G.Reachable a b := fun a b hab => by
    rcases eq_or_ne a b with rfl | h
    · exact .refl a
    · exact SimpleGraph.Adj.reachable ⟨h, Or.inl hab⟩
  have hvert : ∀ a b : V, (a.1 ∩ b.1).Nonempty → G.Reachable a b := fun a b ⟨i, hi⟩ => by
    obtain ⟨hia, hib⟩ := Finset.mem_inter.1 hi
    suffices ∀ q, Relation.ReflTransGen (fun a b : Finset (Fin T.numVertices) =>
        (a ∈ T.faces ∧ a.card = 4) ∧ (b ∈ T.faces ∧ b.card = 4) ∧ 3 ≤ (a ∩ b).card) a.1 q →
        ∀ hq, G.Reachable a ⟨q, hq⟩ from
      this _ (reflTransGen_tetrahedra_at_vertex a.2.1 a.2.2 b.2.1 b.2.2 hia hib) b.2
    intro q hq
    induction hq with
    | refl => exact fun _ => .refl a
    | @tail p q _ hpq ih => exact fun hq => (ih hpq.1).trans (hstep ⟨p, hpq.1⟩ ⟨q, hq⟩ hpq.2.2)
  let U : Set M := ⋃ a ∈ {a : V | G.Reachable σ a}, T.simplex a.1
  let U' : Set M := ⋃ a ∈ {a : V | ¬ G.Reachable σ a}, T.simplex a.1
  have hU : IsClosed U := (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_simplex _
  have hU' : IsClosed U' := (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_simplex _
  have hreach : ∀ a, G.Reachable σ a := fun a => by
    by_contra ha
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_univ U U' hU hU'
      (fun x _ => (hcov x).elim fun b hb => by
        by_cases hb' : G.Reachable σ b
        · exact Or.inl (mem_biUnion hb' hb)
        · exact Or.inr (mem_biUnion hb' hb))
      ⟨_, trivial, mem_biUnion (SimpleGraph.Reachable.refl σ)
        ⟨T.barycentreCoord σ.1 σ.2.1, TriangulationB.barycentre_mem_closedFace
          (T.nonempty_of_mem _ σ.2.1), rfl⟩⟩
      ⟨_, trivial, mem_biUnion ha
        ⟨T.barycentreCoord a.1 a.2.1, TriangulationB.barycentre_mem_closedFace
          (T.nonempty_of_mem _ a.2.1), rfl⟩⟩
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
    obtain ⟨b', hb', hxb'⟩ := mem_iUnion₂.1 hx'
    exact hb' (hb.trans (hvert b b' (inter_nonempty_of_mem_simplex hxb hxb')))
  have hdown : ∀ a : V, a ≠ σ → ∃ b : V, G.Adj b a ∧ G.dist σ b < G.dist σ a := fun a ha => by
    obtain ⟨p, hp⟩ := (hreach a).exists_walk_length_eq_dist
    have hnil : ¬ p.Nil := fun h => ha h.eq.symm
    refine ⟨p.penultimate, p.adj_penultimate hnil, ?_⟩
    have h1 := G.dist_le p.dropLast
    have h2 := p.length_dropLast_add_one hnil
    omega
  choose! par hparA hparD using hdown
  have hinter : ∀ a : V, a ≠ σ → ((par a).1 ∩ a.1).card = 3 := fun a ha => by
    obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 (hparA a ha)
    have h3 : 3 ≤ ((par a).1 ∩ a.1).card := h.elim id fun h => Finset.inter_comm (par a).1 a.1 ▸ h
    by_contra h'
    have h4 : 4 ≤ ((par a).1 ∩ a.1).card := by omega
    exact hne (Subtype.ext ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      ((par a).2.2.le.trans h4)).symm.trans (Finset.eq_of_subset_of_card_le
        Finset.inter_subset_right (a.2.2.le.trans h4))))
  let tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) := fun s =>
    if h : s ∈ T.faces ∧ s.card = 4 then (par ⟨s, h⟩).1 ∩ s else ∅
  let rank : Finset (Fin T.numVertices) → ℕ := fun s =>
    if h : s ∈ T.faces ∧ s.card = 4 then G.dist σ ⟨s, h⟩ else 0
  refine ⟨σ.1, rank, tri, σ.2, fun s hs hsc hsσ => ?_⟩
  have ha : (⟨s, hs, hsc⟩ : V) ≠ σ := fun h => hsσ (congrArg Subtype.val h)
  simp only [tri, rank, dif_pos (And.intro hs hsc)]
  refine ⟨Finset.inter_subset_right, hinter _ ha, _, (par ⟨s, hs, hsc⟩).2.1,
    (par ⟨s, hs, hsc⟩).2.2, Finset.inter_subset_left, ?_⟩
  rw [dif_pos (par ⟨s, hs, hsc⟩).2]
  exact hparD _ ha

end EulerVect

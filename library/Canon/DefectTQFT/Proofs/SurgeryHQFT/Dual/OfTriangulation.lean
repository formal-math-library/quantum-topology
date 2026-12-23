/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TriangulatedBoundary
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System

/-!
# The system of a triangulation

The tetrahedra of a triangulated compact three-manifold with boundary, with signs whose chain has
its boundary in that of the manifold, form a system whose free faces are the triangles of the
boundary.

## Main definitions

* `DefectTQFT.TetraSystem.ofTriangulation`: the system.
-/

open Finset AlgebraicTopology Function
open scoped Manifold Topology

noncomputable section

namespace TriangulationB

universe u

variable {M : Type u} [TopologicalSpace M] {T : TriangulationB M}

/-- The coordinates of a point of a simplex at the vertices of the simplex. -/
theorem Simplex.map_apply_vertex {d : ℕ} (s : T.Simplex d) (y : stdSimplex ℝ (Fin (d + 1)))
    (i : Fin (d + 1)) : (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) (s.vertex i) = y i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single i (fun j hj hne => absurd
    (s.vertex.injective (Finset.mem_filter.1 hj).2) hne) fun h => ?_
  exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)).elim

/-- A point of a simplex has no coordinate outside it. -/
theorem Simplex.map_apply_of_notMem {d : ℕ} (s : T.Simplex d) (y : stdSimplex ℝ (Fin (d + 1)))
    {v : Fin T.numVertices} (hv : v ∉ s.1) :
    (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) v = 0 :=
  (AbstractSimplicialComplex.map_mem_closedFace s.vertex
    (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j) y).2 v hv

/-- The vertices where a point of a simplex is not zero. -/
theorem Simplex.map_ne_zero_iff {d : ℕ} (s : T.Simplex d) (y : stdSimplex ℝ (Fin (d + 1)))
    {v : Fin T.numVertices} :
    (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) v ≠ 0 ↔
      ∃ i, s.vertex i = v ∧ y i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ : ∃ i, s.vertex i = v := by
      have hv : v ∈ Set.range s.vertex := by
        show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (by_contra fun hn => h (s.map_apply_of_notMem y hn))
      exact hv
    exact ⟨i, rfl, by rwa [s.map_apply_vertex] at h⟩
  · rintro ⟨i, rfl, h⟩
    rwa [s.map_apply_vertex]

/-- The vertices of a face are the other vertices in their order. -/
theorem Simplex.vertex_face {d : ℕ} (s : T.Simplex (d + 1)) (j : Fin (d + 2)) (i : Fin (d + 1)) :
    (s.face j).vertex i = s.vertex (j.succAbove i) := by
  have h := Finset.orderEmbOfFin_unique (s := (s.face j).1) (h := (s.face j).2.2)
    (f := fun i => s.vertex (j.succAbove i)) (fun i => Finset.mem_erase.2
      ⟨fun e => Fin.succAbove_ne j i (s.vertex.injective e),
        Finset.orderEmbOfFin_mem s.1 s.2.2 _⟩)
          (s.vertex.strictMono.comp (Fin.strictMono_succAbove j))
  exact (congrFun h i).symm

end TriangulationB

namespace DefectTQFT.TetraSystem

open TriangulationB

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] (T : TriangulationB M)

/-- The tetrahedra with their numbered faces. -/
abbrev TetFace : Type := T.Simplex 3 × Fin 4

/-- The other side of a triangle of a triangulation. -/
def partner (a : TetFace T) : Option (TetFace T) :=
  open Classical in
  if h : ∃ b : TetFace T, b.1 ≠ a.1 ∧ b.1.face b.2 = a.1.face a.2 then some h.choose else none

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem face_injective {s : T.Simplex 3} {i j : Fin 4} (h : s.face i = s.face j) : i = j := by
  by_contra hne
  have hj : s.vertex j ∈ (s.face i).1 := Finset.mem_erase.2
    ⟨fun e => hne (s.vertex.injective e).symm, Finset.orderEmbOfFin_mem s.1 s.2.2 j⟩
  rw [h] at hj
  exact (Finset.mem_erase.1 hj).1 rfl

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- Faces of one tetrahedron with a common triangle are one. -/
theorem eq_of_face_eq {a b : TetFace T} (hs : a.1 = b.1) (h : a.1.face a.2 = b.1.face b.2) :
    a = b := by
  obtain ⟨s, i⟩ := a
  obtain ⟨s', j⟩ := b
  obtain rfl : s = s' := hs
  exact congrArg (Prod.mk s) (face_injective T h)

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem mem_tetsAt_face (a : TetFace T) :
    a.1.1 ∈ T.toPolyhedral.tetraComplex.tetsAt (a.1.face a.2).1 :=
  Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2 ⟨a.1.2.1, a.1.2.2⟩, Finset.erase_subset _ _⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem exists_tetFace_of_mem_tetsAt {t : T.Simplex 2} {q : Finset (Fin T.numVertices)}
    (hq : q ∈ T.toPolyhedral.tetraComplex.tetsAt t.1) :
    ∃ a : TetFace T, a.1.1 = q ∧ a.1.face a.2 = t := by
  obtain ⟨v, hv, rfl⟩ := T.exists_eq_insert_of_mem_tetsAt t.2.2 hq
  let s : T.Simplex 3 :=
    ⟨_, T.toPolyhedral.mem_tets.1 (Finset.mem_filter.1 hq).1⟩
  have hvs : v ∈ Set.range s.vertex := by
    show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  obtain ⟨j, hj⟩ := hvs
  refine ⟨(s, j), rfl, Subtype.ext ?_⟩
  show s.1.erase (s.vertex j) = t.1
  rw [hj]
  exact Finset.erase_insert hv

/-- A triangle off the boundary has a partner and one on the boundary has none. -/
theorem partner_eq_none_iff (a : TetFace T) :
    partner T a = none ↔
      T.barycentre (a.1.face a.2).1 (a.1.face a.2).2.1 ∈ (𝓡∂ 3).boundary M := by
  classical
  have hcard := T.card_tetsAt_eq_ite (a.1.face a.2).2.1 (a.1.face a.2).2.2
  constructor
  · intro h
    by_contra hb
    rw [if_neg hb] at hcard
    obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne (s := T.toPolyhedral.tetraComplex.tetsAt
      (a.1.face a.2).1) (by omega) a.1.1
    obtain ⟨b, rfl, hb'⟩ := exists_tetFace_of_mem_tetsAt T hq
    rw [partner, dif_pos ⟨b, fun e => hne (congrArg Subtype.val e), hb'⟩] at h
    exact Option.some_ne_none _ h
  · intro hb
    rw [if_pos hb] at hcard
    refine dif_neg fun ⟨b, hne, he⟩ => hne (Subtype.ext ?_)
    exact Finset.card_le_one.1 hcard.le _ (he ▸ mem_tetsAt_face T b) _ (mem_tetsAt_face T a)

/-- The partner is the one other face with the same triangle. -/
theorem partner_eq_some_iff (a b : TetFace T) :
    partner T a = some b ↔ b.1 ≠ a.1 ∧ b.1.face b.2 = a.1.face a.2 := by
  classical
  constructor
  · intro h
    rw [partner] at h
    split_ifs at h with hex
    exact Option.some.inj h ▸ hex.choose_spec
  · intro h
    rw [partner, dif_pos ⟨b, h⟩]
    refine congrArg some ?_
    have hex : ∃ b : TetFace T, b.1 ≠ a.1 ∧ b.1.face b.2 = a.1.face a.2 := ⟨b, h⟩
    obtain ⟨hc, hce⟩ := hex.choose_spec
    refine eq_of_face_eq T (by_contra fun hne => ?_) (hce.trans h.2.symm)
    have hsub : ({a.1.1, b.1.1, hex.choose.1.1} : Finset _) ⊆
        T.toPolyhedral.tetraComplex.tetsAt (a.1.face a.2).1 := by
      refine Finset.insert_subset (mem_tetsAt_face T a) (Finset.insert_subset
        ?_ (Finset.singleton_subset_iff.2 ?_))
      · have := mem_tetsAt_face T b
        rwa [h.2] at this
      · have := mem_tetsAt_face T hex.choose
        rwa [hce] at this
    have h3 : ({a.1.1, b.1.1, hex.choose.1.1} : Finset _).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, fun e => h.1 (Subtype.ext e.symm),
        fun e => hc (Subtype.ext e.symm), fun e => hne (Subtype.ext e.symm), rfl⟩
    have hle := Finset.card_le_card hsub
    rw [h3, T.card_tetsAt_eq_ite (a.1.face a.2).2.1 (a.1.face a.2).2.2] at hle
    split_ifs at hle <;> omega

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A point with one coordinate zero at most is zero at one vertex only. -/
theorem eq_of_apply_eq_zero {y : stdSimplex ℝ (Fin 4)}
    (h : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {i j : Fin 4} (hi : y i = 0)
    (hj : y j = 0) : i = j :=
  Finset.card_le_one.1 h i (by simp [hi]) j (by simp [hj])

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The coordinates of equal points of tetrahedra. -/
theorem coe_map_eq_of_toSingular_eq {s s' : T.Simplex 3} {y y' : stdSimplex ℝ (Fin 4)}
    (h : s.toSingular y = s'.toSingular y') :
    (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) = stdSimplex.map s'.vertex y' :=
  congrArg (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ))
    (T.toHomeomorph.injective h)

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem eq_of_map_eq {s : T.Simplex 3} {y y' : stdSimplex ℝ (Fin 4)}
    (h : (stdSimplex.map s.vertex y : Fin T.numVertices → ℝ) = stdSimplex.map s.vertex y') :
    y = y' := Subtype.ext (funext fun i => by
  exact ((s.map_apply_vertex y i).symm.trans (congrFun h _)).trans (s.map_apply_vertex y' i))

/-- Equal points in open tetrahedra and open faces are joined by a partner. -/
theorem eq_or_partner_of_toSingular_eq {s s' : T.Simplex 3} {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1)
    (h : s.toSingular y = s'.toSingular y') :
    (s = s' ∧ y = y') ∨ ∃ j j', partner T (s, j) = some (s', j') ∧ y j = 0 ∧ y' j' = 0 ∧
      ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
  classical
  have e := coe_map_eq_of_toSingular_eq T h
  by_cases hs : s = s'
  · subst hs
    exact Or.inl ⟨rfl, eq_of_map_eq T e⟩
  right
  have hsupp : ∀ i, y i ≠ 0 → s.vertex i ∈ s'.1 := fun i hi => by_contra fun hn => hi <| by
    rw [← s.map_apply_vertex y i, e, s'.map_apply_of_notMem y' hn]
  obtain ⟨j, hj⟩ : ∃ j, y j = 0 := by
    by_contra hne
    push Not at hne
    refine hs (Subtype.ext (Finset.eq_of_subset_of_card_le (fun v hv => ?_)
      (le_of_eq (s'.2.2.trans s.2.2.symm))))
    obtain ⟨i, rfl⟩ : v ∈ Set.range s.vertex := by
      show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hv
    exact hsupp i (hne i)
  have hne : ∀ i, i ≠ j → y i ≠ 0 := fun i hi h0 => hi (eq_of_apply_eq_zero hy h0 hj)
  have hsub : (s.face j).1 ⊆ s'.1 := fun v hv => by
    obtain ⟨hvj, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨i, rfl⟩ : v ∈ Set.range s.vertex := by
      show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hv
    exact hsupp i (hne i fun e => hvj (congrArg s.vertex e))
  obtain ⟨b, hb, hface⟩ := exists_tetFace_of_mem_tetsAt T (t := s.face j) (q := s'.1)
    (Finset.mem_filter.2 ⟨T.toPolyhedral.mem_tets.2 ⟨s'.2.1, s'.2.2⟩, hsub⟩)
  obtain ⟨b, j'⟩ := b
  obtain rfl : b = s' := Subtype.ext hb
  have hv : ∀ i, b.vertex (j'.succAbove i) = s.vertex (j.succAbove i) := fun i => by
    rw [← b.vertex_face j' i, hface, s.vertex_face j i]
  refine ⟨j, j', (partner_eq_some_iff T _ _).2 ⟨fun e => hs e.symm, hface⟩, hj, ?_, fun i => ?_⟩
  · rw [← b.map_apply_vertex y' j', ← e]
    by_contra h0
    obtain ⟨i, hi, hyi⟩ := (s.map_ne_zero_iff y).1 h0
    have hmem : s.vertex i ∈ (b.face j').1 := hface ▸ Finset.mem_erase.2
      ⟨fun e => hyi (s.vertex.injective e ▸ hj), Finset.orderEmbOfFin_mem s.1 s.2.2 i⟩
    exact (Finset.mem_erase.1 hmem).1 hi
  · rw [← s.map_apply_vertex y, e, ← hv i, b.map_apply_vertex]

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A point with non-negative coordinates of sum one is inside the face of its support. -/
theorem mem_openFace_support {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ stdSimplex ℝ (Fin n)) :
    x ∈ Canon.openFace ((Finset.univ.filter fun v => x v ≠ 0).map Canon.unitVertex) := by
  classical
  refine ⟨fun w => ∑ v, if Canon.unitVertex v = w then x v else 0, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hw
    simpa [Finset.sum_ite_eq'] using
      lt_of_le_of_ne (hx.1 v) (Ne.symm (Finset.mem_filter.1 hv).2)
  · rw [Finset.sum_map]
    simpa [Finset.sum_filter_ne_zero] using hx.2
  · funext u
    rw [Finset.sum_map]
    simp only [Finset.sum_apply, Pi.smul_apply, Canon.unitVertex_apply, smul_eq_mul,
      EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_filter]
    by_cases hu : x u = 0
    · rw [hu]
      exact Finset.sum_eq_zero fun v _ => by aesop
    · rw [Finset.sum_eq_single u (fun v _ hv => by aesop) (by simp)]
      simp [hu]

/-- The points of open tetrahedra and open faces on the boundary are in the open boundary
triangles. -/
theorem toSingular_mem_boundary_iff (s : T.Simplex 3) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    s.toSingular y ∈ (𝓡∂ 3).boundary M ↔ ∃ j, y j = 0 ∧ partner T (s, j) = none := by
  classical
  have hX := T.isPLManifoldSet_toPolyhedral
  let p : T.complex.stdRealization := ⟨_, T.complex.map_mem_realization s.vertex s.2.1
    (Finset.orderEmbOfFin_mem _ _) y⟩
  have hp : s.toSingular y = T.toHomeomorph p := rfl
  rw [hp]
  constructor
  · intro hb
    have hsupp : (Finset.univ.filter fun v => (p : Fin T.numVertices → ℝ) v ≠ 0) ⊆ s.1 :=
      fun v hv => by_contra fun hn => (Finset.mem_filter.1 hv).2 (s.map_apply_of_notMem y hn)
    have hne : (Finset.univ.filter fun v => (p : Fin T.numVertices → ℝ) v ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
      have h1 : ∑ v, (p : Fin T.numVertices → ℝ) v = 1 := (stdSimplex.map s.vertex y).2.2
      simp [fun v => not_not.1 (hemp (Finset.mem_univ v))] at h1
    obtain ⟨F, hF, hsub⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset hX
      (T.down_closed _ s.2.1 _ hsupp hne) (mem_openFace_support (stdSimplex.map s.vertex y).2)
      ((T.mem_plBoundary_toPolyhedral_iff p).2 hb)
    obtain ⟨hFf, hF3⟩ := (Canon.Triangulation.mem_triangles_iff hX).1 hF.1
    obtain ⟨j, hj⟩ : ∃ j, y j = 0 := by
      by_contra hn
      push Not at hn
      have hle : s.1 ⊆ F := fun v hv => by
        obtain ⟨i, rfl⟩ : v ∈ Set.range s.vertex := by
          show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.2 hv
        exact hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (s.map_ne_zero_iff y).2 ⟨i, rfl, hn i⟩⟩)
      have := Finset.card_le_card hle
      have := s.2.2
      omega
    have hFeq : (s.face j).1 = F := by
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hF3, (s.face j).2.2])
      obtain ⟨hvj, hv⟩ := Finset.mem_erase.1 hv
      obtain ⟨i, rfl⟩ : v ∈ Set.range s.vertex := by
        show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 hv
      exact hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, (s.map_ne_zero_iff y).2
        ⟨i, rfl, fun h0 => hvj (congrArg s.vertex (eq_of_apply_eq_zero hy h0 hj))⟩⟩)
    refine ⟨j, hj, (partner_eq_none_iff T _).2 ((T.mem_plBoundary_toPolyhedral_iff _).1 ?_)⟩
    exact Canon.Triangulation.closedSimplex_subset_plBoundary hX hF
      (hFeq ▸ barycentre_mem_closedFace (T.nonempty_of_mem _ (s.face j).2.1))
  · rintro ⟨j, hj, hnone⟩
    have hb := (partner_eq_none_iff T _).1 hnone
    obtain ⟨F, hF, hsub⟩ := Canon.Triangulation.exists_isBoundaryTriangle_superset hX
      (s.face j).2.1 (T.barycentreCoord_mem_openFace (s.face j).2.1)
      ((T.mem_plBoundary_toPolyhedral_iff _).2 hb)
    refine (T.mem_plBoundary_toPolyhedral_iff p).1
      (Canon.Triangulation.closedSimplex_subset_plBoundary hX hF ?_)
    refine ⟨(stdSimplex.map s.vertex y).2, fun v hv => ?_⟩
    by_contra h0
    obtain ⟨i, rfl, hi⟩ := (s.map_ne_zero_iff y).1 h0
    exact hv (hsub (Finset.mem_erase.2
      ⟨fun e => hi (s.vertex.injective e ▸ hj), Finset.orderEmbOfFin_mem s.1 s.2.2 i⟩))

/-- The system of a triangulation with signs whose chain has its boundary in that of the
manifold; a tetrahedron is of the orientation of the model when its sign is negative. -/
def ofTriangulation (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary M 3 (T.signedChain ε) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 2) :
    TetraSystem M ((𝓡∂ 3).boundary M) :=
  let e := Fintype.equivFin (T.Simplex 3)
  { card := Fintype.card (T.Simplex 3)
    cell := fun t => (e.symm t).toSingular
    positive := fun t => ε (e.symm t) == -1
    mate := fun a => (partner T (e.symm a.1, a.2)).map fun b => (e b.1, b.2)
    mate_symm := fun a b h => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hne, he⟩ := (partner_eq_some_iff T _ _).1 hc
      simp only [Equiv.symm_apply_apply]
      rw [(partner_eq_some_iff T c (e.symm a.1, a.2)).2 ⟨Ne.symm hne, he.symm⟩]
      simp
    mate_ne := fun a h => by
      obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.1 h
      exact ((partner_eq_some_iff T _ _).1 hc).1 (e.symm_apply_apply c.1 ▸ congrArg e.symm
        (congrArg Prod.fst he))
    cell_face := fun a b h q => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      have hface := ((partner_eq_some_iff T _ _).1 hc).2
      simp only [Equiv.symm_apply_apply]
      have key : stdSimplex.map (e.symm a.1).vertex (stdSimplex.map a.2.succAbove q) =
          stdSimplex.map c.1.vertex (stdSimplex.map c.2.succAbove q) := by
        rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
        refine congrArg (fun f => stdSimplex.map f q) (funext fun i => ?_)
        exact ((e.symm a.1).vertex_face a.2 i).symm.trans
          ((congrArg (fun t : T.Simplex 2 => t.vertex i) hface.symm).trans (c.1.vertex_face c.2 i))
      exact congrArg T.toHomeomorph (Subtype.ext (congrArg
        (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ)) key))
    direction := fun a b h => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hne, hface⟩ := (partner_eq_some_iff T _ _).1 hc
      have key := T.neg_one_pow_mul_add_eq_zero_of_boundary_mem ε hε (i := a.2) (i' := c.2)
        (Ne.symm hne) (congrArg Subtype.val hface).symm
      simp only [Equiv.symm_apply_apply]
      obtain ⟨s, j⟩ := c
      obtain ⟨t, i⟩ := a
      rcases Int.units_eq_one_or (ε (e.symm t)) with h₁ | h₁ <;>
        rcases Int.units_eq_one_or (ε s) with h₂ | h₂ <;>
        simp only [h₁, h₂] at key ⊢ <;>
        fin_cases i <;> fin_cases j <;> simp_all [DualModel.isUpper]
    cell_injective := fun t t' y y' hy h => by
      rcases eq_or_partner_of_toSingular_eq T hy h with ⟨hs, hy'⟩ | ⟨j, j', hp, hj, hj', hc⟩
      · exact Or.inl ⟨e.symm.injective hs, hy'⟩
      · refine Or.inr ⟨j, j', ?_, hj, hj', hc⟩
        simp [hp]
    cell_surjective := fun p => by
      obtain ⟨z, rfl⟩ := T.toHomeomorph.surjective p
      obtain ⟨f, hf, hz⟩ := Set.mem_iUnion₂.1 z.2
      obtain ⟨q, hq, hfq, hq4⟩ := T.exists_tetrahedron_superset hf
      let s : T.Simplex 3 := ⟨q, hq, hq4⟩
      let y : Fin 4 → ℝ := fun i => (z : Fin T.numVertices → ℝ) (s.vertex i)
      have hsum : ∑ i, y i = 1 := by
        refine Eq.trans ?_ hz.1.2
        show ∑ i, (z : Fin T.numVertices → ℝ) (s.1.orderEmbOfFin s.2.2 i) = _
        rw [← Finset.sum_image (f := (z : Fin T.numVertices → ℝ))
          (fun _ _ _ _ h => (s.1.orderEmbOfFin s.2.2).injective h),
          Finset.image_orderEmbOfFin_univ]
        exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv =>
          hz.2 v fun h => hv (hfq h)
      refine ⟨e s, ⟨y, fun i => hz.1.1 _, hsum⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
      show (stdSimplex.map s.vertex _ : Fin T.numVertices → ℝ) v = _
      by_cases hv : v ∈ s.1
      · obtain ⟨i, rfl⟩ : v ∈ Set.range s.vertex := by
          show v ∈ Set.range (s.1.orderEmbOfFin s.2.2)
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.2 hv
        exact s.map_apply_vertex _ i
      · rw [s.map_apply_of_notMem _ hv, hz.2 v fun h => hv (hfq h)]
    mem_boundary := fun t y hy => by
      refine (toSingular_mem_boundary_iff T _ y hy).trans (exists_congr fun j => and_congr_right
        fun _ => ?_)
      simp }

end DefectTQFT.TetraSystem

end

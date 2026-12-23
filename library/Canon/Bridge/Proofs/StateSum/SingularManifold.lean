import Canon.Lemmas.SimplicialComplex.Gluing
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Manifold.Triangulation

/-!
# Singular manifolds and oriented triangulations in the two parts of the library

`PreAbstractSimplicialComplex.IsSingularManifold` asks that links of edges are circles,
`Canon.SimplicialComplex.IsSingularManifold` that their graphs are connected and two-regular; on
complexes with finitely many vertices the two agree. An oriented triangulation whose complex is a
singular manifold is an oriented singular manifold ordered by the numbering of its vertices, and
conversely.

## Main results

* `AbstractSimplicialComplex.isSingularManifold_iff_other`
* `TriangulationB.Orientation.toOtherManifold`
* `Canon.OrientedSingularManifold.toTriangulationOrientation`
-/

universe w

open PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] [Finite V] (K : AbstractSimplicialComplex V)

omit [Finite V] in
/-- Adjacency in the link graph of a set is an edge of the link of the set. -/
theorem other_linkGraph_adj_iff {s : Finset V}
    (a b : Canon.SimplicialComplex.linkVertices K s) :
    (Canon.SimplicialComplex.linkGraph K s).Adj a b ↔
      (a : V) ≠ b ∧ {(a : V), (b : V)} ∈ (K.toPreAbstractSimplicialComplex.link s).faces := by
  have h : ∀ x y : V, insert x (insert y s) = {x, y} ∪ s := fun x y => by
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  rw [Canon.SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj, h, h, Finset.pair_comm (b : V),
    or_self, mem_faces_link, Ne, Ne, Subtype.coe_inj]
  exact and_congr_right fun _ => ⟨fun hf => ⟨Finset.insert_nonempty _ _,
    Finset.disjoint_insert_left.2 ⟨a.2.1, Finset.disjoint_singleton_left.2 b.2.1⟩, hf⟩,
    fun hf => hf.2.2⟩

/-- The two notions of a singular manifold agree on complexes with finitely many vertices. -/
theorem isSingularManifold_iff_other :
    K.toPreAbstractSimplicialComplex.IsSingularManifold ↔
      Canon.SimplicialComplex.IsSingularManifold K := by
  constructor
  · intro h
    have hvert : ∀ {s : Finset V} {v : V}, v ∈ (K.toPreAbstractSimplicialComplex.link s).vertices ↔
        v ∈ Canon.SimplicialComplex.linkVertices K s := fun {s v} => mem_vertices_link
    refine ⟨h.2.1, fun s hs hs2 => ?_, fun s hs hs2 v => ?_, fun s hs hs3 => ?_⟩
    · obtain ⟨t, ht, -⟩ := (h.2.2.1 s hs hs2).exists_edge
      obtain ⟨x, hx⟩ :=
        ((K.toPreAbstractSimplicialComplex.link s).isRelLowerSet_faces ht).1
      have hx' := hvert.1 (((K.toPreAbstractSimplicialComplex.link s).isRelLowerSet_faces ht).2
        (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))
      refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨x, hx'⟩, fun v => ?_⟩
      have key := (h.2.2.1 s hs hs2).mem_of_forall_edge
        {y | ∀ hy : y ∈ Canon.SimplicialComplex.linkVertices K s,
          (Canon.SimplicialComplex.linkGraph K s).Reachable ⟨x, hx'⟩ ⟨y, hy⟩}
        ⟨x, hvert.2 hx', fun _ => .refl _⟩ (fun a b hab ha hb => ?_) (hvert.2 v.2)
      · exact key v.2
      · have ha' := hvert.1 (((K.toPreAbstractSimplicialComplex.link s).isRelLowerSet_faces hab).2
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a _))
          (Finset.singleton_nonempty a))
        by_cases e : a = b
        · subst e; exact ha ha'
        · exact (ha ha').trans (SimpleGraph.Adj.reachable
            ((K.other_linkGraph_adj_iff ⟨a, ha'⟩ ⟨b, hb⟩).2 ⟨e, hab⟩))
    · obtain ⟨a, b, hab, hn⟩ := (h.2.2.1 s hs hs2).exists_two_neighbours (hvert.2 v.2)
      have hmem : ∀ w, (w = a ∨ w = b) → w ∈ Canon.SimplicialComplex.linkVertices K s :=
        fun w hw => hvert.1 (((K.toPreAbstractSimplicialComplex.link s).isRelLowerSet_faces
          ((hn w).2 hw).2).2 (by simp) (Finset.singleton_nonempty w))
      have hset : (Canon.SimplicialComplex.linkGraph K s).neighborSet v =
          {⟨a, hmem a (Or.inl rfl)⟩, ⟨b, hmem b (Or.inr rfl)⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborSet, K.other_linkGraph_adj_iff]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
        rw [← hn]
        exact and_congr_left fun _ => ne_comm
      rw [hset, Set.ncard_pair (fun e => hab (congrArg Subtype.val e))]
    · obtain ⟨a, b, hab, hl⟩ := isTwoPoints_iff.1 (h.2.2.2 s hs hs3)
      have hset : Canon.SimplicialComplex.linkVertices K s = {a, b} := by
        ext w
        rw [← hvert]
        show ({w} : Finset V) ∈ (K.toPreAbstractSimplicialComplex.link s).faces ↔ _
        rw [hl, Finset.singleton_inj, Finset.singleton_inj]
        rfl
      rw [hset, Set.ncard_pair hab]
  · intro h
    have := Fintype.ofFinite V
    have hfin : K.faces.Finite := Set.toFinite _
    refine ⟨hfin, h.card_le, fun s hs hs2 => ?_, fun s hs hs3 => ?_⟩
    · have hcard : ∀ t ∈ (K.toPreAbstractSimplicialComplex.link s).faces, t.card ≤ 2 := by
        intro t ht
        have h1 := h.card_le _ ht.2.2
        rw [Finset.card_union_of_disjoint ht.2.1, hs2] at h1
        omega
      have hc := h.edge_link_connected s hs hs2
      obtain ⟨x⟩ := hc.nonempty
      refine isCircle_of_two_neighbours (hfin.subset fun t ht => mem_faces_of_mem_faces_link ht)
        ⟨{x.1}, mem_vertices_link.2 x.2⟩ hcard (fun v hv => ?_) fun a b ha hb => ?_
      · obtain ⟨a, b, hab, hn⟩ := Set.ncard_eq_two.1
          (h.edge_link_degree s hs hs2 ⟨v, mem_vertices_link.1 hv⟩)
        refine ⟨a, b, fun e => hab (Subtype.ext e), fun w => ⟨fun ⟨hwv, hw⟩ => ?_, fun hw => ?_⟩⟩
        · have hw' : w ∈ Canon.SimplicialComplex.linkVertices K s :=
            mem_vertices_link.1 (((K.toPreAbstractSimplicialComplex.link s).isRelLowerSet_faces
              hw).2 (by simp) (Finset.singleton_nonempty w))
          have := Set.ext_iff.1 hn ⟨w, hw'⟩
          rw [SimpleGraph.mem_neighborSet, K.other_linkGraph_adj_iff] at this
          simpa [Subtype.ext_iff] using this.1 ⟨hwv.symm, hw⟩
        · have hadj : ∀ c : Canon.SimplicialComplex.linkVertices K s, (c = a ∨ c = b) →
              (c : V) ≠ v ∧ {v, (c : V)} ∈ (K.toPreAbstractSimplicialComplex.link s).faces := by
            intro c hc
            have hc' := (Set.ext_iff.1 hn c).2 (by simpa using hc)
            rw [SimpleGraph.mem_neighborSet, K.other_linkGraph_adj_iff] at hc'
            exact ⟨hc'.1.symm, hc'.2⟩
          rcases hw with rfl | rfl
          · exact hadj a (Or.inl rfl)
          · exact hadj b (Or.inr rfl)
      · have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1
          (hc.preconnected ⟨a, mem_vertices_link.1 ha⟩ ⟨b, mem_vertices_link.1 hb⟩)
        suffices H : ∀ c d, Relation.ReflTransGen (Canon.SimplicialComplex.linkGraph K s).Adj c d →
            Relation.ReflTransGen (fun u v : V => ({u, v} : Finset V) ∈
              (K.toPreAbstractSimplicialComplex.link s).faces) c.1 d.1 from H _ _ hr
        intro c d hcd
        induction hcd with
        | refl => exact .refl
        | @tail u v _ huv ih => exact ih.tail ((K.other_linkGraph_adj_iff u v).1 huv).2
    · obtain ⟨a, b, hab, hl⟩ := Set.ncard_eq_two.1 (h.triangle_link s hs hs3)
      refine isTwoPoints_iff.2 ⟨a, b, hab, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
      · have h1 := h.card_le _ ht.2.2
        rw [Finset.card_union_of_disjoint ht.2.1, hs3] at h1
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.1
          (show t.card = 1 by have := Finset.card_pos.2 ht.1; omega)
        simpa using (Set.ext_iff.1 hl x).1 (mem_vertices_link.1 ht)
      · obtain ⟨x, rfl, hx⟩ : ∃ x, t = {x} ∧ (x = a ∨ x = b) := by
          rcases ht with rfl | rfl
          · exact ⟨a, rfl, Or.inl rfl⟩
          · exact ⟨b, rfl, Or.inr rfl⟩
        exact mem_vertices_link.2 ((Set.ext_iff.1 hl x).2 (by simpa using hx))

end AbstractSimplicialComplex

namespace TriangulationB

variable {X : Type w} [TopologicalSpace X] {T : TriangulationB X}

/-- The numbering of the vertices orders the simplices of a triangulation. -/
def toOtherOrdered (T : TriangulationB X) :
    Canon.OrderedSimplicialComplex (Fin T.numVertices) where
  toAbstractSimplicialComplex := T.complex
  rel v w := v < w ∧ {v, w} ∈ T.faces
  mem_of_rel h := h.2
  rel_irrefl v h := lt_irrefl v h.1
  rel_trans hs _ hu _ _ _ hw huv hvw := ⟨huv.1.trans hvw.1,
    (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
  rel_or_rel hs _ hv _ hw hne := hne.lt_or_gt.imp
    (fun h => ⟨h, (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩)
    fun h => ⟨h, (T.complex.isRelLowerSet_faces hs).2
      (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)⟩

/-- The simplices of a triangulation are the increasing simplices of its ordered complex. -/
def otherSimplexEquiv (T : TriangulationB X) (d : ℕ) :
    T.toOtherOrdered.Simplex d ≃ T.Simplex d where
  toFun t := ⟨Finset.univ.image t.1, t.2.2, by
    rw [Finset.card_image_of_injective _ t.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := ⟨s.vertex, fun i j h => ⟨s.vertex.strictMono h,
    (T.complex.isRelLowerSet_faces s.2.1).2
      (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))
      (Finset.insert_nonempty _ _)⟩,
    (Finset.image_orderEmbOfFin_univ s.1 s.2.2).symm ▸ s.2.1⟩
  left_inv t := Subtype.ext (Finset.orderEmbOfFin_unique _
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    fun _ _ h => (t.2.1 _ _ h).1).symm
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 s.2.2)

/-- The increasing enumeration of a simplex is its vertex map. -/
theorem vertex_otherSimplexEquiv (T : TriangulationB X) {d : ℕ}
    (t : T.toOtherOrdered.Simplex d) : ⇑(T.otherSimplexEquiv d t).vertex = t.1 :=
  congrArg Subtype.val ((T.otherSimplexEquiv d).symm_apply_apply t)

/-- The oriented singular manifold of an oriented triangulation. -/
def Orientation.toOtherManifold (o : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    Canon.OrientedSingularManifold (Fin T.numVertices) where
  toOrderedSimplicialComplex := T.toOtherOrdered
  isSingularManifold := (AbstractSimplicialComplex.isSingularManifold_iff_other T.complex).1 hK
  sign t := o.sign (T.otherSimplexEquiv 3 t)
  sign_coherent t t' i j hne he := by
    have herase : (T.otherSimplexEquiv 3 t).1.erase ((T.otherSimplexEquiv 3 t).vertex i) =
        (T.otherSimplexEquiv 3 t').1.erase ((T.otherSimplexEquiv 3 t').vertex j) := by
      rw [vertex_otherSimplexEquiv, vertex_otherSimplexEquiv]
      exact ((t.vertices_face i).symm.trans
        (congrArg Canon.OrderedSimplicialComplex.Simplex.vertices he)).trans (t'.vertices_face j)
    have h := o.neg_one_pow_mul_sign_add_eq_zero hK
      (fun e => hne ((T.otherSimplexEquiv 3).injective e)) herase
    refine Units.ext ?_
    push_cast
    linarith

/-- An ordering is positive exactly when its tetrahedron has sign one. -/
theorem Orientation.mem_positiveOrderings_iff_other (o : T.Orientation 3)
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (t : (o.toOtherManifold hK).Simplex 3) :
    t.1 ∈ o.positiveOrderings ↔ (o.toOtherManifold hK).sign t = 1 := by
  have h := o.vertex_comp_mem_positiveOrderings_iff (T.otherSimplexEquiv 3 t) 1
  rw [Equiv.Perm.coe_one, Function.comp_id,
    show ⇑(T.otherSimplexEquiv 3 t).vertex = t.1 from T.vertex_otherSimplexEquiv t, map_one] at h
  exact h.trans eq_comm

end TriangulationB

namespace Canon.OrientedSingularManifold

variable {X : Type w} [TopologicalSpace X] {n : ℕ} (S : Canon.OrientedSingularManifold (Fin n))
  (e : Canon.geometricRealization S.toAbstractSimplicialComplex ≃ₜ X)

/-- The triangulation given by a homeomorphism from the realisation of a singular manifold. -/
abbrev toTriangulation : TriangulationB X :=
  TriangulationB.ofHomeomorph S.toAbstractSimplicialComplex e

/-- The increasing enumeration of a simplex is the vertex map of the triangulation. -/
theorem vertex_eq (hrel : ∀ v w, S.rel v w → v < w) {d : ℕ} (t : S.Simplex d)
    (s : (S.toTriangulation e).Simplex d) (hs : s.1 = t.vertices) : ⇑s.vertex = t.1 :=
  (Finset.orderEmbOfFin_unique _ (fun i => hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    fun _ _ h => hrel _ _ (t.2.1 _ _ h)).symm

/-- The orientation of the triangulation given by the signs of a manifold ordered by its
numbering. -/
noncomputable def toTriangulationOrientation (hrel : ∀ v w, S.rel v w → v < w) :
    (S.toTriangulation e).Orientation 3 where
  sign s := S.sign (OrderedSimplicialComplex.exists_simplex
    (K := S.toOrderedSimplicialComplex) s.2.1 s.2.2).choose
  boundary_eq_zero f hf := by
    classical
    rw [finsum_eq_sum_of_fintype]
    let φ : (S.toTriangulation e).Simplex 3 → S.Simplex 3 := fun s =>
      (OrderedSimplicialComplex.exists_simplex (K := S.toOrderedSimplicialComplex) s.2.1
        s.2.2).choose
    have hφ : ∀ s, (φ s).vertices = s.1 := fun s => (OrderedSimplicialComplex.exists_simplex
      (K := S.toOrderedSimplicialComplex) s.2.1 s.2.2).choose_spec
    have hφb : Function.Bijective φ :=
      ⟨fun a b h => Subtype.ext (by rw [← hφ a, ← hφ b, h]), fun t =>
        ⟨⟨t.vertices, t.2.2, t.card_vertices⟩,
          OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (hφ _)⟩⟩
    have hsum : ∀ s : (S.toTriangulation e).Simplex 3, ∀ i : Fin 4,
        (if s.1.erase (s.vertex i) = f then (-1) ^ (i : ℕ) * (S.sign (φ s) : ℤ) else 0) =
          if ((φ s).face i).vertices = f then ((S.inducedSign (φ s, i) : ℤˣ) : ℤ) else 0 := by
      intro s i
      rw [OrderedSimplicialComplex.Simplex.vertices_face, hφ,
        S.vertex_eq e hrel (φ s) s (hφ s).symm]
      simp [inducedSign, mul_comm]
    show ∑ s, ∑ i : Fin 4,
      (if s.1.erase (s.vertex i) = f then (-1) ^ (i : ℕ) * (S.sign (φ s) : ℤ) else 0) = 0
    simp_rw [hsum]
    rw [hφb.sum_comp fun t => ∑ i : Fin 4,
      if (t.face i).vertices = f then ((S.inducedSign (t, i) : ℤˣ) : ℤ) else 0]
    by_cases hf3 : f.card = 3
    · obtain ⟨τ, rfl⟩ := OrderedSimplicialComplex.exists_simplex
        (K := S.toOrderedSimplicialComplex) (n := 2) hf hf3
      obtain ⟨p, hp, hpu⟩ := S.existsUnique_coface τ 1
      obtain ⟨q, hq, hqu⟩ := S.existsUnique_coface τ (-1)
      rw [← Fintype.sum_prod_type' fun t i =>
        if (t.face i).vertices = τ.vertices then ((S.inducedSign (t, i) : ℤˣ) : ℤ) else 0]
      have hpq : p ≠ q := fun h => by
        rw [h, hq.2] at hp
        exact absurd hp.2 (by decide)
      rw [Finset.sum_eq_add p q hpq (fun r _ hr => if_neg fun h => ?_)
        (fun h => absurd (Finset.mem_univ p) h) fun h => absurd (Finset.mem_univ q) h,
        if_pos (by rw [hp.1]), if_pos (by rw [hq.1]), hp.2, hq.2]
      · simp
      · have hr' := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq h
        rcases Int.units_eq_one_or (S.inducedSign r) with hs | hs
        · exact hr.1 (hpu r ⟨hr', hs⟩)
        · exact hr.2 (hqu r ⟨hr', hs⟩)
    · exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => if_neg fun h =>
        hf3 (by rw [← h]; exact (t.face i).card_vertices)

/-- The sign of the triangulation orientation is the sign of the manifold. -/
theorem sign_toTriangulationOrientation (hrel : ∀ v w, S.rel v w → v < w) (t : S.Simplex 3) :
    (S.toTriangulationOrientation e hrel).sign ⟨t.vertices, t.2.2, t.card_vertices⟩ = S.sign t :=
  congrArg S.sign (OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    (OrderedSimplicialComplex.exists_simplex (K := S.toOrderedSimplicialComplex) t.2.2
      t.card_vertices).choose_spec)

/-- An ordering is positive for the triangulation exactly when its tetrahedron has sign one. -/
theorem mem_positiveOrderings_iff (hrel : ∀ v w, S.rel v w → v < w) (t : S.Simplex 3) :
    t.1 ∈ (S.toTriangulationOrientation e hrel).positiveOrderings ↔ S.sign t = 1 := by
  have h := (S.toTriangulationOrientation e hrel).vertex_comp_mem_positiveOrderings_iff
    ⟨t.vertices, t.2.2, t.card_vertices⟩ 1
  rw [Equiv.Perm.coe_one, Function.comp_id, S.vertex_eq e hrel t _ rfl, map_one,
    sign_toTriangulationOrientation] at h
  exact h.trans eq_comm

end Canon.OrientedSingularManifold

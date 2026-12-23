/-
The places of the factors of a graph glued along a boundary cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Gluing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.ClusterOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.OuterOrder

/-!
# The factors of a glued graph, the outer ones first

The factors of a graph glued along a cluster with boundary vertices are those of the outer graph,
followed by the internal factors of the cluster.

## Main definitions

* `BVBFV.ListSplit.outerUnits`, `BVBFV.ListSplit.clusterUnits`: the vertices of the two groups.
* `BVBFV.ListSplit.outerPlaceMap`, `BVBFV.ListSplit.innerPlaceMap`: the places in the whole graph.
* `BVBFV.ListSplit.glueSlots`: the places with a factor, outer ones first.
* `BVBFV.ListSplit.glueKey`: the keys of this order.

## Main results

* `BVBFV.ListSplit.glueSlots_perm`: these are all factors of the glued graph.
* `BVBFV.ListSplit.pairwise_glueKey`: their items follow the keys.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- Numbers listed through a change of their bound. -/
theorem map_finRange_cast {X : Type*} {a b : ℕ} (h : a = b) (f : Fin b → X) :
    (List.finRange b).map f = (List.finRange a).map fun p => f (Fin.cast h p) := by
  subst h
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The vertices outside the cluster. -/
def outerUnits : List (Fin K ⊕ Fin (boundaryCount G l)) :=
  ((List.finRange o).map fun i => Sum.inl (e (Sum.inr i))) ++
    (List.finRange (boundaryCount G R)).map fun b => Sum.inr (L.outer.vertex b)

/-- The vertices of the cluster. -/
def clusterUnits : List (Fin K ⊕ Fin (boundaryCount G l)) :=
  ((List.finRange a).map fun i => Sum.inl (e (Sum.inl i))) ++
    (List.finRange (boundaryCount G S)).map fun b => Sum.inr (L.inner.vertex b)

/-- The place of a vertex, those outside the cluster first. -/
def unitKey : Fin K ⊕ Fin (boundaryCount G l) → ℕ
  | Sum.inl v => (e.symm v).elim (fun i => o + boundaryCount G R + i.1) Fin.val
  | Sum.inr b => (L.vertexEquiv.symm b).elim (fun c => o + boundaryCount G R + a + c.1)
      fun c => o + c.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertex of the cluster with a number. -/
@[simp]
theorem vertexEquiv_symm_inner (b : Fin (boundaryCount G S)) :
    L.vertexEquiv.symm (L.inner.vertex b) = Sum.inl b :=
  L.vertexEquiv.symm_apply_apply (Sum.inl b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The other vertex with a number. -/
@[simp]
theorem vertexEquiv_symm_outer (b : Fin (boundaryCount G R)) :
    L.vertexEquiv.symm (L.outer.vertex b) = Sum.inr b :=
  L.vertexEquiv.symm_apply_apply (Sum.inr b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The places increase along the vertices, those outside the cluster first. -/
theorem pairwise_unitKey :
    (L.outerUnits e ++ L.clusterUnits e).Pairwise fun u u' => L.unitKey e u < L.unitKey e u' := by
  simp only [outerUnits, clusterUnits, List.pairwise_append, List.pairwise_map, List.mem_append,
    List.mem_map]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (List.pairwise_lt_finRange o).imp fun {a b} h => by simpa [unitKey] using h
  · exact (List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [unitKey] using h
  · rintro _ ⟨i, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp [unitKey]
    omega
  · exact (List.pairwise_lt_finRange a).imp fun {a b} h => by simpa [unitKey] using h
  · exact (List.pairwise_lt_finRange _).imp fun {a b} h => by simpa [unitKey] using h
  · rintro _ ⟨i, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp [unitKey]
    omega
  · rintro _ (⟨i, -, rfl⟩ | ⟨b, -, rfl⟩) _ (⟨i', -, rfl⟩ | ⟨b', -, rfl⟩) <;> simp [unitKey] <;> omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertices are those of the two groups. -/
theorem actionUnits_perm :
    (actionUnits G K l).Perm (L.outerUnits e ++ L.clusterUnits e) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.Nodup.of_map (L.unitKey e)
    (List.pairwise_map.2 ((L.pairwise_unitKey e).imp ne_of_lt)))).2 fun u => iff_of_true ?_ ?_
  · exact List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, by
        intro z hz z' hz'
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz'
        simp⟩
  · rcases u with v | b <;> simp [actionUnits]
  · rcases u with v | b
    · obtain ⟨i | i, rfl⟩ := e.surjective v <;> simp [outerUnits, clusterUnits]
    · obtain ⟨c | c, rfl⟩ := L.bijective_vertex.2 b <;> simp [outerUnits, clusterUnits]

variable (Q : L.InnerEdge e τ → Option (L.InnerEdge e τ))

/-- A place of the outer graph in the whole graph. -/
def outerPlaceMap :
    OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R → GraphSlot V G τ l
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (e (Sum.inr i)))
  | Sum.inl (Sum.inr b) => Sum.inl (Sum.inr (L.outer.vertex b))
  | Sum.inr c => Sum.inr (L.slotInsertion e Q c)

/-- A place of the cluster in the whole graph. -/
def innerPlaceMap : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S → GraphSlot V G τ l
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (e (Sum.inl i)))
  | Sum.inl (Sum.inr b) => Sum.inl (Sum.inr (L.inner.vertex b))
  | Sum.inr g => Sum.inr (L.innerInsertion e g)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of an item of the outer graph. -/
theorem slotItemDegree_outerPlaceMap
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    slotItemDegree (L.outerPlaceMap e Q z) = outerItemDegree (externalFields Q) z := by
  rcases z with (i | b) | c
  · rfl
  · simp only [outerPlaceMap, slotItemDegree, outerItemDegree, L.outer.blockAt_vertex]
  · simp only [outerPlaceMap, slotItemDegree, outerItemDegree, field_slotInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of an item of the cluster. -/
theorem slotItemDegree_innerPlaceMap (z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S) :
    slotItemDegree (L.innerPlaceMap e z) = slotItemDegree z := by
  rcases z with (i | b) | g
  · rfl
  · simp only [innerPlaceMap, slotItemDegree, L.inner.blockAt_vertex]
  · simp only [innerPlaceMap, slotItemDegree, VariableEmbedding.field_insertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The action of the outer vertices. -/
theorem flatMap_outerUnits :
    (L.outerUnits e).flatMap (unitBlock (τ := τ)) =
      (actionSlots V G (fun i => τ ((e ∘ Sum.inr) i)) R).map
        fun z => L.outerPlaceMap e Q (Sum.map id Sum.inr z) := by
  simp only [outerUnits, actionSlots, List.flatMap_append, List.flatMap_map, List.map_append,
    List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    simp only [unitBlock, bulkInsertions, List.map_cons, List.map_map]
    rfl
  · refine List.flatMap_congr fun b _ => ?_
    simp only [unitBlock, boundaryInsertions, List.map_cons, List.map_map]
    rw [map_finRange_cast (L.outer.length_blockAt_vertex b).symm]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The action of the cluster. -/
theorem flatMap_clusterUnits :
    (L.clusterUnits e).flatMap (unitBlock (τ := τ)) =
      (actionSlots V G (fun i => τ ((e ∘ Sum.inl) i)) S).map (L.innerPlaceMap e) := by
  simp only [clusterUnits, actionSlots, List.flatMap_append, List.flatMap_map, List.map_append,
    List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    simp only [unitBlock, bulkInsertions, List.map_cons, List.map_map]
    rfl
  · refine List.flatMap_congr fun b _ => ?_
    simp only [unitBlock, boundaryInsertions, List.map_cons, List.map_map]
    rw [map_finRange_cast (L.inner.length_blockAt_vertex b).symm]
    rfl

variable {Q} (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- The places of the factors of the glued graph, the outer ones first. -/
def glueSlots : List (GraphSlot V G τ l) :=
  (outerFactorSlots (externalFields Q) P').map (L.outerPlaceMap e Q) ++
    (subgraphFactorSlots Q).map (L.innerPlaceMap e)

open Classical in
/-- The key of an item with the outer factors first. -/
def glueKey : GraphSlot V G τ l → ℕ ⊕ₗ ℕ
  | Sum.inl (Sum.inl v) => (e.symm v).elim (fun i => toLex (Sum.inr i.1))
      fun i => toLex (Sum.inl i.1)
  | Sum.inl (Sum.inr b) => (L.vertexEquiv.symm b).elim (fun c => toLex (Sum.inr (a + c.1)))
      fun c => toLex (Sum.inl (o + c.1))
  | Sum.inr h => match (L.insertionEquiv e).symm h with
      | Sum.inl g =>
          if hg : Q g = none then
            toLex (Sum.inl (outerRank (externalFields Q) P'
              (Sum.inl ((externalEquiv Q).symm ⟨g, hg⟩))))
          else toLex (Sum.inr (subgraphKey Q (Sum.inr g)))
      | Sum.inr g => toLex (Sum.inl (outerRank (externalFields Q) P' (Sum.inr g)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The key of an item of the outer graph. -/
theorem glueKey_outer (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    L.glueKey e P' (L.outerPlaceMap e Q z) =
      toLex (Sum.inl (outerItemKey (externalFields Q) P' z)) := by
  rcases z with (i | b) | (i | g)
  · simp [glueKey, outerPlaceMap, outerItemKey]
  · simp [glueKey, outerPlaceMap, outerItemKey]
  · simp only [glueKey, outerPlaceMap, outerItemKey, slotInsertion, Sum.elim_inl,
      symm_innerInsertion]
    rw [dif_pos (externalEquiv Q i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  · simp [glueKey, outerPlaceMap, outerItemKey, slotInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The key of an internal item. -/
theorem glueKey_inner {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S}
    (hz : ∀ g, z = Sum.inr g → (Q g).isSome) :
    L.glueKey e P' (L.innerPlaceMap e z) = toLex (Sum.inr (subgraphKey Q z)) := by
  rcases z with (i | b) | g
  · simp [glueKey, innerPlaceMap, subgraphKey, slotKey]
  · simp [glueKey, innerPlaceMap, subgraphKey, slotKey]
  · have h := hz g rfl
    simp only [glueKey, innerPlaceMap, symm_innerInsertion]
    rw [dif_neg (by intro he; simp [he] at h)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of an internal factor are internal. -/
theorem isSome_of_mem_subgraphBlock (hQ : IsJoining V G _ S Q)
    {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S} (hz : z ∈ subgraphItems Q)
    {g : L.InnerEdge e τ} (hg : z = Sum.inr g) : (Q g).isSome := by
  subst hg
  obtain ⟨c, hc, hz⟩ := List.mem_flatMap.1 hz
  rcases c with v | g₀
  · simp [subgraphBlock] at hz
  · have hh : isInternalHead Q g₀ = true := inr_mem_subgraphFactorSlots.1 hc
    simp only [isInternalHead, Bool.and_eq_true] at hh
    obtain ⟨g₁, hg₁⟩ := Option.isSome_iff_exists.1 hh.1
    simp only [subgraphBlock, hg₁, Option.map_some, Option.toList_some, List.mem_cons,
      Sum.inr.injEq, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · simp [hg₁]
    · simp [(hQ g₀ g hg₁).1]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items at an outer factor. -/
theorem slotBlock_outerPlaceMap
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    slotBlock (L.glue e Q P') (L.outerPlaceMap e Q z) =
      (outerBlock P' z).map (L.outerPlaceMap e Q) := by
  rcases z with (i | b) | c
  · rfl
  · rfl
  · simp only [outerPlaceMap, slotBlock, outerBlock, glue_slotInsertion, List.map_cons]
    rcases P' c with c' | d <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items at an internal factor. -/
theorem slotBlock_innerPlaceMap {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S}
    (hz : z ∈ subgraphFactorSlots Q) :
    slotBlock (L.glue e Q P') (L.innerPlaceMap e z) =
      (subgraphBlock Q z).map (L.innerPlaceMap e) := by
  rcases z with (i | b) | g
  · rfl
  · rfl
  · have hh : isInternalHead Q g = true := inr_mem_subgraphFactorSlots.1 hz
    simp only [isInternalHead, Bool.and_eq_true] at hh
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hh.1
    simp only [innerPlaceMap, slotBlock, subgraphBlock, glue_internal L e hg, hg, List.map_cons]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of the factors of the glued graph. -/
theorem flatMap_glueSlots :
    (L.glueSlots e P').flatMap (slotBlock (L.glue e Q P')) =
      ((outerFactorSlots (externalFields Q) P').flatMap (outerBlock P')).map (L.outerPlaceMap e Q) ++
        (subgraphItems Q).map (L.innerPlaceMap e) := by
  simp only [glueSlots, subgraphItems, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  congr 1
  · exact List.flatMap_congr fun z _ => L.slotBlock_outerPlaceMap e P' z
  · exact List.flatMap_congr fun z hz => L.slotBlock_innerPlaceMap e P' hz

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors of the glued graph stand by the keys.** -/
theorem pairwise_glueKey (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') :
    ((L.glueSlots e P').flatMap (slotBlock (L.glue e Q P'))).Pairwise
      fun z z' => L.glueKey e P' z < L.glueKey e P' z' := by
  rw [L.flatMap_glueSlots e P', List.pairwise_append]
  refine ⟨List.pairwise_map.2 ((pairwise_outerItemKey hP').imp fun {z z'} h => ?_),
    List.pairwise_map.2 ((List.pairwise_append.1 (pairwise_subgraphKey hQ)).1.imp_of_mem
      fun {z z'} hz hz' h => ?_), fun x hx x' hx' => ?_⟩
  · rw [glueKey_outer, glueKey_outer, Sum.Lex.inl_lt_inl_iff]
    exact h
  · rw [L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz,
      L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz', Sum.Lex.inr_lt_inr_iff]
    exact h
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hx'
    rw [glueKey_outer, L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz']
    exact Sum.Lex.inl_lt_inr _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The glued graph has a factor at a slot where the outer one has. -/
theorem hasFactor_slotInsertion (c : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    HalfEdge.hasFactor (L.glue e Q P') (L.slotInsertion e Q c) =
      outerHasFactor (externalFields Q) P' c := by
  rw [HalfEdge.hasFactor, outerHasFactor, glue_slotInsertion, field_slotInsertion]
  rcases P' c with c' | d <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **These are the factors of the glued graph.** -/
theorem glueSlots_perm (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P') :
    (L.glueSlots e P').Perm (graphSlots V G τ l (L.glue e Q P')) := by
  have hnd : (L.glueSlots e P').Nodup := by
    refine List.Nodup.of_map (L.glueKey e P') (List.pairwise_map.2 ?_)
    have h := (List.pairwise_flatMap.1 (L.pairwise_glueKey e P' hQ hP')).2
    exact h.imp fun {z z'} hzz => (hzz z (by rcases z with v | g <;> simp [slotBlock]) z'
      (by rcases z' with v | g <;> simp [slotBlock])).ne
  have hgs : (graphSlots V G τ l (L.glue e Q P')).Nodup := by
    refine List.Nodup.append (List.Nodup.append ((List.nodup_finRange _).map
      (Sum.inl_injective.comp Sum.inl_injective)) ((List.nodup_finRange _).map
      (Sum.inl_injective.comp Sum.inr_injective)) ?_)
      ((nodup_insertionList.filter _).map Sum.inr_injective) ?_
    · intro z hz hz'
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hz
      obtain ⟨b, -, hb⟩ := List.mem_map.1 hz'
      simp at hb
    · intro z hz hz'
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hz'
      simp at hz
  refine (List.perm_ext_iff_of_nodup hnd hgs).2 fun z => ?_
  rcases z with (v | b) | h
  · refine iff_of_true ?_ (by simp [graphSlots])
    obtain ⟨i | i, rfl⟩ := e.surjective v
    · exact List.mem_append_right _ (List.mem_map.2
        ⟨Sum.inl (Sum.inl i), by simp [subgraphFactorSlots], rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2
        ⟨Sum.inl (Sum.inl i), inl_mem_outerFactorSlots _, rfl⟩)
  · refine iff_of_true ?_ (by simp [graphSlots])
    obtain ⟨c | c, rfl⟩ := L.bijective_vertex.2 b
    · exact List.mem_append_right _ (List.mem_map.2
        ⟨Sum.inl (Sum.inr c), by simp [subgraphFactorSlots], rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.2
        ⟨Sum.inl (Sum.inr c), inl_mem_outerFactorSlots _, rfl⟩)
  · have hgr : Sum.inr h ∈ graphSlots V G τ l (L.glue e Q P') ↔
        HalfEdge.hasFactor (L.glue e Q P') h = true := by
      simp [graphSlots, mem_insertionList]
    rw [hgr, glueSlots, List.mem_append, List.mem_map, List.mem_map]
    rcases L.slot_or_internal e Q h with ⟨c, rfl⟩ | ⟨g, g', rfl, hg⟩
    · rw [hasFactor_slotInsertion]
      refine ⟨?_, fun hc => Or.inl ⟨Sum.inr c, inr_mem_outerFactorSlots.2 hc, rfl⟩⟩
      rintro (⟨z, hz, hzz⟩ | ⟨z, hz, hzz⟩)
      · rcases z with (i | b) | c' <;> simp [outerPlaceMap] at hzz
        rw [L.injective_slotInsertion e hzz] at hz
        exact inr_mem_outerFactorSlots.1 hz
      · rcases z with (i | b) | g <;> simp [innerPlaceMap] at hzz
        have hh : isInternalHead Q g = true := inr_mem_subgraphFactorSlots.1 hz
        simp only [isInternalHead, Bool.and_eq_true] at hh
        obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hh.1
        exact absurd hzz.symm (L.slotInsertion_ne_internal e hg)
    · have hf : HalfEdge.hasFactor (L.glue e Q P') (L.innerInsertion e g) = g.field.isLeft := by
        rw [HalfEdge.hasFactor, glue_internal L e hg, VariableEmbedding.field_insertion]
        cases g.field <;> simp
      rw [hf]
      refine ⟨?_, fun hl => Or.inr ⟨Sum.inr g, ?_, rfl⟩⟩
      · rintro (⟨z, hz, hzz⟩ | ⟨z, hz, hzz⟩)
        · rcases z with (i | b) | c' <;> simp [outerPlaceMap] at hzz
          exact absurd hzz (L.slotInsertion_ne_internal e hg)
        · rcases z with (i | b) | g₀ <;> simp [innerPlaceMap] at hzz
          have := L.inner.injective_insertion (e.injective.comp Sum.inl_injective) hzz
          subst this
          have hh : isInternalHead Q g₀ = true := inr_mem_subgraphFactorSlots.1 hz
          simp only [isInternalHead, Bool.and_eq_true] at hh
          exact hh.2
      · simp [subgraphFactorSlots, mem_insertionList, isInternalHead, hg, hl]

end ListSplit

end BVBFV

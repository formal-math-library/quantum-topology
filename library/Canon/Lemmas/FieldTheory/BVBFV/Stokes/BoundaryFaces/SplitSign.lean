/-
The sign of a graph glued along a boundary cluster.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitSlots

/-!
# The sign of a glued graph

Sorting the action of a graph glued along a cluster into outer factors followed by internal ones
is sorting the vertices by groups, sorting the cluster as in `BVBFV.boundaryFaceForm`, moving its
internal items past its external insertions and sorting the outer graph.

## Main definitions

* `BVBFV.ListSplit.unitsSign`: the sign of the two groups of vertices.
* `BVBFV.externalTotal`: the degree of the external insertions.
* `BVBFV.outerActionSign`: the sign of sorting an outer graph.

## Main results

* `BVBFV.sortingSign_append_split`: the rule for groups.
* `BVBFV.ListSplit.sortingSign_glueKey`: **the sign of a glued graph.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

section Generic

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {J : Type*}

/-- Sorting a group behind others: first inside by a second key, then its low end is moved out. -/
theorem sortingSign_append_split (deg : J → ℤ) {f : J → α} {g : J → β} {O C I E : List J}
    (hC : C.Perm (I ++ E)) (hf : (C.map f).Nodup)
    (hg : (I ++ E).Pairwise fun a b => g a < g b) (hI : I.Pairwise fun a b => f a ≤ f b)
    (hOI : ∀ a ∈ O, ∀ b ∈ I, f a ≤ f b) (hIE : ∀ a ∈ I, ∀ b ∈ E, f b < f a) :
    sortingSign (keyed deg f (O ++ C)) =
      sortingSign (keyed deg g C) * ((I.map deg).sum * (E.map deg).sum).negOnePow *
        sortingSign (keyed deg f (O ++ E)) := by
  have e1 : sortingSign (keyed deg f C) =
      sortingSign (keyed deg g C) * sortingSign (keyed deg f (I ++ E)) :=
    sortingSign_perm deg hC hf
      ((hC.map g).nodup_iff.2 (List.pairwise_map.2 (hg.imp ne_of_lt))) (hg.imp fun h => h.le)
  have hk : ∀ (A : List J), degreeTotal (keyed deg f A) = (A.map deg).sum := fun A => by
    simp [degreeTotal, keyed, Function.comp_def]
  have e2 : sortingSign (keyed deg f (I ++ E)) =
      sortingSign (keyed deg f E) * ((I.map deg).sum * (E.map deg).sum).negOnePow := by
    rw [keyed, List.map_append, sortingSign_append, sortingSign_eq_one (List.pairwise_map.2 hI),
      one_mul, crossParity_eq_mul (fun x hx y hy => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hIE a ha b hb), hk, hk]
  have e3 : crossParity (keyed deg f O) (keyed deg f C) =
      crossParity (keyed deg f O) (keyed deg f E) := by
    rw [crossParity_perm_right (l₂ := keyed deg f (I ++ E)) (hC.map _),
      show keyed deg f (I ++ E) = keyed deg f I ++ keyed deg f E from List.map_append,
      crossParity_append_right, crossParity_eq_zero (fun x hx y hy => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        exact hOI a ha b hb), zero_add]
  simp only [keyed, List.map_append] at *
  rw [sortingSign_append, sortingSign_append (O.map _) (E.map _), e1, e2, e3]
  ac_rfl

end Generic

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A boundary vertex with its fields has the dimension of the boundary as its degree. -/
theorem unitDegree_inr {K : ℕ} {l : List (G.variables ι).Point} (b : Fin (boundaryCount G l)) :
    unitDegree (K := K) (Sum.inr b : Fin K ⊕ Fin (boundaryCount G l)) = (n : ℤ) := by
  simp only [unitDegree, compositeDegree]
  rcases (blockAt G l b).1 <;> simp <;> ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the whole action. -/
theorem sum_actionSlots {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point} :
    ((actionSlots V G τ l).map slotItemDegree).sum =
      (K : ℤ) * ((n : ℤ) + 1) + (boundaryCount G l : ℤ) * n := by
  rw [actionSlots_eq_flatMap, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  simp only [Function.comp_def, sum_unitBlock, actionUnits, List.map_append, List.map_map,
    List.sum_append, unitDegree_inr]
  simp [unitDegree]

/-- The total degree of the external insertions. -/
def externalTotal {a : ℕ} {τ : Fin a → V.Monomial} {S : List (G.variables ι).Point}
    (Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : ℤ :=
  ((externalInsertions V G τ S Q).map fun h => fieldDegree n h.field).sum

/-- The sign of sorting an outer graph into its factors. -/
def outerActionSign {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}
    (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length) : ℤˣ :=
  sortingSign (keyed (outerItemDegree w) (outerItemKey w P) outerActionSlots)

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The sign of bringing the vertices of the cluster behind the others. -/
def unitsSign : ℤˣ :=
  sortingSign (keyed unitDegree (L.unitKey e) (actionUnits G K l))

variable {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external items are the numbered slots. -/
theorem map_subgraphExternals :
    (subgraphExternals Q).map (L.innerPlaceMap e) =
      ((List.finRange (externalCount Q)).map fun i =>
        (Sum.inr (Sum.inl i) : OuterSlot V G (externalCount Q)
          (fun i => τ ((e ∘ Sum.inr) i)) R)).map (L.outerPlaceMap e Q) := by
  conv_lhs => rw [subgraphExternals, ← List.map_get_finRange (externalInsertions V G _ S Q)]
  simp only [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [innerPlaceMap, outerPlaceMap, slotInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the internal items. -/
theorem sum_subgraphItems (hQ : IsJoining V G _ S Q) :
    ((subgraphItems Q).map slotItemDegree).sum =
      (a : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n - externalTotal Q := by
  have h := ((subgraphItems_append_perm hQ).map slotItemDegree).sum_eq
  rw [sum_actionSlots, List.map_append, List.sum_append] at h
  have he : ((subgraphExternals Q).map slotItemDegree).sum = externalTotal Q := by
    simp [subgraphExternals, externalTotal, Function.comp_def, slotItemDegree]
  linarith

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of a glued graph** in the order of the outer factors and then the internal ones. -/
theorem sortingSign_glueKey (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    {P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
      (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length}
    (hP' : IsOuterGraph (externalFields Q) P') :
    sortingSign (keyed slotItemDegree (L.glueKey e P') (actionSlots V G τ l)) =
      L.unitsSign e *
        sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
          (collapsedRank V G _ S Q HalfEdge.position)) *
        (((a : ℤ) * ((n : ℤ) + 1) + (boundaryCount G S : ℤ) * n - externalTotal Q) *
          externalTotal Q).negOnePow *
        outerActionSign (externalFields Q) P' := by
  classical
  set OA := (actionSlots V G (fun i => τ ((e ∘ Sum.inr) i)) R).map
    fun z => L.outerPlaceMap e Q (Sum.map id Sum.inr z)
  set CA := (actionSlots V G (fun i => τ ((e ∘ Sum.inl) i)) S).map (L.innerPlaceMap e)
  set f := L.glueKey e P'
  have hblocks : (L.outerUnits e ++ L.clusterUnits e).flatMap (unitBlock (τ := τ)) = OA ++ CA := by
    rw [List.flatMap_append, L.flatMap_outerUnits e Q, L.flatMap_clusterUnits e]
  have hU := L.actionUnits_perm e
  have hperm : (actionSlots V G τ l).Perm (OA ++ CA) := by
    rw [actionSlots_eq_flatMap, ← hblocks]
    exact hU.flatMap_right _
  have hkeys : ((OA ++ CA).map f).Nodup :=
    ((((L.glueSlots_perm e P' hQ hP').flatMap_right _).trans
      (flatMap_slotBlock_perm (L.isGraph_glue e hS hQ hP'))).trans hperm).map f |>.nodup_iff.1
        (List.pairwise_map.2 ((L.pairwise_glueKey e P' hQ hP').imp ne_of_lt))
  have hC : CA.Perm ((subgraphItems Q).map (L.innerPlaceMap e) ++
      (subgraphExternals Q).map (L.innerPlaceMap e)) := by
    rw [← List.map_append]
    exact (subgraphItems_append_perm hQ).map _
  have hinj : Function.Injective (L.innerPlaceMap e (τ := τ)) := by
    rintro ((i | b) | g) ((i' | b') | g') h <;> simp [innerPlaceMap] at h ⊢
    · exact h
    · exact L.inner.strictMono_vertex.injective h
    · exact L.inner.injective_insertion (e.injective.comp Sum.inl_injective) h
  let gkey : GraphSlot V G τ l → ℕ := Function.extend (L.innerPlaceMap e) (subgraphKey Q) fun _ => 0
  have hg : ∀ z, gkey (L.innerPlaceMap e z) = subgraphKey Q z := fun z => hinj.extend_apply _ _ z
  rw [actionSlots_eq_flatMap, sortingSign_flatMap_perm slotItemDegree f (L.unitKey e) unitBlock hU
    (L.pairwise_unitKey e) (by rw [hblocks]; exact hperm.nodup_iff.1 nodup_actionSlots)
    (by rw [hblocks]; exact hkeys), hblocks,
    show (fun u : Fin K ⊕ Fin (boundaryCount G l) =>
      ((unitBlock (τ := τ) u).map slotItemDegree).sum) = unitDegree from funext sum_unitBlock,
    sortingSign_append_split slotItemDegree (f := f) (g := gkey) hC
      ((List.nodup_append.1 (List.map_append ▸ hkeys)).2.1) ?_ ?_ ?_ ?_]
  · rw [← mul_assoc, ← mul_assoc, unitsSign]
    congr 1
    · congr 1
      · congr 1
        rw [actionOrder_eq_keyed, keyed, List.map_map]
        exact congrArg sortingSign (List.map_congr_left fun z _ => by
          simp only [Function.comp_apply, slotItemDegree_innerPlaceMap, hg])
      · congr 2
        · rw [List.map_map]
          simp only [Function.comp_def, slotItemDegree_innerPlaceMap]
          exact L.sum_subgraphItems e hQ
        · rw [List.map_map]
          simp only [Function.comp_def, slotItemDegree_innerPlaceMap]
          simp [subgraphExternals, externalTotal, Function.comp_def, slotItemDegree]
    · rw [show OA ++ (subgraphExternals Q).map (L.innerPlaceMap e) =
          (outerActionSlots (τ' := fun i => τ ((e ∘ Sum.inr) i)) (r := externalCount Q)).map
            (L.outerPlaceMap e Q) by
        rw [L.map_subgraphExternals e, outerActionSlots, List.map_append, List.map_map,
          List.map_map]
        rfl, outerActionSign]
      simp only [keyed, List.map_map, Function.comp_def, slotItemDegree_outerPlaceMap]
      exact sortingSign_congr_key (outerItemDegree (externalFields Q))
        (f := fun z => f (L.outerPlaceMap e Q z)) (g := outerItemKey (externalFields Q) P') _
        fun z _ z' _ => by
          simp only [f, glueKey_outer, Sum.Lex.inl_lt_inl_iff]
  · rw [← List.map_append]
    exact List.pairwise_map.2 ((pairwise_subgraphKey hQ).imp fun {z z'} h => by rwa [hg, hg])
  · refine List.pairwise_map.2 (((List.pairwise_append.1 (pairwise_subgraphKey hQ)).1).imp_of_mem
      fun {z z'} hz hz' h => ?_)
    simp only [f]
    rw [L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz,
      L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz',
      Sum.Lex.inr_le_inr_iff]
    exact h.le
  · intro x hx y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hy
    simp only [f]
    rw [glueKey_outer, L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz']
    exact (Sum.Lex.inl_lt_inr _ _).le
  · intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [L.map_subgraphExternals e] at hy
    obtain ⟨z', -, rfl⟩ := List.mem_map.1 hy
    simp only [f]
    rw [glueKey_outer, L.glueKey_inner e P' fun g => L.isSome_of_mem_subgraphBlock e hQ hz]
    exact Sum.Lex.inl_lt_inr _ _

end ListSplit

end BVBFV

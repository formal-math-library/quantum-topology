/-
Graphs with one composite field put first.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitTotal

/-!
# Graphs with a composite field in front

A graph on a list that begins with a composite field is an outer graph on the other variables and
the insertions of the first one, numbered in their order, and the sign of its integrand is
`BVBFV.outerProductSign`.

## Main results

* `BVBFV.ListSplit.graphIntegrand_glue`: the integrand of a glued graph, outer factors first.
* `BVBFV.sum_graphs_cons`: a sum over graphs with a composite field in front.
* `BVBFV.glueSign_cons`: **the sign with a composite field in front.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

namespace ListSplit

variable {S R l : List (G.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- The sign of the integrand of a glued graph with the outer factors first. -/
def glueSign : ℤˣ :=
  sortingSign (keyed slotItemDegree (L.glueKey e P') (actionSlots V G τ l)) *
    dataSign (configurationDimension n K (boundaryCount G l) : ℤ)
      ((L.glueSlots e P').map (slotData (L.glue e Q P')))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand of a glued graph**, its outer factors first. -/
theorem graphIntegrand_glue (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (K * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n K (boundaryCount G l)) :
    graphIntegrand V G τ l (L.glue e Q P') x y w =
      (((L.glueSign e P' : ℤˣ) : ℤ) : ℂ) *
        (wedgeValue ((L.glueSlots e P').map (slotHom (L.glue e Q P') x y)) w : ℂ) := by
  have h := graphIntegrand_eq_signedProduct (L.isGraph_glue e hS hQ hP') hdeg (L.glueKey e P')
    (L.glueSlots_perm e P' hQ hP') (L.pairwise_glueKey e P' hQ hP') x y w
    (K * (n + 1) + boundaryCount G l * n)
  simp only [signedProduct, List.map_map, parameterSign_eq_dataSign] at h
  rw [graphIntegrand, parameterSign_eq_dataSign]
  have e1 : ∀ (z z' : ℤˣ) (r : ℝ),
      ((((z * z' : ℤˣ) : ℤ) : ℂ)) * (r : ℂ) = ((signValue z * (signValue z' * r) : ℝ) : ℂ) := by
    intro z z' r
    simp [signValue]
    ring
  rw [e1, h, glueSign, e1]
  rfl

end ListSplit

variable {x₀ : (G.variables ι).Point} {R : List (G.variables ι).Point} {inA : Bool} {J : List ι}

/-- The vertices of no cluster and the others. -/
abbrev noCluster (o : ℕ) : Fin 0 ⊕ Fin o ≃ Fin o :=
  Equiv.emptySum (Fin 0) (Fin o)

variable (hb : CompositeIndex.block? x₀.1 = some (inA, J))

include hb

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A single composite field has its place as its only vertex. -/
theorem boundaryPositions_single : boundaryPositions G [x₀] = [0] := by
  show ([0] : List (Fin [x₀].length)).filter _ = [0]
  simp [hb]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A single composite field gives one vertex. -/
theorem boundaryCount_single : boundaryCount G [x₀] = 1 := by
  rw [boundaryCount, boundaryPositions_single hb]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The word of the vertex of a single composite field. -/
theorem blockAt_single (b : Fin (boundaryCount G [x₀])) : blockAt G [x₀] b = (inA, J) := by
  have h : (boundaryPositions G [x₀]).get b = 0 :=
    Subsingleton.elim (α := Fin 1) _ _
  rw [blockAt, h]
  show (CompositeIndex.block? x₀.1).getD (true, []) = _
  rw [hb]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions of a single composite field, with no bulk vertex, have fields of one side. -/
theorem field_single {τ₀ : Fin 0 → V.Monomial} (h : HalfEdge V G τ₀ [x₀]) :
    ∃ i, h.field = if inA then Sum.inr i else Sum.inl i := by
  rcases h with h | ⟨b, p⟩
  · exact h.1.elim0
  · simp only [HalfEdge.field]
    refine ⟨(blockAt G [x₀] b).2.get p, ?_⟩
    rw [show (blockAt G [x₀] b).1 = inA from congrArg Prod.fst (blockAt_single hb b)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions of a single composite field are all external. -/
theorem isJoining_single {τ₀ : Fin 0 → V.Monomial}
    {Q : HalfEdge V G τ₀ [x₀] → Option (HalfEdge V G τ₀ [x₀])}
    (hQ : IsJoining V G τ₀ [x₀] Q) : Q = fun _ => none := by
  funext h
  cases hq : Q h with
  | none => rfl
  | some h' =>
    obtain ⟨-, hf, -⟩ := hQ h h' hq
    obtain ⟨i, hi⟩ := field_single hb h
    obtain ⟨i', hi'⟩ := field_single hb h'
    rcases hf with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩ <;> rw [hi] at h1 <;> rw [hi'] at h2 <;>
      cases inA <;> simp at h1 h2

variable {o : ℕ} {τ : Fin o → V.Monomial}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions of the first field are those of its word. -/
theorem externals_single {τ₀ : Fin 0 → V.Monomial} :
    (externalInsertions V G τ₀ [x₀] fun _ => none).map HalfEdge.field =
      J.map fun i => if inA then Sum.inr i else Sum.inl i := by
  simp only [externalInsertions, Option.isNone_none, List.filter_true, insertionList,
    List.map_append, List.map_flatMap]
  rw [show (List.finRange 0) = [] from rfl, List.flatMap_nil, List.nil_append]
  have h1 : ∀ b : Fin (boundaryCount G [x₀]),
      (boundaryInsertions V G τ₀ [x₀] b).map HalfEdge.field =
        (blockAt G [x₀] b).2.map fun i =>
          if (blockAt G [x₀] b).1 then Sum.inr i else Sum.inl i := by
    intro b
    conv_rhs => rw [← List.map_get_finRange (blockAt G [x₀] b).2]
    simp only [boundaryInsertions, List.map_map]
    rfl
  simp only [h1, blockAt_single hb]
  rw [List.flatMap, List.map_const', List.length_finRange, boundaryCount_single hb]
  simp

variable {A : Type*} [AddCommMonoid A]

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A sum over graphs with a composite field in front** is one over outer graphs. -/
theorem sum_graphs_cons
    (F : (HalfEdge V G τ (x₀ :: R) → HalfEdge V G τ (x₀ :: R) ⊕ Fin (x₀ :: R).length) → A) :
    ∑ P ∈ Finset.univ.filter (IsGraph V G τ (x₀ :: R)), F P =
      ∑ P' ∈ Finset.univ.filter
          (IsOuterGraph (τ' := fun i => τ ((noCluster o ∘ Sum.inr) i)) (l := R)
            (externalFields fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)),
        F ((ListSplit.cons x₀ R).glue (noCluster o) (fun _ => none) P') := by
  rw [(ListSplit.cons x₀ R).sum_graphs (noCluster o) (fun c => by
    rw [show [x₀].get c = x₀ from List.mem_singleton.1 (List.get_mem [x₀] c), hb]; rfl) F]
  refine Finset.sum_eq_single (fun _ => none) (fun Q hQ hne => ?_) fun h => ?_
  · exact absurd (isJoining_single hb (Finset.mem_filter.1 hQ).2) hne
  · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ e => by simp at e⟩) h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign with a composite field in front.** -/
theorem glueSign_cons {q : ℕ} (hq : variableFormDegree G x₀.1 = q)
    {Q : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ →
      Option ((ListSplit.cons x₀ R).InnerEdge (noCluster o) τ)} (hQ0 : ∀ g, Q g = none)
    (P' : Fin (externalCount Q) ⊕ (ListSplit.cons x₀ R).OuterEdge (noCluster o) τ →
      (Fin (externalCount Q) ⊕ (ListSplit.cons x₀ R).OuterEdge (noCluster o) τ) ⊕ Fin R.length)
    (hP' : IsOuterGraph (externalFields Q) P') :
    (ListSplit.cons x₀ R).glueSign (noCluster o) P' =
      outerProductSign (externalFields Q) P' q := by
  classical
  have hS : ∀ c, (CompositeIndex.block? ([x₀].get c).1).isSome := fun c => by
    rw [show [x₀].get c = x₀ from List.mem_singleton.1 (List.get_mem [x₀] c), hb]; rfl
  have hQ : IsJoining V G _ [x₀] Q := fun g _ h => by rw [hQ0] at h; simp at h
  obtain rfl : Q = fun _ => none := funext hQ0
  have hS1 := boundaryCount_single hb
  have hcount := (ListSplit.cons x₀ R).boundary_count
  rw [hS1, Nat.cast_one] at hcount
  -- the parameter of the first field
  have hJ : J ≠ [] := by
    rcases h : x₀.1 with _ | c <;> rw [h] at hb <;> simp [CompositeIndex.block?] at hb
    exact hb.2 ▸ c.2.1.2
  have hfilt : ∀ L : List ((ListSplit.cons x₀ R).InnerEdge (noCluster o) τ),
      L.filter (isInternalHead (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)) = [] := fun L =>
    List.filter_eq_nil_iff.2 fun g _ => by simp [isInternalHead]
  have hx : x₀.1 = Sum.inr (inA, ⟨J, hJ⟩, q) := by
    rcases h : x₀.1 with j | ⟨iA, ⟨I, hI⟩, q'⟩
    · rw [h] at hb; simp [CompositeIndex.block?] at hb
    · rw [h] at hb hq
      simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain rfl : q' = q := hq
      rfl
  have hext : externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) = (J.length : ℤ) * if inA then (n : ℤ) - 1 else 1 := by
    rw [externalTotal]
    have h := congrArg (List.map (fieldDegree (ι := ι) n)) (externals_single (V := V) (τ₀ :=
      fun i => τ (((noCluster o) ∘ Sum.inl) i)) hb)
    rw [List.map_map, List.map_map] at h
    simp only [Function.comp_def] at h
    refine (congrArg List.sum h).trans ?_
    cases inA <;> simp [fieldDegree, List.map_const']
  have hparam : ∀ c : Fin [x₀].length,
      variableItem [x₀] c = ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q, 0) := by
    intro c
    have hc : c.1 = 0 := by
      have := c.2
      simp only [List.length_singleton] at this
      omega
    refine Prod.ext ?_ hc
    show (G.variables ι).degree ([x₀].get c).1 = _
    rw [show [x₀].get c = x₀ from List.mem_singleton.1 (List.get_mem [x₀] c), hx,
      show (G.variables ι).degree (Sum.inr (inA, ⟨J, _⟩, q)) =
        compositeDegree n inA J.length - (q : ℤ) from rfl, hext, compositeDegree]
    cases inA <;> simp <;> ring
  have hsub : (subgraphFactorSlots (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)).map subgraphData =
      [((q : ℤ), some ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q, 0))] := by
    simp only [subgraphFactorSlots, hfilt, List.map_nil, List.append_nil, List.map_append,
      List.map_map]
    rw [show (List.finRange 0) = [] from rfl, List.map_nil, List.nil_append]
    refine List.ext_getElem (by simp [hS1]) fun i h1 h2 => ?_
    simp only [List.length_singleton] at h2
    obtain rfl : i = 0 := by omega
    simp only [List.getElem_map, Function.comp_apply, subgraphData, List.getElem_singleton,
      hparam]
    rw [show [x₀].get _ = x₀ from List.mem_singleton.1 (List.get_mem [x₀] _), hq]
  -- the orders
  have hunits : (ListSplit.cons x₀ R).unitsSign (noCluster o) = ((boundaryCount G R : ℤ) * n * n).negOnePow := by
    let orig : Fin o ⊕ Fin (boundaryCount G (x₀ :: R)) → ℕ :=
      fun u => u.elim Fin.val fun b => o + b.1
    have horig : Function.Injective orig := by
      rintro (v | b) (v' | b') h <;> simp [orig] at h <;>
        first
        | (rw [Fin.ext h]) | (have := v.2; omega) | (have := v'.2; omega)
    have hact : (actionUnits G o (x₀ :: R)).Pairwise fun u u' => orig u < orig u' := by
      simp only [actionUnits, List.pairwise_append, List.pairwise_map, List.mem_map]
      refine ⟨(List.pairwise_lt_finRange o).imp fun h => h,
        (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h o, ?_⟩
      rintro _ ⟨v, -, rfl⟩ _ ⟨b, -, rfl⟩
      simp [orig]
      omega
    have hperm := (ListSplit.cons x₀ R).actionUnits_perm (noCluster o)
    have h2 := sortingSign_perm unitDegree (f := orig) (g := (ListSplit.cons x₀ R).unitKey (noCluster o)) hperm
      (List.pairwise_map.2 (hact.imp ne_of_lt))
      ((hperm.map _).nodup_iff.2 (List.pairwise_map.2 (((ListSplit.cons x₀ R).pairwise_unitKey (noCluster o)).imp ne_of_lt)))
      (((ListSplit.cons x₀ R).pairwise_unitKey (noCluster o)).imp fun h => h.le)
    rw [sortingSign_eq_one (l := keyed unitDegree orig (actionUnits G o (x₀ :: R)))
      (List.pairwise_map.2 (hact.imp fun h => h.le))] at h2
    have hU : (ListSplit.cons x₀ R).unitsSign (noCluster o) =
        sortingSign (keyed unitDegree orig ((ListSplit.cons x₀ R).outerUnits (noCluster o) ++ (ListSplit.cons x₀ R).clusterUnits (noCluster o))) := by
      rw [ListSplit.unitsSign]
      exact mul_left_cancel
        (a := sortingSign (keyed unitDegree ((ListSplit.cons x₀ R).unitKey (noCluster o)) (actionUnits G o (x₀ :: R))))
        ((Int.units_mul_self _).trans h2)
    rw [hU, keyed, List.map_append, sortingSign_append, sortingSign_eq_one, sortingSign_eq_one,
      one_mul, one_mul]
    · set Ob := keyed unitDegree orig
          ((List.finRange o).map fun i => Sum.inl ((noCluster o) (Sum.inr i))) with hOb
      set Oy := keyed unitDegree orig
          ((List.finRange (boundaryCount G R)).map fun b => Sum.inr ((ListSplit.cons x₀ R).outer.vertex b)) with hOy
      have hv : ∀ b, ((ListSplit.cons x₀ R).inner.vertex b).1 = 0 ∧ ∀ c, 0 < ((ListSplit.cons x₀ R).outer.vertex c).1 := by
        intro b
        have hp : ∀ (l : List (G.variables ι).Point), StrictMono (boundaryPositions G l).get :=
          fun l => ((List.pairwise_lt_finRange _).filter _).sortedLT.strictMono_get
        have h0 : (boundaryPositions G (x₀ :: R)).get ((ListSplit.cons x₀ R).inner.vertex b) = 0 := by
          rw [VariableEmbedding.get_vertex]; rfl
        refine ⟨?_, fun c => ?_⟩
        · by_contra hne
          have hlt : (⟨0, (Nat.zero_le _).trans_lt ((ListSplit.cons x₀ R).inner.vertex b).2⟩ :
              Fin (boundaryCount G (x₀ :: R))) < (ListSplit.cons x₀ R).inner.vertex b := Nat.pos_of_ne_zero hne
          have := hp _ hlt
          rw [h0] at this
          exact absurd this (Fin.not_lt_zero _)
        · by_contra hne
          have h1 : (ListSplit.cons x₀ R).outer.vertex c ≤ (ListSplit.cons x₀ R).inner.vertex b := by
            show ((ListSplit.cons x₀ R).outer.vertex c).1 ≤ ((ListSplit.cons x₀ R).inner.vertex b).1
            omega
          have h2 := (hp _).monotone h1
          rw [h0, VariableEmbedding.get_vertex] at h2
          exact absurd h2 (not_le.2 (Fin.succ_pos _))
      rw [show ((ListSplit.cons x₀ R).outerUnits (noCluster o)).map (fun a => (unitDegree a, orig a)) = Ob ++ Oy by
          simp [ListSplit.outerUnits, Ob, Oy],
        crossParity_append_left, crossParity_eq_zero, zero_add, crossParity_eq_mul]
      · congr 1
        simp only [Oy, ListSplit.clusterUnits, degreeTotal, List.map_append, List.map_map,
          Function.comp_def, unitDegree_inr, List.sum_append]
        rw [show (List.finRange 0) = [] from rfl]
        simp [hS1]
      · intro z hz z' hz'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hz'
        simp [ListSplit.clusterUnits] at hu'
        obtain ⟨b, rfl⟩ := hu'
        simp [orig, (hv b).1, (hv b).2 c]
      · intro z hz z' hz'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hz'
        simp [ListSplit.clusterUnits] at hu'
        obtain ⟨b, rfl⟩ := hu'
        simp [orig]
        exact (i.2.le).trans (Nat.le_add_right _ _)
    · refine List.pairwise_map.2 ?_
      simp only [ListSplit.clusterUnits]
      rw [show (List.finRange 0) = [] from rfl, List.map_nil, List.nil_append]
      exact List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h =>
        Nat.add_le_add_left ((ListSplit.cons x₀ R).inner.strictMono_vertex h).le o)
    · refine List.pairwise_map.2 ?_
      simp only [ListSplit.outerUnits, List.pairwise_append, List.pairwise_map, List.mem_map]
      refine ⟨(List.pairwise_lt_finRange o).imp fun h => h.le,
        (List.pairwise_lt_finRange _).imp fun h =>
          Nat.add_le_add_left ((ListSplit.cons x₀ R).outer.strictMono_vertex h).le o, ?_⟩
      rintro _ ⟨v, -, rfl⟩ _ ⟨b, -, rfl⟩
      exact (Nat.le_of_lt v.2).trans (Nat.le_add_right _ _)
  have hinner : sortingSign (actionOrder V G (fun i => τ (((noCluster o) ∘ Sum.inl) i)) [x₀]
      (collapsedRank V G _ [x₀] (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) HalfEdge.position)) = 1 := by
    rw [actionOrder_eq_keyed]
    refine sortingSign_eq_one (List.pairwise_map.2 ?_)
    have hflat : actionSlots V G (fun i => τ (((noCluster o) ∘ Sum.inl) i)) [x₀] =
        subgraphItems (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) ++ subgraphExternals (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) := by
      simp only [actionSlots, subgraphItems, subgraphExternals, subgraphFactorSlots,
        externalInsertions, hfilt, Option.isNone_none, List.filter_true, List.map_nil,
        List.append_nil, insertionList]
      rw [show (List.finRange 0) = [] from rfl]
      simp only [List.map_nil, List.flatMap_nil, List.nil_append, List.flatMap_map, subgraphBlock,
        ← List.map_eq_flatMap]
      have h1 : ∀ {β : Type} (k : ℕ) (hk : k = 1) (f : Fin k → β) (g : Fin k → List β),
          ((List.finRange k).flatMap fun b => f b :: g b) =
            (List.finRange k).map f ++ (List.finRange k).flatMap g := by
        intro β k hk f g
        subst hk
        simp [List.finRange_succ]
      rw [h1 _ hS1, List.map_flatMap]
    rw [hflat]
    exact (pairwise_subgraphKey hQ).imp fun h => h.le
  have horder : (ListSplit.cons x₀ R).orderSign = 1 := by
    refine sortingSign_eq_one (List.pairwise_append.2 ⟨?_, ?_, ?_⟩)
    · exact List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun h => ((ListSplit.cons x₀ R).inner.strictMono h).le)
    · exact List.pairwise_map.2
        ((List.pairwise_lt_finRange _).imp fun h => ((ListSplit.cons x₀ R).outer.strictMono h).le)
    · intro z hz z' hz'
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hz'
      exact Nat.zero_le _
  have hpS : ListSplit.parameterTotal [x₀] = (n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q := by
    show degreeTotal ((List.finRange [x₀].length).map (variableItem [x₀])) = _
    rw [List.map_congr_left fun c _ => hparam c]
    simp [degreeTotal]
  rw [ListSplit.glueSign, (ListSplit.cons x₀ R).sortingSign_glueKey (noCluster o) hS hQ hP', (ListSplit.cons x₀ R).dataSign_glueSlots (noCluster o) P' hS hP',
    hunits, hinner, horder, hsub, outerProductSign, dataSign_append, hpS,
    show (configurationDimension n o (boundaryCount G (x₀ :: R)) : ℤ) =
      (o : ℤ) * ((n : ℤ) + 1) + ((boundaryCount G R : ℤ) + 1) * n by
      simp only [configurationDimension, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hcount]
      ring,
    shiftedOuterData, dataSign_map_key _ _ (fun a b h => Nat.add_lt_add_right h 1)]
  simp only [externalTotal_eq, hS1]
  have hd : dataItems (((outerFactorSlots (externalFields (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)) P').map
      (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))) =
        (dataItems ((outerFactorSlots (externalFields (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)) P').map (outerData P'))).map
          fun p => (p.1, p.2 + 1) := by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  have hcross : crossParity (dataItems (((outerFactorSlots (externalFields (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none)) P').map
      (outerData P')).map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 1))))
      (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q, 0))]) =
      ListSplit.parameterTotal R * ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q) := by
    rw [hd, crossParity_eq_mul, ListSplit.degreeTotal_map_key (fun i => i + 1),
      degreeTotal_perm (dataItems_outer_perm hP')]
    · simp [dataItems, degreeTotal]
    · intro a ha b hb'
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q, 0) := by simpa [dataItems] using hb'
      exact Nat.succ_pos _
  rw [hcross]
  simp only [List.map_map, Function.comp_def, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one,
    one_mul, mul_one]
  rw [show degreeTotal (dataItems [((q : ℤ), some ((n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q, 0))]) =
    (n : ℤ) - externalTotal (fun _ : (ListSplit.cons x₀ R).InnerEdge (noCluster o) τ => none) - q by simp [dataItems, degreeTotal]]
  simp only [ListSplit.outerTotal, List.map_map, Function.comp_def]

end BVBFV

/-
Graphs on two lists with the same variables in another order.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Relettering
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# The same variables in another order

A bijection of the positions of two lists that keeps the variables renumbers the boundary vertices
and carries graphs to graphs.  The integrand changes by the sign of listing the action in the other
order of vertices and by the Koszul sign of the parameters, and the integral by the sign of
renumbering the boundary points.

## Main definitions

* `FieldTheoryResults.BVBFV.vertexEquiv`: the renumbering of the boundary vertices.
* `FieldTheoryResults.BVBFV.variableMap`: the corresponding graphs.
* `FieldTheoryResults.BVBFV.orderSign`, `FieldTheoryResults.BVBFV.positionSign`: the two signs of the integrand.

## Main results

* `FieldTheoryResults.BVBFV.sortingSign_swap_blocks`: exchanging two blocks.
* `FieldTheoryResults.BVBFV.graphWeight_variableMap`: the weights agree up to the signs.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section Signs

variable {α : Type*} [LinearOrder α]

/-- Two lists with different keys exchange all their pairs once. -/
theorem crossParity_add_crossParity (u v : List (ℤ × α)) (h : ∀ a ∈ u, ∀ b ∈ v, a.2 ≠ b.2) :
    crossParity u v + crossParity v u = degreeTotal u * degreeTotal v := by
  induction u with
  | nil => simp [crossParity, degreeTotal]
  | cons a u ih =>
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hone : ∀ v : List (ℤ × α), (∀ b ∈ v, a.2 ≠ b.2) →
        crossParity [a] v + crossParity v [a] = a.1 * degreeTotal v := by
      intro v hv
      induction v with
      | nil => simp [crossParity, degreeTotal]
      | cons b v ihv =>
        have ihv := ihv fun x hx => hv x (List.mem_cons_of_mem _ hx)
        simp only [crossParity, degreeTotal] at ihv
        rcases lt_or_gt_of_ne (hv b List.mem_cons_self) with hlt | hlt <;>
          simp [crossParity, degreeTotal, hlt, hlt.not_gt] at ihv ⊢ <;> linear_combination ihv
    have h1 := hone v (h a List.mem_cons_self)
    have h2 : crossParity v (a :: u) = crossParity v [a] + crossParity v u :=
      crossParity_append_right v [a] u
    rw [h2]
    simp only [crossParity, degreeTotal, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil] at ih h1 ⊢
    linear_combination ih + h1

/-- **Exchanging two blocks** costs the product of their degrees. -/
theorem sortingSign_swap_blocks (pre u v post : List (ℤ × α))
    (h : ∀ a ∈ u, ∀ b ∈ v, a.2 ≠ b.2) :
    sortingSign (pre ++ u ++ v ++ post) =
      (degreeTotal u * degreeTotal v).negOnePow * sortingSign (pre ++ v ++ u ++ post) := by
  have hx := crossParity_add_crossParity u v h
  have h1 : crossParity pre (v ++ (u ++ post)) = crossParity pre (u ++ (v ++ post)) :=
    crossParity_perm_right (List.perm_append_comm_assoc _ _ _)
  simp only [List.append_assoc, sortingSign, ← Int.negOnePow_add, Int.negOnePow_eq_iff,
    sortingParity_append, h1, crossParity_append_right]
  refine ⟨crossParity u v - degreeTotal u * degreeTotal v, ?_⟩
  linear_combination -hx

/-- Keys changed by any map change the sign of the parameters as they change their sorting. -/
theorem dataSign_map_key_mul (dim : ℤ) (φ : ℕ → ℕ) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign dim (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) *
        sortingSign (dataItems ds) =
      dataSign dim ds * sortingSign ((dataItems ds).map fun p => (p.1, φ p.2)) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hitems : dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) =
        (dataItems ds).map fun p => (p.1, φ p.2) := by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl
    obtain ⟨q, _ | ⟨t, b⟩⟩ := d
    · simp only [List.map_cons, dataSign, hitems, dataItems_cons, Option.map_none,
        Option.toList_none, List.nil_append]
      rw [show degreeTotal ((dataItems ds).map fun p => (p.1, φ p.2)) = degreeTotal (dataItems ds)
          by simp [degreeTotal, Function.comp_def],
        show ∀ L : List (ℤ × ℕ), crossParity [] L = 0 from fun _ => rfl, mul_assoc, ih,
        show ∀ L : List (ℤ × ℕ), crossParity [] L = 0 from fun _ => rfl, mul_assoc]
    · simp only [List.map_cons, dataSign, hitems, dataItems_cons, Option.map_some,
        Option.toList_some, List.singleton_append, sortingSign_cons]
      rw [show degreeTotal ((dataItems ds).map fun p => (p.1, φ p.2)) = degreeTotal (dataItems ds)
          by simp [degreeTotal, Function.comp_def],
        show degreeTotal [(t, φ b)] = degreeTotal [(t, b)] from rfl]
      simp only [Int.negOnePow_add]
      have hh : ∀ A C C' X S Y T : ℤˣ, X * S = Y * T →
          A * C' * X * (S * C) = A * C * Y * (T * C') := fun A C C' X S Y T h => by
        calc A * C' * X * (S * C) = A * C * C' * (X * S) := by ac_rfl
          _ = A * C * Y * (T * C') := by rw [h]; ac_rfl
      exact hh _ _ _ _ _ _ _ ih

end Signs

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l l' : List (G.variables ι).Point}
  (e : Fin l.length ≃ Fin l'.length) (hget : ∀ a, l'.get (e a) = l.get a)

/-- The renumbering of the boundary vertices. -/
def vertexEquiv : Fin (boundaryCount G l) ≃ Fin (boundaryCount G l') :=
  (List.Nodup.getEquiv (boundaryPositions G l) ((List.nodup_finRange _).filter _)).trans
    ((e.subtypeEquiv (fun a => by
        simp only [boundaryPositions, List.mem_filter, List.mem_finRange, true_and, hget])).trans
      (List.Nodup.getEquiv (boundaryPositions G l') ((List.nodup_finRange _).filter _)).symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A renumbered vertex stands at the position of the same variable. -/
theorem boundaryPositions_get_vertexEquiv (b : Fin (boundaryCount G l)) :
    (boundaryPositions G l').get (vertexEquiv e hget b) = e ((boundaryPositions G l).get b) :=
  congrArg Subtype.val ((List.Nodup.getEquiv (boundaryPositions G l')
    ((List.nodup_finRange _).filter _)).apply_symm_apply _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A renumbered vertex has the same word. -/
theorem blockAt_vertexEquiv (b : Fin (boundaryCount G l)) :
    blockAt G l' (vertexEquiv e hget b) = blockAt G l b :=
  congrArg (fun z : (G.variables ι).Point => (CompositeIndex.block? z.1).getD (true, []))
    ((congrArg l'.get (boundaryPositions_get_vertexEquiv e hget b)).trans (hget _))

variable (V τ) in
/-- The corresponding insertions. -/
def insertionEquiv : HalfEdge V G τ l ≃ HalfEdge V G τ l' :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr (vertexEquiv e hget) fun b =>
      finCongr (congrArg (fun z => z.2.length) (blockAt_vertexEquiv e hget b).symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions have one field. -/
theorem field_insertionEquiv (h : HalfEdge V G τ l) :
    (insertionEquiv V τ e hget h).field = h.field := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (q : Fin z.2.length),
        (if z'.1 then Sum.inr (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q))
          else Sum.inl (z'.2.get (Fin.cast (congrArg (fun z => z.2.length) ez.symm) q)) :
            ι ⊕ ι) = if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
      intro z z' ez q
      subst ez
      rfl
    exact key _ _ (blockAt_vertexEquiv e hget b) p

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A correspondence of insertions keeping fields and variables carries graphs to graphs. -/
theorem isGraph_arrowCongr (r : HalfEdge V G τ l ≃ HalfEdge V G τ l')
    (hfield : ∀ h, (r h).field = h.field) (hinl : ∀ g, r (Sum.inl g) = Sum.inl g)
    (hget : ∀ a, l'.get (e a) = l.get a)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P) :
    IsGraph V G τ l' (Equiv.arrowCongr r (r.sumCongr e) P) := by
  have happ : ∀ h, Equiv.arrowCongr r (r.sumCongr e) P (r h) = Sum.map r e (P h) := fun h => by
    simp [Equiv.sumCongr_apply]
  refine ⟨fun h₀ h₁ q => ?_, fun h₀ a q => ?_, fun a ha => ?_⟩
  · obtain ⟨h, rfl⟩ := r.surjective h₀
    obtain ⟨h', rfl⟩ := r.surjective h₁
    rw [happ] at q
    rcases hu : P h with u | u <;> rw [hu] at q <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, reduceCtorEq] at q
    obtain rfl := r.injective q
    obtain ⟨e₂, hj, hv⟩ := hP.1 h u hu
    refine ⟨by rw [happ, e₂]; rfl, by simpa only [hfield] using hj, fun g g' eg eg' => ?_⟩
    exact hv g g' (r.injective (eg.trans (hinl g).symm)) (r.injective (eg'.trans (hinl g').symm))
  · obtain ⟨h, rfl⟩ := r.surjective h₀
    rw [happ] at q
    rcases hu : P h with u | u <;> rw [hu] at q <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at q
    subst q
    obtain ⟨i, t, hl⟩ := hP.2.1 h u hu
    exact ⟨i, t, by rw [hfield, hget]; exact hl⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨h, hh, huniq⟩ := hP.2.2 a (by rw [← hget]; exact ha)
    refine ⟨r h, by show Equiv.arrowCongr r (r.sumCongr e) P (r h) = _; rw [happ, hh]; rfl,
      fun g q => ?_⟩
    obtain ⟨g, rfl⟩ := r.surjective g
    rw [happ] at q
    rcases hu : P g with u | u <;> rw [hu] at q <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inr.injEq, reduceCtorEq] at q
    exact congrArg r (huniq g (hu.trans (congrArg Sum.inr (e.injective q))))

variable (V τ) in
/-- The corresponding graphs. -/
def variableMap : (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ≃
    (HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length) :=
  Equiv.arrowCongr (insertionEquiv V τ e hget) ((insertionEquiv V τ e hget).sumCongr e)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding graph on a corresponding insertion. -/
theorem variableMap_apply (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    variableMap V τ e hget P (insertionEquiv V τ e hget h) =
      (P h).map (insertionEquiv V τ e hget) e := by
  simp [variableMap, Equiv.sumCongr_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond.** -/
theorem isGraph_variableMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ l' (variableMap V τ e hget P) ↔ IsGraph V G τ l P := by
  refine ⟨fun h => ?_,
    isGraph_arrowCongr e _ (field_insertionEquiv e hget) (fun _ => rfl) hget⟩
  have h' := isGraph_arrowCongr e.symm (insertionEquiv V τ e hget).symm
    (fun g => by
      conv_rhs => rw [← (insertionEquiv V τ e hget).apply_symm_apply g]
      rw [field_insertionEquiv e hget])
    (fun g => (insertionEquiv V τ e hget).symm_apply_eq.2 rfl)
    (fun a => by rw [← hget, Equiv.apply_symm_apply]) h
  exact (variableMap V τ e hget).symm_apply_apply P ▸ h'

variable (V τ) in
/-- The corresponding slots. -/
def slotEquiv : GraphSlot V G τ l ≃ GraphSlot V G τ l' :=
  (Equiv.sumCongr (Equiv.refl _) (vertexEquiv e hget)).sumCongr (insertionEquiv V τ e hget)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding slots list the slots of the corresponding graph. -/
theorem graphSlots_perm_variableMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    ((graphSlots V G τ l P).map (slotEquiv V τ e hget)).Perm
      (graphSlots V G τ l' (variableMap V τ e hget P)) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_graphSlots P).map (Equiv.injective _))
    (nodup_graphSlots _)).2 fun s => ?_
  obtain ⟨s, rfl⟩ := (slotEquiv V τ e hget).surjective s
  rw [List.mem_map_of_injective (Equiv.injective _)]
  rcases s with (v | b) | h
  · simp [slotEquiv, graphSlots]
  · simp [slotEquiv, graphSlots]
  · have hf : HalfEdge.hasFactor (variableMap V τ e hget P) (insertionEquiv V τ e hget h) =
        HalfEdge.hasFactor P h := by
      simp only [HalfEdge.hasFactor, variableMap_apply, field_insertionEquiv]
      rcases P h with u | u <;> rfl
    simp [slotEquiv, graphSlots, mem_insertionList, hf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding graphs have as many edges. -/
theorem edgeCount_variableMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    edgeCount V G τ l' (variableMap V τ e hget P) = edgeCount V G τ l P := by
  unfold edgeCount
  congr 1
  refine (Finset.card_equiv (insertionEquiv V τ e hget) fun h => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, variableMap_apply]
  rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Blocks of corresponding slots. -/
theorem slotBlock_variableMap (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (s : GraphSlot V G τ l) :
    slotBlock (variableMap V τ e hget P) (slotEquiv V τ e hget s) =
      (slotBlock P s).map (slotEquiv V τ e hget) := by
  rcases s with s | h
  · rfl
  · simp only [slotEquiv, Equiv.sumCongr_apply, Sum.map_inr, slotBlock, variableMap_apply]
    rcases P h with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding items have one degree. -/
theorem slotItemDegree_slotEquiv (s : GraphSlot V G τ l) :
    slotItemDegree (slotEquiv V τ e hget s) = slotItemDegree s := by
  rcases s with (v | b) | h
  · rfl
  · show compositeDegree n (blockAt G l' (vertexEquiv e hget b)).1
      (blockAt G l' (vertexEquiv e hget b)).2.length = _
    rw [blockAt_vertexEquiv]
    rfl
  · show fieldDegree n (insertionEquiv V τ e hget h).field = _
    rw [field_insertionEquiv]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding insertions lie at one point. -/
theorem point_insertionEquiv (h : HalfEdge V G τ l) (x : Fin k → M)
    (y : Fin (boundaryCount G l') → N) :
    (insertionEquiv V τ e hget h).point x y = h.point x (y ∘ vertexEquiv e hget) := by
  rcases h with h | h <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differentials of corresponding positions. -/
theorem pointDeriv_insertionEquiv (h : HalfEdge V G τ l) (y : Fin (boundaryCount G l') → N) :
    (insertionEquiv V τ e hget h).pointDeriv y =
      (h.pointDeriv (y ∘ vertexEquiv e hget)).comp
        (configurationPermute n k (vertexEquiv e hget)) := by
  rcases h with h | h <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Factors at corresponding slots agree.** -/
theorem slotFactor_variableMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (x : Fin k → M) (y : Fin (boundaryCount G l') → N)
    (s : GraphSlot V G τ l) :
    slotFactor (variableMap V τ e hget P) x y (slotEquiv V τ e hget s) =
      ((slotFactor P x (y ∘ vertexEquiv e hget) s).1.comp
          (configurationPermute n k (vertexEquiv e hget)),
        (slotFactor P x (y ∘ vertexEquiv e hget) s).2.map e) := by
  rcases s with (v | b) | h
  · rfl
  · refine Prod.ext ?_ (congrArg some (boundaryPositions_get_vertexEquiv e hget b))
    show slotHom _ x y (Sum.inl (Sum.inr (vertexEquiv e hget b))) =
      (slotHom P x (y ∘ vertexEquiv e hget) (Sum.inl (Sum.inr b))).comp _
    rw [slotHom_boundary, slotHom_boundary]
    refine (congrArg (fun c => (boundaryForm c _).comp _)
      (boundaryPositions_get_vertexEquiv e hget b)).trans ?_
    rw [boundaryForm_congr (hget _)]
    rfl
  · rcases hu : P h with u | u
    · refine Prod.ext ?_ ?_
      · show (⟨insertionDegree (variableMap V τ e hget P (insertionEquiv V τ e hget h)),
          insertionFormAt x y (insertionEquiv V τ e hget h)
            (variableMap V τ e hget P (insertionEquiv V τ e hget h))⟩ : HomForm _) =
          HomForm.comp ⟨insertionDegree (P h), insertionFormAt x _ h (P h)⟩ _
        rw [variableMap_apply, hu, Sum.map_inl]
        show HalfEdge.edgeForm x y (insertionEquiv V τ e hget h) (insertionEquiv V τ e hget u) =
          (HalfEdge.edgeForm x (y ∘ vertexEquiv e hget) h u).comp _
        unfold HalfEdge.edgeForm
        rw [point_insertionEquiv, point_insertionEquiv, pointDeriv_insertionEquiv,
          pointDeriv_insertionEquiv]
        rfl
      · show slotPosition _ (Sum.inr (insertionEquiv V τ e hget h)) = _
        simp [slotFactor, slotPosition, variableMap_apply, hu]
    · have hb := block_eq_none_of_isGraph hP h u hu
      have hu' : variableMap V τ e hget P (insertionEquiv V τ e hget h) = Sum.inr (e u) := by
        rw [variableMap_apply, hu]; rfl
      refine Prod.ext ?_ ?_
      · show slotHom _ x y (Sum.inr (insertionEquiv V τ e hget h)) =
          (slotHom P x (y ∘ vertexEquiv e hget) (Sum.inr h)).comp _
        rw [slotHom_leaf hu' (by rw [hget]; exact hb), slotHom_leaf hu hb,
          residualForm_congr (hget u), point_insertionEquiv, pointDeriv_insertionEquiv]
        rfl
      · show slotPosition _ (Sum.inr (insertionEquiv V τ e hget h)) = _
        simp [slotFactor, slotPosition, hu', hu]

/-- The sign of listing the action in the other order of the boundary vertices. -/
def orderSign (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤˣ :=
  sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
      ((actionSlots V G τ l').map (slotEquiv V τ e hget).symm)) *
    sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P)) (actionSlots V G τ l))

/-- The Koszul sign of the variables in the other order. -/
def positionSign : ℤˣ :=
  sortingSign (keyed (fun a => (G.variables ι).degree (l.get a).1) (fun a => (e a).1)
    (List.finRange l.length))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hget in
/-- The numbers of boundary vertices agree. -/
theorem boundaryCount_variableMap : boundaryCount G l' = boundaryCount G l :=
  Fin.equiv_iff_eq.1 ⟨(vertexEquiv e hget).symm⟩

/-- The renumbering as a permutation of the vertices of the first list. -/
def vertexPerm : Equiv.Perm (Fin (boundaryCount G l)) :=
  (vertexEquiv e hget).trans (finCongr (boundaryCount_variableMap e hget))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The sign of the parameters on the two lists. -/
theorem dataSign_variableMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (dim : ℤ) (x : Fin k → M) (y : Fin (boundaryCount G l') → N) :
    dataSign dim (((graphSlots V G τ l P).map (slotEquiv V τ e hget)).map
        (factorData ∘ slotFactor (variableMap V τ e hget P) x y)) =
      positionSign e * dataSign dim ((graphSlots V G τ l P).map (slotData P)) := by
  let φ : ℕ → ℕ := fun j => if h : j < l.length then (e ⟨j, h⟩).1 else j
  let deg : Fin l.length → ℤ := fun a => parameterDegree l (some a)
  set ps := (graphSlots V G τ l P).filterMap (slotPosition P)
  have hdata : ((graphSlots V G τ l P).map (slotEquiv V τ e hget)).map
      (factorData ∘ slotFactor (variableMap V τ e hget P) x y) =
        ((graphSlots V G τ l P).map (slotData P)).map
          fun d => (d.1, d.2.map fun p => (p.1, φ p.2)) := by
    simp only [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, slotFactor_variableMap e hget hP, factorData, slotData]
    refine Prod.ext rfl ?_
    simp only [slotFactor, Option.map_map]
    refine congrArg (fun f => Option.map f (slotPosition P s)) (funext fun a => ?_)
    simp [φ, parameterDegree, hget a, -List.get_eq_getElem]
  have hitems : dataItems ((graphSlots V G τ l P).map (slotData P)) = keyed deg Fin.val ps := by
    simp only [dataItems, List.filterMap_map, keyed, ps, List.map_filterMap]
    rfl
  have hperm : ps.Perm (List.finRange l.length) := by
    refine (List.perm_ext_iff_of_nodup (nodup_slotPositions hP) (List.nodup_finRange _)).2
      fun a => ⟨fun _ => List.mem_finRange a, fun _ => ?_⟩
    have hmem : (deg a, a.1) ∈ keyed deg Fin.val ps := hitems ▸
      (perm_dataItems_graphSlots hP).mem_iff.2 (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)
    obtain ⟨c, hc, he⟩ := List.mem_map.1 hmem
    rwa [← Fin.ext (congrArg Prod.snd he)]
  have h := dataSign_map_key_mul dim φ ((graphSlots V G τ l P).map (slotData P))
  have hφ : ((keyed deg Fin.val ps).map fun p => (p.1, φ p.2)) =
      keyed deg (fun a => (e a).1) ps := by
    simp only [keyed, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp [φ]
  rw [hitems, hφ] at h
  have hs := sortingSign_mul_sortingSign_perm deg (f := Fin.val) (g := fun a => (e a).1) hperm
    ((nodup_slotPositions hP).map Fin.val_injective)
    ((nodup_slotPositions hP).map (Fin.val_injective.comp e.injective))
  rw [sortingSign_eq_one (l := keyed deg Fin.val (List.finRange l.length))
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun hlt => le_of_lt hlt)),
    one_mul] at hs
  rw [hdata, ← mul_one (dataSign dim _), ← Int.units_mul_self (sortingSign (keyed deg Fin.val ps)),
    ← mul_assoc, h, show positionSign e = sortingSign (keyed deg (fun a => (e a).1)
      (List.finRange l.length)) from rfl, ← hs]
  ac_rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Corresponding integrands** agree up to the two signs. -/
theorem graphIntegrand_variableMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1) (x : Fin k → M)
    (y : Fin (boundaryCount G l') → N)
    (w : Fin (k * (n + 1) + boundaryCount G l' * n) →
      ConfigurationVector n k (boundaryCount G l')) :
    graphIntegrand V G τ l' (variableMap V τ e hget P) x y w =
      ((signValue (orderSign e hget P * positionSign e) : ℝ) : ℂ) *
        graphIntegrand V G τ l P x (y ∘ vertexEquiv e hget)
          (configurationPermute n k (vertexEquiv e hget) ∘ w ∘
            Fin.cast (by rw [boundaryCount_variableMap e hget])) := by
  set P' := variableMap V τ e hget P
  set y₀ := y ∘ vertexEquiv e hget
  set S := slotEquiv V τ e hget
  have key : ∀ (l₀ : List (G.variables ι).Point)
      (Q : HalfEdge V G τ l₀ → HalfEdge V G τ l₀ ⊕ Fin l₀.length) x y w,
      graphIntegrand V G τ l₀ Q x y w =
        ((signValue (sortingSign (actionOrder V G τ l₀ (HalfEdge.rank Q))) *
          signedProduct (graphFactors V G τ l₀ Q x y)
            (k * (n + 1) + boundaryCount G l₀ * n) w : ℝ) : ℂ) := by
    intro l₀ Q x y w
    simp only [graphIntegrand, signedProduct, signValue, Units.val_mul, Int.cast_mul]
    push_cast
    ring
  have hflat : ((graphSlots V G τ l P).map S).flatMap (slotBlock P') =
      ((graphSlots V G τ l P).flatMap (slotBlock P)).map S := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun s _ => slotBlock_variableMap e hget P s
  have e1 := graphIntegrand_eq_signedProduct ((isGraph_variableMap e hget P).2 hP) hdeg
    (slotKey (HalfEdge.rank P) ∘ S.symm) (graphSlots_perm_variableMap e hget P)
    (by rw [hflat, List.pairwise_map]; simpa using pairwise_slotKey_rank hP) x y w
    (k * (n + 1) + boundaryCount G l' * n)
  have hdim : k * (n + 1) + boundaryCount G l * n = k * (n + 1) + boundaryCount G l' * n := by
    rw [boundaryCount_variableMap e hget]
  have e2 : signedProduct (((graphSlots V G τ l P).map S).map (slotFactor P' x y))
      (k * (n + 1) + boundaryCount G l' * n) w =
      signValue (positionSign e) * signedProduct ((graphSlots V G τ l P).map (slotFactor P x y₀))
        (k * (n + 1) + boundaryCount G l * n)
        (configurationPermute n k (vertexEquiv e hget) ∘ w ∘ Fin.cast hdim) := by
    simp only [signedProduct, parameterSign_eq_dataSign, ← mul_assoc, ← signValue_mul]
    refine congrArg₂ (fun a b : ℝ => a * b) (congrArg signValue ?_) ?_
    · rw [List.map_map, dataSign_variableMap e hget hP, List.map_map, hdim]
      rfl
    · rw [List.map_map, List.map_map, List.map_congr_left (g := fun s =>
          (slotFactor P x y₀ s).1.comp (configurationPermute n k (vertexEquiv e hget)))
        (f := (Prod.fst ∘ slotFactor P' x y) ∘ S)
        fun s _ => congrArg Prod.fst (slotFactor_variableMap e hget hP x y s),
        wedgeValue_congr_cast _ hdim w, List.map_map, ← wedgeValue_map_comp, List.map_map]
      rfl
  have hdegS : keyed slotItemDegree (slotKey (HalfEdge.rank P) ∘ S.symm) (actionSlots V G τ l') =
      keyed slotItemDegree (slotKey (HalfEdge.rank P)) ((actionSlots V G τ l').map S.symm) := by
    simp only [keyed, List.map_map]
    exact List.map_congr_left fun s _ => Prod.ext
      ((congrArg slotItemDegree (S.apply_symm_apply s).symm).trans
        (slotItemDegree_slotEquiv e hget _)) rfl
  rw [key, e1, e2, hdegS, key, graphFactors_eq_map_slots P (block_eq_none_of_isGraph hP) x y₀,
    actionOrder_eq_keyed (τ := τ) (l := l), ← Complex.ofReal_mul]
  congr 1
  simp only [orderSign, signValue_mul]
  linear_combination -(signValue (sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
      ((actionSlots V G τ l').map S.symm))) * signValue (positionSign e) *
    signedProduct ((graphSlots V G τ l P).map (slotFactor P x y₀))
      (k * (n + 1) + boundaryCount G l * n)
      (configurationPermute n k (vertexEquiv e hget) ∘ w ∘ Fin.cast hdim)) *
    signValue_mul_self (sortingSign (keyed slotItemDegree (slotKey (HalfEdge.rank P))
      (actionSlots V G τ l)))

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- **Corresponding graphs have one weight** up to the signs. -/
theorem graphWeight_variableMap {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (hdeg : ∀ r, G.deg r ≤ n + 1)
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) :
    graphWeight V G oM oN τ l' (variableMap V τ e hget P) =
      LaurentPolynomial.C ((signValue (orderSign e hget P * positionSign e *
          Equiv.Perm.sign (vertexPerm e hget) ^ n) : ℝ) : ℂ) *
        graphWeight V G oM oN τ l P := by
  have hc := boundaryCount_variableMap (G := G) e hget
  have halt : ∀ x y (π : Equiv.Perm (Fin (k * (n + 1) + boundaryCount G l * n))) w,
      graphIntegrand V G τ l P x y (w ∘ π) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) * graphIntegrand V G τ l P x y w := fun x y π w => by
    simp only [graphIntegrand, wedgeValue_comp_perm]
    push_cast
    ring
  have hint : configurationIntegral oM oN (graphIntegrand V G τ l' (variableMap V τ e hget P)) =
      ((signValue (orderSign e hget P * positionSign e *
          Equiv.Perm.sign (vertexPerm e hget) ^ n) : ℝ) : ℂ) *
        configurationIntegral oM oN (graphIntegrand V G τ l P) := by
    have hfun : graphIntegrand V G τ l' (variableMap V τ e hget P) = fun x y w =>
        ((signValue (orderSign e hget P * positionSign e) : ℝ) : ℂ) *
          (fun x' y' w' => graphIntegrand V G τ l P x' (y' ∘ vertexPerm e hget)
              (configurationPermute n k (vertexPerm e hget) ∘ w'))
            x (y ∘ Fin.cast hc.symm)
            (configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])) := by
      funext x y w
      rw [graphIntegrand_variableMap e hget hP hdeg x y w]
      rfl
    rw [hfun, BVBFV.configurationIntegral_mul_left]
    refine (congrArg (_ * ·) (configurationIntegral_cast oM oN hc fun x y w =>
      graphIntegrand V G τ l P x (y ∘ vertexPerm e hget)
        (configurationPermute n k (vertexPerm e hget) ∘ w))).trans ?_
    rw [configurationIntegral_permute oM oN _ _ halt, ← mul_assoc]
    congr 1
    simp [signValue]
  have hprod : (∏ b, blockConstant n (blockAt G l' b).1 (blockAt G l' b).2.length) =
      ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length :=
    (Fintype.prod_equiv (vertexEquiv e hget) _ _ fun b => by
      rw [blockAt_vertexEquiv]).symm
  have hsum : (∑ b, ((blockAt G l' b).2.length : ℤ)) = ∑ b, ((blockAt G l b).2.length : ℤ) :=
    (Fintype.sum_equiv (vertexEquiv e hget) _ _ fun b => by rw [blockAt_vertexEquiv]).symm
  simp only [graphWeight, hint, hprod, hsum, edgeCount_variableMap, hbarMonomial, ← mul_assoc,
    ← map_mul]
  congr 2
  ring

end FieldTheoryResults.BVBFV

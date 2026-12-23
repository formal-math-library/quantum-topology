/-
Graphs on lists of variables that differ in the values of some composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Relabel

/-!
# Graphs on two lists with the same vertices and residual variables

A renaming of the positions that keeps the boundary vertices, their words and the residual
coordinates carries graphs to graphs, with their factors at the variables that keep their values.

## Main definitions

* `BVBFV.graphTransport`: the correspondence of the joins.
* `BVBFV.slotTransport`: that of the slots.

## Main results

* `BVBFV.isGraph_graphTransport_of_canBeLeaf`, `BVBFV.isGraph_graphTransport`
* `BVBFV.graphSlots_graphTransport`, `BVBFV.actionOrder_graphTransport`
* `BVBFV.slotHom_relabel`, `BVBFV.slotData_relabel`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l l' : List (G.variables ι).Point}

section Bijection

variable {e : Fin l.length ≃ Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map e)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (e a)).1 = CompositeIndex.block? (l.get a).1)
  {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the joins on the two lists. -/
def graphTransport :
    (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) ≃
      (HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length) :=
  Equiv.arrowCongr (relabel V hf hblock τ) (Equiv.sumCongr (relabel V hf hblock τ) e)

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The join of corresponding insertions. -/
theorem graphTransport_apply (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) :
    graphTransport V hf hblock τ P (relabel V hf hblock τ h) =
      Sum.map (relabel V hf hblock τ) e (P h) := by
  simp [graphTransport]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond to graphs**, if corresponding insertions may carry corresponding
variables. -/
theorem isGraph_graphTransport_of_canBeLeaf
    (hleaf : ∀ (h : HalfEdge V G τ l) a,
      (relabel V hf hblock τ h).CanBeLeaf (e a) ↔ h.CanBeLeaf a)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ l' (graphTransport V hf hblock τ P) ↔ IsGraph V G τ l P := by
  set r := relabel V hf hblock τ
  set P' := graphTransport V hf hblock τ P
  have hP : ∀ h, P' (r h) = Sum.map r e (P h) := graphTransport_apply hf hblock P
  have hinl : ∀ h h₁, P' (r h) = Sum.inl (r h₁) ↔ P h = Sum.inl h₁ := fun h h₁ => by
    rw [hP]; cases P h <;> simp
  have hinr : ∀ h a, P' (r h) = Sum.inr (e a) ↔ P h = Sum.inr a := fun h a => by
    rw [hP]; cases P h <;> simp
  refine and_congr ⟨fun H h h₁ e₁ => ?_, fun H h h₁ e₁ => ?_⟩
    (and_congr ⟨fun H h a e₁ => ?_, fun H h a e₁ => ?_⟩ ⟨fun H a ha => ?_, fun H a ha => ?_⟩)
  · obtain ⟨e₂, hj⟩ := H (r h) (r h₁) ((hinl h h₁).mpr e₁)
    exact ⟨(hinl h₁ h).mp e₂, (canJoin_relabel hf hblock h h₁).mp hj⟩
  · obtain ⟨h, rfl⟩ := r.surjective h
    obtain ⟨h₁, rfl⟩ := r.surjective h₁
    obtain ⟨e₂, hj⟩ := H h h₁ ((hinl h h₁).mp e₁)
    exact ⟨(hinl h₁ h).mpr e₂, (canJoin_relabel hf hblock h h₁).mpr hj⟩
  · exact (hleaf h a).mp (H _ _ ((hinr h a).mpr e₁))
  · obtain ⟨h, rfl⟩ := r.surjective h
    obtain ⟨a, rfl⟩ := e.surjective a
    exact (hleaf h a).mpr (H _ _ ((hinr h a).mp e₁))
  · obtain ⟨h, e₁, hu⟩ := H (e a) ((hblock a).trans ha)
    obtain ⟨h, rfl⟩ := r.surjective h
    exact ⟨h, (hinr h a).mp e₁, fun g eg => r.injective (hu _ ((hinr g a).mpr eg))⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨h, e₁, hu⟩ := H a ((hblock a).symm.trans ha)
    refine ⟨r h, (hinr h a).mpr e₁, fun g eg => ?_⟩
    obtain ⟨g, rfl⟩ := r.surjective g
    rw [hu g ((hinr g a).mp eg)]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs correspond to graphs** if the residual variables keep their coordinates. -/
theorem isGraph_graphTransport
    (hres : ∀ a j, (l'.get (e a)).1 = Sum.inl j ↔ (l.get a).1 = Sum.inl j)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    IsGraph V G τ l' (graphTransport V hf hblock τ P) ↔ IsGraph V G τ l P :=
  isGraph_graphTransport_of_canBeLeaf hf hblock (fun h a => by
    simp only [HalfEdge.CanBeLeaf, field_relabel hf hblock, hres]) P

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action of corresponding graphs agree. -/
theorem actionOrder_graphTransport
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    actionOrder V G τ l' (HalfEdge.rank (graphTransport V hf hblock τ P)) =
      actionOrder V G τ l (HalfEdge.rank P) := by
  rw [actionOrder_relabel hf hblock]
  congr 1
  funext h
  simp only [Function.comp_apply, HalfEdge.rank, graphTransport_apply, field_relabel,
    boundaryCount_relabel hf]
  rcases P h with h₁ | a <;> rcases h.field with i | i <;>
    simp [position_relabel hf hblock]

end Bijection

variable {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the slots. -/
def slotTransport : GraphSlot V G τ l → GraphSlot V G τ l' :=
  Sum.map (Sum.map id (Fin.cast (boundaryCount_relabel hf).symm)) (relabel V hf hblock τ)

variable {τ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree and parameter at a slot carry over if the variable keeps its index. -/
theorem slotData_relabel {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {P' : HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length} (s : GraphSlot V G τ l)
    (hs' : ∀ h, s = Sum.inr h →
      P' (relabel V hf hblock τ h) = Sum.map (relabel V hf hblock τ) f (P h))
    (hs : ∀ a, slotPosition P s = some a → (l'.get (f a)).1 = (l.get a).1) :
    slotData P' (slotTransport V hf hblock τ s) =
      ((slotData P s).1, (slotPosition P s).map fun a =>
        (parameterDegree l (some a), (f a).1)) := by
  rcases s with (v | b) | h
  · rfl
  · have hb := hs _ (rfl : slotPosition P (Sum.inl (Sum.inr b)) = _)
    simp only [slotData, slotTransport, Sum.map_inl, Sum.map_inr, slotDegree, slotPosition,
      parameterDegree, Option.map_some]
    rw [← boundaryPositions_get_relabel hf b] at hb ⊢
    exact congrArg (fun i => ((variableFormDegree G i : ℤ), some ((G.variables ι).degree i,
      ((boundaryPositions G l').get (Fin.cast (boundaryCount_relabel hf).symm b)).1))) hb
  · rcases hP : P h with h₁ | a
    · simp [slotData, slotTransport, slotDegree, slotPosition, hs' h rfl, hP,
        insertionDegree]
    · have ha := hs a (by simp [slotPosition, hP])
      simp [slotData, slotTransport, slotDegree, slotPosition, hs' h rfl, hP,
        insertionDegree, parameterDegree, -List.get_eq_getElem, ha]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The residual form sees only the variable at its position. -/
theorem residualForm_congr {a : Fin l.length} {a' : Fin l'.length} (h : l'.get a' = l.get a)
    (x : M) : residualForm (G := G) a' x = residualForm (G := G) a x := by
  unfold residualForm
  rw [h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary form sees only the variable at its position. -/
theorem boundaryForm_congr {a : Fin l.length} {a' : Fin l'.length} (h : l'.get a' = l.get a)
    (y : N) : boundaryForm (G := G) a' y = boundaryForm (G := G) a y := by
  unfold boundaryForm
  rw [h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form at a boundary vertex. -/
theorem slotHom_boundary (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (b : Fin (boundaryCount G l)) :
    slotHom P x y (Sum.inl (Sum.inr b)) =
      (boundaryForm ((boundaryPositions G l).get b) (y b)).comp (boundaryProjection n b) :=
  mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b) (y b))
    (boundaryProjection n b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form at a leaf. -/
theorem slotHom_leaf {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {h : HalfEdge V G τ l} {a : Fin l.length} (hP : P h = Sum.inr a)
    (ha : CompositeIndex.block? (l.get a).1 = none) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    slotHom P x y (Sum.inr h) = (residualForm a (h.point x y)).comp (h.pointDeriv y) := by
  show (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _) = _
  rw [hP]
  refine Eq.trans ?_ (mk_castDegree_comp _ (residualForm_degree (G := G) ha (h.point x y))
    (h.pointDeriv y))
  simp only [insertionFormAt, residualFieldForm, dif_pos ha]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The form at a slot carries over** if its variable keeps its value. -/
theorem slotHom_relabel {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {P' : HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length}
    (hleaf : ∀ h a, P h = Sum.inr a → CompositeIndex.block? (l.get a).1 = none)
    (s : GraphSlot V G τ l)
    (hs' : ∀ h, s = Sum.inr h →
      P' (relabel V hf hblock τ h) = Sum.map (relabel V hf hblock τ) f (P h))
    (hs : ∀ a, slotPosition P s = some a → l'.get (f a) = l.get a) (x : Fin k → M)
    (y : Fin (boundaryCount G l') → N) :
    slotHom P' x y (slotTransport V hf hblock τ s) =
      (slotHom P x (y ∘ Fin.cast (boundaryCount_relabel hf).symm) s).comp
        (configurationCast n k (boundaryCount_relabel hf)) := by
  rcases s with (v | b) | h
  · rfl
  · have hb := hs _ (rfl : slotPosition P (Sum.inl (Sum.inr b)) = _)
    rw [← boundaryPositions_get_relabel hf b] at hb
    rw [show slotTransport V hf hblock τ (Sum.inl (Sum.inr b)) =
      Sum.inl (Sum.inr (Fin.cast (boundaryCount_relabel hf).symm b)) from rfl, slotHom_boundary,
      slotHom_boundary]
    exact congrArg (fun a : HomForm (EuclideanSpace ℝ (Fin n)) =>
      a.comp (boundaryProjection n (Fin.cast (boundaryCount_relabel hf).symm b)))
      (boundaryForm_congr hb _)
  · rcases hPh : P h with h₁ | a
    · show (⟨insertionDegree _, insertionFormAt x y (relabel V hf hblock τ h) _⟩ : HomForm _) =
        HomForm.comp (⟨insertionDegree _, insertionFormAt x _ h _⟩ : HomForm _) _
      rw [hs' h rfl, hPh]
      rcases h with h | h <;> rcases h₁ with g | g <;> rfl
    · have ha := hleaf h a hPh
      rw [show slotTransport V hf hblock τ (Sum.inr h) =
          Sum.inr (relabel V hf hblock τ h) from rfl,
        slotHom_leaf (a := f a) (by rw [hs' h rfl, hPh]; rfl)
          ((hblock a).trans ha),
        slotHom_leaf hPh ha, residualForm_congr (hs a (by simp [slotPosition, hPh])),
        point_relabel hf hblock, pointDeriv_relabel hf hblock]
      rfl

section BijectionSlots

variable {e : Fin l.length ≃ Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map e)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (e a)).1 = CompositeIndex.block? (l.get a).1)
  {k : ℕ} {τ : Fin k → V.Monomial}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots of corresponding graphs correspond in order. -/
theorem graphSlots_graphTransport
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    graphSlots V G τ l' (graphTransport V hf hblock τ P) =
      (graphSlots V G τ l P).map (slotTransport V hf hblock τ) := by
  simp only [graphSlots, List.map_append, List.map_map, insertionList_relabel hf hblock,
    List.filter_map]
  have hfin : List.finRange (boundaryCount G l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast (boundaryCount_relabel hf).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel hf]
  congr 1
  · congr 1
    rw [hfin, List.map_map]
    rfl
  · refine congrArg (List.map _) (List.filter_congr fun h _ => ?_)
    simp only [Function.comp_apply, HalfEdge.hasFactor, graphTransport_apply, field_relabel]
    rcases P h with h₁ | a <;> rfl

end BijectionSlots

end BVBFV

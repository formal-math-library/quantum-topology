/-
The factors of the integrand of a graph, indexed by where they stand.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The factors of a graph by their slots

The factors of the integrand of a graph stand at slots: the bulk vertices, the boundary vertices
and the insertions that are not the `B`-end of an edge.  Each is the pull-back of a form on `M`,
`N` or `M × M`, and its differential is that of the exterior derivative of this form.

## Main definitions

* `BVBFV.GraphSlot`: the slots, with `BVBFV.graphSlots` in the order of the factors.
* `BVBFV.slotDegree`, `BVBFV.slotFormAt`, `BVBFV.slotPosition`: degree, form and variable.
* `BVBFV.slotDifferentialAt`: the differential of a factor.

## Main results

* `BVBFV.graphFactors_eq_map_slots`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  {k : ℕ} (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)

/-- A place of a factor: a bulk vertex, a boundary vertex or an insertion. -/
abbrev GraphSlot : Type :=
  (Fin k ⊕ Fin (boundaryCount G l)) ⊕ HalfEdge V G τ l

/-- The form degree of the variable at a position. -/
def variableFormDegree : CompositeIndex ι G.Res → ℕ
  | Sum.inl (true, _, r) => G.deg r
  | Sum.inl (false, _, r) => n + 1 - G.deg r
  | Sum.inr c => c.2.2

variable {V G τ l}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of a residual variable has its degree. -/
theorem residualForm_degree {a : Fin l.length}
    (h : CompositeIndex.block? (l.get a).1 = none) (x : M) :
    (residualForm (G := G) a x).1 = variableFormDegree G (l.get a).1 := by
  unfold residualForm variableFormDegree
  rcases hl : l.get a with ⟨(⟨_ | _, i, r⟩ | c), v⟩
  · rfl
  · rfl
  · rw [hl] at h; simp [CompositeIndex.block?] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of a boundary variable has its degree. -/
theorem boundaryForm_degree {a : Fin l.length}
    (h : (CompositeIndex.block? (l.get a).1).isSome) (y : N) :
    (boundaryForm (G := G) a y).1 = variableFormDegree G (l.get a).1 := by
  unfold boundaryForm variableFormDegree
  rcases hl : l.get a with ⟨(⟨_ | _, i, r⟩ | c), v⟩
  · rw [hl] at h; simp [CompositeIndex.block?] at h
  · rw [hl] at h; simp [CompositeIndex.block?] at h
  · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variable of a boundary vertex is composite. -/
theorem isSome_block_boundaryPositions (b : Fin (boundaryCount G l)) :
    (CompositeIndex.block? (l.get ((boundaryPositions G l).get b)).1).isSome := by
  have h : (boundaryPositions G l).get b ∈
      (List.finRange l.length).filter fun a => (CompositeIndex.block? (l.get a).1).isSome :=
    List.get_mem (boundaryPositions G l) b
  exact (List.mem_filter.mp h).2

/-- The residual field carried by the variable at a position, as a form on `M`; zero for a
composite variable. -/
def residualFieldForm (a : Fin l.length) :
    (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (variableFormDegree G (l.get a).1)]→L[ℝ] ℝ :=
  fun x => show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin _]→L[ℝ] ℝ from
    if h : CompositeIndex.block? (l.get a).1 = none then
      castDegree (residualForm_degree h x) (residualForm (G := G) a x).2
    else 0

/-- The boundary field at a boundary vertex, as a form on `N`. -/
def boundaryFieldForm (b : Fin (boundaryCount G l)) :
    (y : N) → TangentSpace (𝓡 n) y
      [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1)]→L[ℝ] ℝ :=
  fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin _]→L[ℝ] ℝ from
    castDegree (boundaryForm_degree (isSome_block_boundaryPositions b) y)
      (boundaryForm (G := G) ((boundaryPositions G l).get b) y).2

/-- The form degree of the factor of an insertion joined as given. -/
def insertionDegree : HalfEdge V G τ l ⊕ Fin l.length → ℕ
  | Sum.inl _ => n
  | Sum.inr a => variableFormDegree G (l.get a).1

/-- The form degree of the factor at a slot. -/
def slotDegree (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : GraphSlot V G τ l → ℕ
  | Sum.inl (Sum.inl v) => V.coeffDegree (τ v)
  | Sum.inl (Sum.inr b) => variableFormDegree G (l.get ((boundaryPositions G l).get b)).1
  | Sum.inr h => insertionDegree (P h)

/-- The variable whose parameter stands at a slot. -/
def slotPosition (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    GraphSlot V G τ l → Option (Fin l.length)
  | Sum.inl (Sum.inl _) => none
  | Sum.inl (Sum.inr b) => some ((boundaryPositions G l).get b)
  | Sum.inr h =>
      match P h with
      | Sum.inl _ => none
      | Sum.inr a => some a

/-- The projection of the tangent vectors of configurations to a bulk point. -/
abbrev bulkProjection (n : ℕ) {k m : ℕ} (v : Fin k) :
    ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The projection of the tangent vectors of configurations to a boundary point. -/
abbrev boundaryProjection (n : ℕ) {k m : ℕ} (b : Fin m) :
    ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The factor of an insertion joined as given. -/
def insertionFormAt (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (h : HalfEdge V G τ l) :
    (q : HalfEdge V G τ l ⊕ Fin l.length) →
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin (insertionDegree q)]→L[ℝ] ℝ
  | Sum.inl h' =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from G.eta (h.point x y, h'.point x y)).compContinuousLinearMap
          ((h.pointDeriv y).prod (h'.pointDeriv y))
  | Sum.inr a =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (l.get a).1)]→L[ℝ] ℝ from
        residualFieldForm a (h.point x y)).compContinuousLinearMap (h.pointDeriv y)

/-- The differential of the factor of an insertion joined as given. -/
def insertionDifferentialAt (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (h : HalfEdge V G τ l) :
    (q : HalfEdge V G τ l ⊕ Fin l.length) →
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin (insertionDegree q + 1)]→L[ℝ] ℝ
  | Sum.inl h' =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (n + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) G.eta
          (h.point x y, h'.point x y)).compContinuousLinearMap
          ((h.pointDeriv y).prod (h'.pointDeriv y))
  | Sum.inr a =>
      (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm a)
          (h.point x y)).compContinuousLinearMap (h.pointDeriv y)

/-- The factor at a slot, on tangent vectors of a configuration. -/
def slotFormAt (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    (s : GraphSlot V G τ l) →
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin (slotDegree P s)]→L[ℝ] ℝ
  | Sum.inl (Sum.inl v) =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ v))]→L[ℝ] ℝ from
        V.coeff (τ v) (x v)).compContinuousLinearMap (bulkProjection n v)
  | Sum.inl (Sum.inr b) =>
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1)]→L[ℝ] ℝ from
        boundaryFieldForm b (y b)).compContinuousLinearMap (boundaryProjection n b)
  | Sum.inr h => insertionFormAt x y h (P h)

/-- The differential of the factor at a slot, on tangent vectors of a configuration. -/
def slotDifferentialAt (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    (s : GraphSlot V G τ l) →
      ConfigurationVector n k (boundaryCount G l) [⋀^Fin (slotDegree P s + 1)]→L[ℝ] ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr b) =>
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1 + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡 n) (boundaryFieldForm b) (y b)).compContinuousLinearMap
          (boundaryProjection n b)
  | Sum.inr h => insertionDifferentialAt x y h (P h)

/-- An insertion has a factor: it is a leaf or the `A`-end of an edge. -/
def HalfEdge.hasFactor (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (h : HalfEdge V G τ l) : Bool :=
  !((P h).isLeft && h.field.isRight)

variable (V G τ l)

/-- The slots of a graph in the order of its factors. -/
def graphSlots (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    List (GraphSlot V G τ l) :=
  ((List.finRange k).map fun v => Sum.inl (Sum.inl v)) ++
    ((List.finRange (boundaryCount G l)).map fun b => Sum.inl (Sum.inr b)) ++
      ((insertionList V G τ l).filter (HalfEdge.hasFactor P)).map Sum.inr

variable {V G τ l}

/-- The factor at a slot with the position of its variable. -/
def slotFactor (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    Factor n k (boundaryCount G l) l.length :=
  (⟨slotDegree P s, slotFormAt P x y s⟩, slotPosition P s)

/-- A pulled-back form with renamed degree is the same homogeneous form. -/
theorem mk_castDegree_comp {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (a : HomForm V') {q : ℕ} (h : a.1 = q)
    (f : W' →L[ℝ] V') :
    (⟨q, (castDegree h a.2).compContinuousLinearMap f⟩ : HomForm W') =
      ⟨a.1, a.2.compContinuousLinearMap f⟩ := by
  subst h; rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A leaf of a graph carries a residual variable. -/
theorem block_eq_none_of_isGraph {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) (h : HalfEdge V G τ l) (a : Fin l.length) (e : P h = Sum.inr a) :
    CompositeIndex.block? (l.get a).1 = none := by
  obtain ⟨i, r, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := hP.2.1 h a e <;> rw [hl] <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors of a graph are those at its slots**, a residual variable being carried by every
leaf. -/
theorem graphFactors_eq_map_slots (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (hP : ∀ h a, P h = Sum.inr a → CompositeIndex.block? (l.get a).1 = none) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    graphFactors V G τ l P x y = (graphSlots V G τ l P).map (slotFactor P x y) := by
  simp only [graphFactors, graphSlots, vertexFactors, List.map_append, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun b _ => ?_
    exact Prod.ext (mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b)
      (y b)) (boundaryProjection n b)).symm rfl
  · rw [← List.filterMap_eq_map, List.filterMap_filter]
    refine List.filterMap_congr fun h _ => ?_
    show HalfEdge.factor P x y h = if HalfEdge.hasFactor P h then
      some (slotFactor P x y (Sum.inr h)) else none
    unfold HalfEdge.factor
    split
    next h' i eP eF =>
      rw [if_pos (by simp [HalfEdge.hasFactor, eF])]
      congr 1
      refine Prod.ext ?_ (by simp [slotFactor, slotPosition, eP])
      show _ = (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _)
      rw [eP]
      rfl
    next h' i eP eF =>
      rw [if_neg (by simp [HalfEdge.hasFactor, eP, eF])]
    next _ a eP =>
      rw [if_pos (by simp [HalfEdge.hasFactor, eP])]
      congr 1
      refine Prod.ext ?_ (by simp [slotFactor, slotPosition, eP])
      show _ = (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _)
      rw [eP]
      refine (mk_castDegree_comp _ (residualForm_degree (G := G) (hP h a eP) (h.point x y))
        (h.pointDeriv y)).symm.trans ?_
      simp only [insertionFormAt, residualFieldForm, dif_pos (hP h a eP)]
      rfl

end BVBFV

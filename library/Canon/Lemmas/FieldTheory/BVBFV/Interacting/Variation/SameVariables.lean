/-
Graphs for gauge data with the same variables and other forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic

/-!
# Other forms on the same variables

Gauge data that differ only in the propagator and the representatives have the same variables,
the same graphs, slots and signs.

* `BVBFV.GaugeData.withForms`: the same data with other forms.
* `BVBFV.isGraph_withForms`, `BVBFV.graphSlots_withForms`, `BVBFV.graphSign_withForms`.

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

/-- The same gauge data with another propagator and other representatives. -/
abbrev GaugeData.withForms (G : GaugeData n M N)
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (χ : (r : G.Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) →
      (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ) :
    GaugeData n M N :=
  { G with eta := η, chi := χ, chiDual := χ' }

variable {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
  (χ : (r : G.Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
  (χ' : (r : G.Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
theorem variableFormDegree_withForms (c : CompositeIndex ι G.Res) :
    variableFormDegree (G.withForms η χ χ') c = variableFormDegree G c := by
  rcases c with ⟨_ | _, _, _⟩ | c <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem field_withForms (h : HalfEdge V G τ l) :
    HalfEdge.field (G := G.withForms η χ χ') h = h.field := by
  rcases h with g | g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem position_withForms (h : HalfEdge V G τ l) :
    HalfEdge.position (G := G.withForms η χ χ') h = h.position := by
  rcases h with g | g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem insertionList_withForms :
    insertionList V (G.withForms η χ χ') τ l = insertionList V G τ l :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem canJoin_withForms (h h' : HalfEdge V G τ l) :
    HalfEdge.CanJoin (G := G.withForms η χ χ') h h' ↔ h.CanJoin h' := by
  exact and_congr (Iff.of_eq (congrArg₂ (fun f f' : ι ⊕ ι =>
      (∃ i, f = Sum.inl i ∧ f' = Sum.inr i) ∨ ∃ i, f = Sum.inr i ∧ f' = Sum.inl i)
    (field_withForms η χ χ' h) (field_withForms η χ χ' h'))) Iff.rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem canBeLeaf_withForms (h : HalfEdge V G τ l) (a : Fin l.length) :
    HalfEdge.CanBeLeaf (G := G.withForms η χ χ') h a ↔ h.CanBeLeaf a := by
  unfold HalfEdge.CanBeLeaf
  rw [field_withForms]

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The graphs are the same.** -/
theorem isGraph_withForms :
    IsGraph V (G.withForms η χ χ') τ l P ↔ IsGraph V G τ l P := by
  unfold IsGraph
  refine and_congr (forall_congr' fun h => forall_congr' fun h' => ?_)
    (and_congr (forall_congr' fun h => forall_congr' fun a => ?_) Iff.rfl)
  · exact imp_congr_right fun _ => and_congr Iff.rfl (canJoin_withForms η χ χ' h h')
  · exact imp_congr_right fun _ => canBeLeaf_withForms η χ χ' h a

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The slots are the same.** -/
theorem graphSlots_withForms :
    graphSlots V (G.withForms η χ χ') τ l P = graphSlots V G τ l P := by
  have hfac : HalfEdge.hasFactor (G := G.withForms η χ χ') P = HalfEdge.hasFactor P :=
    funext fun h => congrArg (fun f : ι ⊕ ι => !((P h).isLeft && f.isRight))
      (field_withForms η χ χ' h)
  exact congrArg (fun f : HalfEdge V G τ l → Bool =>
    (((List.finRange k).map fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ l)) ++
      ((List.finRange (boundaryCount G l)).map fun b =>
        (Sum.inl (Sum.inr b) : GraphSlot V G τ l)) ++
        ((insertionList V G τ l).filter f).map (Sum.inr : HalfEdge V G τ l → GraphSlot V G τ l)))
    hfac

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem slotData_withForms (s : GraphSlot V G τ l) :
    slotData (G := G.withForms η χ χ') P s = slotData P s := by
  rcases s with (v | b) | h
  · rfl
  · exact Prod.ext (congrArg (fun q : ℕ => (q : ℤ)) (variableFormDegree_withForms η χ χ' _)) rfl
  · show (((insertionDegree (G := G.withForms η χ χ') (P h) : ℕ) : ℤ),
      (slotPosition (G := G.withForms η χ χ') P (Sum.inr h)).map fun a =>
        (parameterDegree l (some a), a.1)) = slotData P (Sum.inr h)
    simp only [slotData, slotPosition, slotDegree]
    rcases P h with h' | a
    · rfl
    · exact Prod.ext (congrArg (fun q : ℕ => (q : ℤ)) (variableFormDegree_withForms η χ χ' _)) rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem rank_withForms (h : HalfEdge V G τ l) :
    HalfEdge.rank (G := G.withForms η χ χ') P h = HalfEdge.rank P h := by
  unfold HalfEdge.rank
  rw [field_withForms]
  rcases P h with h' | a <;> rcases h.field with i | i <;> simp only [position_withForms] <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The signs are the same.** -/
theorem graphSign_withForms :
    graphSign (G := G.withForms η χ χ') P = graphSign P := by
  have horder : actionOrder V (G.withForms η χ χ') τ l (HalfEdge.rank (G := G.withForms η χ χ') P) =
      actionOrder V G τ l (HalfEdge.rank P) :=
    congrArg (fun f : HalfEdge V G τ l → ℤ × ℕ =>
      ((List.finRange k).flatMap fun v => ((V.coeffDegree (τ v) : ℤ), v.1) ::
          (bulkInsertions V G τ l v).map f) ++
        (List.finRange (boundaryCount G l)).flatMap fun b =>
          (compositeDegree n (blockAt G l b).1 (blockAt G l b).2.length, k + b.1) ::
            (boundaryInsertions V G τ l b).map f)
      (funext fun h => congrArg₂ (fun f r => (fieldDegree n f, r)) (field_withForms η χ χ' h)
        (rank_withForms η χ χ' h))
  have hdata :
      (graphSlots V (G.withForms η χ χ') τ l P).map (slotData (G := G.withForms η χ χ') P) =
      (graphSlots V G τ l P).map (slotData P) :=
    (congrArg (fun S => List.map (slotData (G := G.withForms η χ χ') P) S)
      (graphSlots_withForms η χ χ')).trans
      (List.map_congr_left fun s _ => slotData_withForms η χ χ' s)
  exact congrArg₂ (fun o d => sortingSign o *
    dataSign (configurationDimension n k (boundaryCount G l) : ℤ) d) horder hdata

end BVBFV

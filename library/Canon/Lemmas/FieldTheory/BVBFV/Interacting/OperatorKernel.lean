/-
The collapsing field that gives the perturbation of the boundary operator.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SubsetSplit

/-!
# The kernel of the boundary operator

The terms of `Ω_pert` with fewer than `N` collapsing bulk vertices form a collapsing field: on a
list of composite fields on one part, each collapsed graph gives its constant times the composite
field of its external word with the form of the face, or, for the empty word, times the integral.

## Main definitions

* `BVBFV.IsOnPart`: all variables of a list are composite fields on one part.
* `BVBFV.collapseScalar`: the constant of one collapsed graph.
* `BVBFV.collapsedEntry`: what one collapsed graph puts in the place of its variables.
* `BVBFV.operatorKernel`: the collapsing field.

## Main results

* `BVBFV.coeff_perturbativeBoundaryOperator`: it gives `Ω_pert` up to any order of the vertex
  variable.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

/-- All variables of the list are composite fields on the part `inA`. -/
def IsOnPart (inA : Bool) (S : List (G.variables ι).Point) : Prop :=
  ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)

/-- The constant of one collapsed graph, the sign of moving the variables to the front apart. -/
def collapseScalar (inA : Bool) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (S : List (G.variables ι).Point)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : StateRing :=
  let f : ℤ := (k' : ℤ) * (n + 1) + (boundaryCount G S : ℤ) * n
  let ext : ℤ := ((externalInsertions V G τ S P).map fun h => fieldDegree n h.field).sum
  let dimP : ℤ := ((k' : ℤ) + 1) * (n + 1) + (boundaryCount G S : ℤ) * n
  constantCoefficient
    (((k' + 1).factorial : ℂ)⁻¹ * (((dimP + f * (ext + 1)).negOnePow : ℤˣ) : ℤ) *
      Complex.I * Complex.I ^ (k' + 1) *
      (∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ S P *
      (blockConstant n inA (externalWord V G τ S P).length)⁻¹)
    (1 + (internalEdgeCount V G τ S P : ℤ) - ((k' : ℤ) + 1) -
      (∑ b, ((blockAt G S b).2.length : ℤ)) + (externalWord V G τ S P).length)

variable [T2Space N] [CompactSpace N]

open Classical in
/-- What a collapse puts in the place of its variables: the composite field of the word with the
form, or, for the empty word, nothing, with the integral of the form as a factor. -/
def collapsedEntry (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    List (StateRing × List (G.variables ι).Point) :=
  if hJ : J ≠ [] then
    if hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q then
      [(1, [⟨Sum.inr (inA, ⟨J, hJ⟩, q), (⟨σ, hσ⟩ :
        sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)⟩])]
    else []
  else if q = n then [(constantCoefficient ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) 0, [])]
  else []

open Classical in
/-- The combination that one collapsed graph gives. -/
def graphEntry (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    List (StateRing × List (G.variables ι).Point) :=
  (collapsedEntry G oN inA (externalWord V G τ S P) _ (boundaryFaceForm V G S τ P oN inA)).map
    fun c => (PowerSeries.X ^ (k' + 1) * (collapseScalar V G inA τ S P * c.1), c.2)

open Classical in
/-- **The kernel of `Ω_pert`**, the terms with fewer than `K` bulk vertices. -/
def operatorKernel (oN : Manifold.Orientation (𝓡 n) N) (K : ℕ)
    (S : List (G.variables ι).Point) : List (StateRing × List (G.variables ι).Point) :=
  [true, false].flatMap fun inA =>
    if IsOnPart G inA S then
      (List.range K).flatMap fun k' =>
        ((Finset.univ : Finset (Fin (k' + 1) → V.Monomial)).toList.flatMap fun τ =>
          ((Finset.univ.filter (IsCollapsedGraph V G τ S inA)).toList.flatMap fun P =>
            graphEntry V G oN inA τ S P))
    else []

/-- A sum over divisions of finite sums. -/
theorem splitSum_finset_sum {W : GradedSpace} {R : Type*} [CommRing R] {α : Type*} (s : Finset α)
    (Φ : α → List W.Point → List W.Point → R) (l : List W.Point) :
    ∑ a ∈ s, splitSum (Φ a) l = splitSum (fun S T => ∑ a ∈ s, Φ a S T) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [splitSum]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, splitSum_add]

/-- The value on a concatenation. -/
theorem listKernelValue_append {W : GradedSpace} {R : Type*} [CommRing R]
    (p q : List (R × List W.Point)) (f : List W.Point → R) :
    listKernelValue (p ++ q) f = listKernelValue p f + listKernelValue q f := by
  simp [listKernelValue]

/-- The value on a flattened list of combinations. -/
theorem listKernelValue_flatMap {W : GradedSpace} {R : Type*} [CommRing R] {α : Type*} (L : List α)
    (p : α → List (R × List W.Point)) (f : List W.Point → R) :
    listKernelValue (L.flatMap p) f = (L.map fun a => listKernelValue (p a) f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [listKernelValue_append, ih]

/-- A constant and a factor come out of the value. -/
theorem listKernelValue_map_mul {W : GradedSpace} {R : Type*} [CommRing R] (a b : R)
    (p : List (R × List W.Point)) (f : List W.Point → R) :
    listKernelValue (p.map fun c => (a * (b * c.1), c.2)) f = a * (b * listKernelValue p f) := by
  simp only [listKernelValue, List.map_map, Function.comp_def, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun c _ => by ring)

/-- A sign times a constant. -/
theorem unit_mul_constantCoefficient (u : ℤˣ) (c : ℂ) (e : ℤ) :
    ((u : ℤ) : StateRing) * constantCoefficient c e = constantCoefficient (((u : ℤ) : ℂ) * c) e := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [constantCoefficient, hbarMonomial]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
variable {V} in
/-- The value after a collapse, as a value of a combination. -/
theorem collapsedValue_eq_listKernelValue (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N)
    (inA : Bool) (J : List ι) (q : ℕ) (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (F : List (G.variables ι).Point → StateRing) (T : List (G.variables ι).Point) :
    collapsedValue G oN inA J q σ F T =
      listKernelValue (collapsedEntry G oN inA J q σ) fun m => F (m ++ T) := by
  unfold collapsedValue collapsedEntry
  split_ifs with hJ hσ hq
  · simp [listKernelValue]
  · simp
  · simp [listKernelValue]
  · rw [Manifold.integral, dif_neg fun h => hq (by rwa [finrank_euclideanSpace_fin] at h)]
    simp [constantCoefficient, hbarMonomial]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
open Classical in
/-- The collapses of a given number of vertices, as a sum over divisions. -/
theorem collapseTerm_eq_splitSum (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N) (k' : ℕ)
    (F : List (G.variables ι).Point → StateRing) (l : List (G.variables ι).Point) :
    collapseTerm V G oN k' F l = splitSum (fun S T => ∑ inA : Bool, if IsOnPart G inA S then
      ∑ τ : Fin (k' + 1) → V.Monomial, ∑ P ∈ Finset.univ.filter (IsCollapsedGraph V G τ S inA),
        collapseScalar V G inA τ S P *
          listKernelValue (collapsedEntry G oN inA (externalWord V G τ S P) _
            (boundaryFaceForm V G S τ P oN inA)) fun m => F (m ++ T)
      else 0) l := by
  rw [collapseTerm, ← splitSum_finset_sum]
  refine Finset.sum_congr rfl fun inA _ => ?_
  rw [← sum_subsets_eq_splitSum, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hiff : (∀ a ∈ A, ∃ J, CompositeIndex.block? (l.get a).1 = some (inA, J)) ↔
      IsOnPart G inA (((List.finRange l.length).filter fun a => a ∈ A).map l.get) := by
    simp [IsOnPart]
  simp only [subsetTerm, mul_ite, mul_zero, Finset.mul_sum]
  refine if_congr hiff ?_ rfl
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun P _ => ?_
  rw [← collapsedValue_eq_listKernelValue G hn, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [collapseScalar, unit_mul_constantCoefficient]
  refine congrArg (fun c => constantCoefficient c _) ?_
  simp only [Units.val_mul, Int.cast_mul]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω_pert` up to the order `K`** is the operator of its kernel. -/
theorem coeff_perturbativeBoundaryOperator (hn : n ≠ 0) (oN : Manifold.Orientation (𝓡 n) N)
    {j K : ℕ} (hjK : j ≤ K) (F : List (G.variables ι).Point → StateRing)
    (l : List (G.variables ι).Point) :
    PowerSeries.coeff j (perturbativeBoundaryOperator V G oN F l) =
      PowerSeries.coeff j (collapseField (operatorKernel V G oN K) F l) := by
  classical
  have hfield : collapseField (operatorKernel V G oN K) F l =
      ∑ k' ∈ Finset.range K, PowerSeries.X ^ (k' + 1) * collapseTerm V G oN k' F l := by
    simp only [collapseTerm_eq_splitSum V G hn, ← splitSum_const_mul, splitSum_finset_sum]
    refine splitSum_congr fun S T _ => ?_
    simp only [operatorKernel, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      listKernelValue_append, Fintype.sum_bool, mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    all_goals
      split_ifs with h
      · rw [listKernelValue_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp only [listKernelValue_flatMap, Finset.sum_map_toList, Finset.mul_sum, graphEntry,
          listKernelValue_map_mul]
      · simp
  rw [perturbativeBoundaryOperator, PowerSeries.coeff_mk, hfield, map_sum]
  simp only [PowerSeries.coeff_X_pow_mul']
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun k' => by simp; omega) fun _ _ => rfl

end BVBFV

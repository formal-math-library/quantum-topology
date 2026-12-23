/-
The de Rham operator of the boundary fields on the state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.BoundaryField
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# The de Rham operator on the state

The derivation by the de Rham differential of the composite fields turns the integrals of graphs
into those of the terms of their differential at the boundary vertices.

## Main definitions

* `BVBFV.differentiatedVariable`: a variable with its field differentiated.
* `BVBFV.boundarySlotSet`: the places of the boundary vertices among the factors.

## Main results

* `BVBFV.boundaryDeRhamAux_eq_sum`
* `BVBFV.coeff_boundaryDeRhamOperator_feynmanState`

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

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The derivation as a sum over the positions of the list. -/
theorem boundaryDeRhamAux_eq_sum (F : List (G.variables ι).Point → StateRing)
    (pre l : List (G.variables ι).Point) :
    boundaryDeRhamAux G F pre l = ∑ a : Fin l.length,
      koszulSign StateRing (-1) ((G.variables ι).listDegree (pre ++ l.take a.1)) *
        ((boundaryDifferential G (l.get a)).map fun y => F (pre ++ l.set a.1 y)).sum := by
  induction l generalizing pre with
  | nil => rfl
  | cons x l ih =>
    rw [boundaryDeRhamAux, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length) _).symm
    simp [List.append_assoc]

/-- A composite variable with its field differentiated, a residual one as it is. -/
def differentiatedVariable : (G.variables ι).Point → (G.variables ι).Point
  | ⟨Sum.inl c, α⟩ => ⟨Sum.inl c, α⟩
  | ⟨Sum.inr (inA, I, q), α⟩ =>
      ⟨Sum.inr (inA, I, q + 1), signedDerivative (bif inA then G.aPart else G.aPartᶜ)
        (compositeDegree n inA I.1.length - q) q α⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Differentiating keeps the word. -/
theorem block_differentiatedVariable (x : (G.variables ι).Point) :
    CompositeIndex.block? (differentiatedVariable x).1 = CompositeIndex.block? x.1 := by
  rcases x with ⟨c | ⟨inA, I, q⟩, α⟩ <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the boundary fields on one variable. -/
theorem boundaryDifferential_eq (x : (G.variables ι).Point) :
    boundaryDifferential G x =
      if (CompositeIndex.block? x.1).isSome then [differentiatedVariable x] else [] := by
  rcases x with ⟨c | ⟨inA, I, q⟩, α⟩ <;> rfl

variable {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

open Classical in
/-- The places of the boundary vertices among the factors. -/
def boundarySlotSet (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    Finset (Fin (graphSlots V G τ l P).length) :=
  Finset.univ.filter fun i => ∃ b, (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Every slot of a graph has its place. -/
theorem exists_slot_index {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (b : Fin (boundaryCount G l)) :
    ∃ i, (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b) :=
  List.get_of_mem (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The edges of corresponding graphs are as many. -/
theorem edgeCount_graphTransport {l' : List (G.variables ι).Point}
    {e : Fin l.length ≃ Fin l'.length}
    (hf : boundaryPositions G l' = (boundaryPositions G l).map e)
    (hblock : ∀ a, CompositeIndex.block? (l'.get (e a)).1 = CompositeIndex.block? (l.get a).1)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    edgeCount V G τ l' (graphTransport V hf hblock τ P) = edgeCount V G τ l P := by
  unfold edgeCount
  congr 1
  refine (Finset.card_equiv (relabel V hf hblock τ) fun h => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphTransport_apply]
  rcases P h with u | u <;> rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- One boundary field differentiated, for one graph: the term at its vertex is integrable and the
weight of the corresponding graph with the sign of the derivation has its integral. -/
theorem graphWeight_set_differential
    (hA : IsClosed G.aPart) (hB : IsClosed G.aPartᶜ) (hconv : FeynmanStateConverges V G oM oN)
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} (hP : IsGraph V G τ l P)
    {i : Fin (graphSlots V G τ l P).length} {b : Fin (boundaryCount G l)}
    (hi : (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b))
    {a : Fin l.length} (hb : (boundaryPositions G l).get b = a) :
    IsConfigurationIntegrable oM oN (differentialTerm P i) ∧
      hbarMonomial ((((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ)) 0 *
          graphWeight V G oM oN τ (l.set a.1 (differentiatedVariable (l.get a)))
            (graphTransport V
              (boundaryPositions_setPositions (block_differentiatedVariable (l.get a)))
              (block_setPositions (block_differentiatedVariable (l.get a))) τ P) =
        hbarMonomial (graphConstant P * configurationIntegral oM oN (differentialTerm P i))
          (graphExponent P) := by
  have hasome : (CompositeIndex.block? (l.get a).1).isSome :=
    hb ▸ isSome_block_boundaryPositions b
  obtain ⟨inA, I, q, α, hla⟩ : ∃ (inA : Bool) (I : {I : List ι // I ≠ []}) (q : ℕ)
      (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q),
        l.get a = ⟨Sum.inr (inA, I, q), α⟩ := by
    revert hasome
    rcases l.get a with ⟨c | ⟨inA, I, q⟩, α⟩ <;> intro hasome
    · simp [CompositeIndex.block?] at hasome
    · exact ⟨inA, I, q, α, rfl⟩
  have hzdef : differentiatedVariable (l.get a) = _ := congrArg differentiatedVariable hla
  have hclosed : IsClosed (bif inA then G.aPart else G.aPartᶜ) := by cases inA <;> assumption
  set z := differentiatedVariable (l.get a) with hzset
  have hz : CompositeIndex.block? z.1 = CompositeIndex.block? (l.get a).1 :=
    block_differentiatedVariable _
  set hf := boundaryPositions_setPositions hz
  set hbl := block_setPositions hz
  set P' := graphTransport V hf hbl τ P
  have hP' : IsGraph V G τ (l.set a.1 z) P' :=
    (isGraph_graphTransport hf hbl (residual_setPositions hz hasome) P).mpr hP
  set u := ((G.variables ι).listDegree (l.take a.1)).negOnePow
  have hint := (hconv k τ (l.set a.1 z) P' hP').mul_left ((u : ℤ) : ℂ)
  have heq : (fun x y w => ((u : ℤ) : ℂ) * graphIntegrand V G τ (l.set a.1 z) P' x y w) = _ :=
    funext fun x => funext fun y => funext fun w =>
      graphIntegrand_set_differential hz hP i b hi hb hla hclosed hzdef x y w
  have hval := configurationIntegral_mul_left oM oN ((u : ℤ) : ℂ)
    (graphIntegrand V G τ (l.set a.1 z) P')
  rw [heq, configurationIntegral_cast oM oN (boundaryCount_relabel hf)] at hval
  rw [heq, isConfigurationIntegrable_cast oM oN (boundaryCount_relabel hf)] at hint
  refine ⟨hint, ?_⟩
  obtain ⟨hprod, hsum⟩ := prod_blockConstant_relabel hf hbl
  rw [graphWeight_eq, hbarMonomial_mul, hval, neg_one_mul, Int.negOnePow_neg, zero_add,
    graphConstant, graphConstant, graphExponent, graphExponent, edgeCount_graphTransport hf hbl,
    hprod, hsum]
  congr 1
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The places of the boundary vertices correspond to the composite variables. -/
theorem sum_boundarySlotSet {A : Type*} [AddCommMonoid A]
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (F : Fin (graphSlots V G τ l P).length → A) (W : Fin l.length → A)
    (hW : ∀ i b, (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b) →
      W ((boundaryPositions G l).get b) = F i) :
    ∑ a ∈ Finset.univ.filter (fun a => (CompositeIndex.block? (l.get a).1).isSome), W a =
      ∑ i ∈ boundarySlotSet P, F i := by
  symm
  have hget : ∀ i ∈ boundarySlotSet P, ∃ b,
      (graphSlots V G τ l P).get i = Sum.inl (Sum.inr b) := fun i hi => (Finset.mem_filter.mp hi).2
  refine Finset.sum_bij (fun i hi => (boundaryPositions G l).get (hget i hi).choose)
    (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isSome_block_boundaryPositions _⟩) ?_ ?_ ?_
  · intro i hi i' hi' h
    have hnd : (boundaryPositions G l).Nodup := (List.nodup_finRange _).filter _
    have hb := List.nodup_iff_injective_get.mp hnd h
    exact List.nodup_iff_injective_get.mp (nodup_graphSlots P)
      ((hget i hi).choose_spec.trans (hb ▸ (hget i' hi').choose_spec.symm))
  · intro a ha
    obtain ⟨b, hb⟩ := List.get_of_mem (show a ∈ boundaryPositions G l from
      List.mem_filter.mpr ⟨List.mem_finRange a, (Finset.mem_filter.mp ha).2⟩)
    obtain ⟨i, hi⟩ := exists_slot_index (P := P) b
    have hi' : i ∈ boundarySlotSet P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, b, hi⟩
    have hbb : (hget i hi').choose = b :=
      Sum.inr.inj (Sum.inl.inj ((hget i hi').choose_spec.symm.trans hi))
    exact ⟨i, hi', by rw [hbb, hb]⟩
  · exact fun i hi => (hW i _ (hget i hi).choose_spec).symm

open Classical in
/-- **The de Rham operator on the state**: the terms of the differential at the boundary
vertices, with the constant of the operator. -/
theorem coeff_boundaryDeRhamOperator_feynmanState
    (hA : IsClosed G.aPart) (hB : IsClosed G.aPartᶜ) (hconv : FeynmanStateConverges V G oM oN)
    (K : ℕ) (l : List (G.variables ι).Point) :
    PowerSeries.coeff K (boundaryDeRhamOperator G (feynmanState V G oM oN) l) =
      (K.factorial : ℂ)⁻¹ • ∑ τ : Fin K → V.Monomial,
        ∑ P ∈ Finset.univ.filter (IsGraph V G τ l),
          hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
            ∑ i ∈ boundarySlotSet P, configurationIntegral oM oN (differentialTerm P i))
            (graphExponent P + 1) := by
  set S := Finset.univ.filter fun a : Fin l.length => (CompositeIndex.block? (l.get a).1).isSome
  set W : (τ : Fin K → V.Monomial) → (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) →
      Fin l.length → LaurentPolynomial ℂ := fun τ P a =>
    hbarMonomial (((-1 * (G.variables ι).listDegree (l.take a.1)).negOnePow : ℤ) : ℂ) 0 *
      graphWeight V G oM oN τ (l.set a.1 (differentiatedVariable (l.get a)))
        (graphTransport V
          (boundaryPositions_setPositions (block_differentiatedVariable (l.get a)))
          (block_setPositions (block_differentiatedVariable (l.get a))) τ P) with hW
  have hterm : ∀ (τ : Fin K → V.Monomial), ∀ P ∈ Finset.univ.filter (IsGraph V G τ l),
      hbarMonomial ((-1) ^ (n + 1) * Complex.I) 1 * ∑ a ∈ S, W τ P a =
        hbarMonomial ((-1) ^ (n + 1) * Complex.I * graphConstant P *
          ∑ i ∈ boundarySlotSet P, configurationIntegral oM oN (differentialTerm P i))
          (graphExponent P + 1) := fun τ P hP => by
    rw [sum_boundarySlotSet P
      (fun i => hbarMonomial (graphConstant P * configurationIntegral oM oN (differentialTerm P i))
        (graphExponent P)) (W τ P) fun i b hi =>
        (graphWeight_set_differential hA hB hconv (Finset.mem_filter.mp hP).2 hi rfl).2,
      ← hbarMonomial_sum, ← Finset.mul_sum, hbarMonomial_mul, ← mul_assoc,
      add_comm (1 : ℤ) (graphExponent P)]
  rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hterm τ)]
  simp only [← Finset.mul_sum]
  rw [boundaryDeRhamOperator, coeff_constantCoefficient_mul, ← mul_smul_comm]
  congr 1
  rw [boundaryDeRhamAux_eq_sum, map_sum,
    Finset.sum_congr rfl fun τ _ => Finset.sum_comm (t := S), Finset.sum_comm (t := S),
    Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.nil_append, coeff_koszulSign_mul, boundaryDifferential_eq]
  split_ifs with ha
  · rw [List.map_singleton, List.sum_singleton, List.nil_append, coeff_feynmanState, mul_smul_comm,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_equiv (graphTransport V
      (boundaryPositions_setPositions (block_differentiatedVariable (l.get a)))
      (block_setPositions (block_differentiatedVariable (l.get a))) τ) (fun P => ?_)
      fun P _ => rfl).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isGraph_graphTransport _ _ (residual_setPositions (block_differentiatedVariable (l.get a)) ha)]
  · rw [List.map_nil, List.sum_nil, map_zero, mul_zero]

end BVBFV

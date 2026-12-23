/-
The product of the values of a field at the two ends of the mixed interval.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalPoints
import Canon.FieldTheoryResults.BVBFV.SimpleOperator

/-!
# Two fields on the mixed interval

The product of the values of a field at the two ends of the mixed interval is a state with one field
at each end.  A simple operator acts on one of the two factors at a time.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.endValueState`: the value of a field at an end.
* `FieldTheoryResults.BVBFV.IntervalWitness.endProduct`: the product of the values at the two ends.

## Main results

* `FieldTheoryResults.BVBFV.IntervalWitness.endProductValue_pair`: its value on two fields.
* `FieldTheoryResults.BVBFV.IntervalWitness.simpleOperator_endProduct`: **a simple operator acts on one factor
  at a time.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Lists

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}
  (oN : Manifold.Orientation (𝓡 n) N) {inA : Bool} (J : List ι)
  (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
  (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
  {x y : (compositeSpace n N ι ρ aPart deg).Point}

/-- The value of a simple operator on one variable. -/
theorem simpleOperator_one_variable :
    simpleOperator oN inA J L F [x] =
      (if ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then multipliedValue oN inA J L F [x] [] else 0) +
        multipliedValue oN inA J L F [] [x] := by
  have h : splits (LaurentSeries ℂ) [x] = [([x], [], 1), ([], [x], 1)] := by
    simp [splits, koszulSign, GradedSpace.listDegree]
  simp only [simpleOperator, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
    add_zero, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, if_true]
  congr!

/-- The value of a simple operator on two variables. -/
theorem simpleOperator_two_variables :
    simpleOperator oN inA J L F [x, y] =
      (if (∃ c, x.1 = Sum.inr c ∧ c.1 = inA) ∧ ∃ c, y.1 = Sum.inr c ∧ c.1 = inA then
        multipliedValue oN inA J L F [x, y] [] else 0) +
      (if ∃ c, y.1 = Sum.inr c ∧ c.1 = inA then
        koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree x.1)
          ((compositeSpace n N ι ρ aPart deg).degree y.1) *
            multipliedValue oN inA J L F [y] [x] else 0) +
      (if ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then multipliedValue oN inA J L F [x] [y] else 0) +
        multipliedValue oN inA J L F [] [x, y] := by
  have h : splits (LaurentSeries ℂ) [x, y] = [([x, y], [], 1), ([y], [x],
      koszulSign _ ((compositeSpace n N ι ρ aPart deg).degree x.1)
        ((compositeSpace n N ι ρ aPart deg).degree y.1)), ([x], [y], 1), ([], [x, y], 1)] := by
    simp [splits, GradedSpace.listDegree, koszulSign]
  simp only [simpleOperator, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
    add_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    if_true, mul_ite, mul_zero, ← add_assoc]
  congr!

end Lists

namespace IntervalWitness

open PointFunctional
open _root_.BVBFV.IntervalModel (interval)

/-- The mixed interval. -/
abbrev mixed : PolarisedManifold 0 :=
  interval IntervalPropagator.leftEnd

/-- Its boundary fields. -/
abbrev endSpace : GradedSpace :=
  boundarySpace 0 mixed.N Unit mixed.aPart

/-- The right end. -/
abbrev rightPoint : mixed.N :=
  (Sum.inr 0 : IntervalModel.Ends)

theorem rightPoint_notMem : rightPoint ∉ mixed.aPart := by
  rintro ⟨x, hx⟩
  exact Sum.inl_ne_inr hx

/-- The field of the one letter that is one at the right end and zero at the left end. -/
abbrev rightField : endSpace.Point :=
  fieldVariable false ⟨[()], List.cons_ne_nil _ _⟩ ⟨0, pointField mixed.aPartᶜ rightPoint⟩

/-- The value of a field at an end. -/
abbrev endValueState (z : mixed.N) :
    boundedOrderStates Unit Empty mixed.aPart Empty.elim mixed.boundaryOrientation :=
  letterState _ () z

theorem endValueState_rightField : (endValueState rightPoint).1 [rightField] = 1 := by
  refine (if_pos (c := ([()] : List Unit) = [()]) rfl).trans ?_
  simp [pointField, rightPoint_notMem]

theorem endValueState_left_rightField : (endValueState leftPoint).1 [rightField] = 0 := by
  refine (if_pos (c := ([()] : List Unit) = [()]) rfl).trans ?_
  simp [pointField]

theorem endValueState_right_leftField : (endValueState rightPoint).1 [leftField] = 0 := by
  refine (if_pos (c := ([()] : List Unit) = [()]) rfl).trans ?_
  simp [pointField]

/-- The value of a field at an end has no powers of `ħ`. -/
theorem coeff_endValueState {z : mixed.N} {l : List endSpace.Point} {e : ℤ} (he : e ≠ 0) :
    ((endValueState z).1 l).coeff e = 0 := by
  by_cases hl : l.length = 1
  · obtain ⟨⟨j | ⟨b, I, q⟩, α⟩, rfl⟩ := List.length_eq_one_iff.1 hl
    · rfl
    · show (endValue mixed.aPart () z 0 1 [⟨Sum.inr (b, I, q), α⟩]).coeff e = 0
      rw [endValue]
      split_ifs
      · exact HahnSeries.coeff_single_of_ne he
      · rfl
  · exact congrArg (HahnSeries.coeff · e) (endValue_of_length (aPart := mixed.aPart) () z 0 1 hl)

/-- It vanishes on composite fields of several letters. -/
theorem endValueState_of_letters (z : mixed.N) {b : Bool} {I : {I : List Unit // I ≠ []}} {q : ℕ}
    (hI : I.1 ≠ [()]) (α : sideForms 0 mixed.N (bif b then mixed.aPart else mixed.aPartᶜ) q) :
    (endValueState z).1 [⟨Sum.inr (b, I, q), α⟩] = 0 :=
  if_neg hI

/-- The product of the values at the two ends, as a functional. -/
def endProductValue : List endSpace.Point → LaurentSeries ℂ :=
  mul (endValueState leftPoint).1 (endValueState rightPoint).1

/-- It takes two fields. -/
theorem endProductValue_of_length {l : List endSpace.Point} (h : l.length ≠ 2) :
    endProductValue l = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  have h1 := (length_and_degree_of_mem_splits hs).1
  have h0 : ∀ z {k : List endSpace.Point}, k.length ≠ 1 → (endValueState z).1 k = 0 := fun z k hk =>
    endValue_of_length () z 0 1 hk
  by_cases h2 : s.1.length = 1
  · rw [h0 _ (k := s.2.1) (by omega), mul_zero, mul_zero]
  · rw [h0 _ h2, zero_mul, mul_zero]

/-- Its value on two fields. -/
theorem endProductValue_pair (x y : endSpace.Point) : endProductValue [x, y] =
    (endValueState leftPoint).1 [x] * (endValueState rightPoint).1 [y] +
      koszulSign (LaurentSeries ℂ) (endSpace.degree x.1) (endSpace.degree y.1) *
        ((endValueState leftPoint).1 [y] * (endValueState rightPoint).1 [x]) := by
  have h0 : ∀ z, (endValueState z).1 ([] : List endSpace.Point) = 0 := fun _ => rfl
  simp [endProductValue, mul, splits, h0, GradedSpace.listDegree, add_comm]

/-- It has no negative powers of `ħ`. -/
theorem coeff_endProductValue {l : List endSpace.Point} {e : ℤ} (he : e < 0) :
    (endProductValue l).coeff e = 0 := by
  by_cases hl : l.length = 2
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    have h : ∀ k k', ((endValueState leftPoint).1 k * (endValueState rightPoint).1 k').coeff e =
        0 := fun k k' => coeff_mul_eq_zero (k := 0) (m := 0)
      (fun i hi => coeff_endValueState hi.ne) (fun i hi => coeff_endValueState hi.ne) (by linarith)
    rw [endProductValue_pair, HahnSeries.coeff_add, h, zero_add, koszulSign, ← zsmul_eq_mul,
      HahnSeries.coeff_smul, h, smul_zero]
  · rw [endProductValue_of_length hl]
    rfl

/-- **The product of the values at the two ends**, as a state. -/
def endProduct :
    boundedOrderStates Unit Empty mixed.aPart Empty.elim mixed.boundaryOrientation := by
  refine ⟨endProductValue, (mem_stateSpace_iff_of_dim_zero _).2
    ⟨mul_mem (endValue_mem _ _ _ _) (endValue_mem _ _ _ _), fun pre post inA u v a b q α => ?_⟩, 0,
      fun l e he => ?_⟩
  · have h0 : ∀ (I : {I : List Unit // I ≠ []}) (hI : I.1 ≠ [()]),
        endProductValue (pre ++ ⟨Sum.inr (inA, I, q), α⟩ :: post) = 0 := fun I hI => by
      by_cases hl : (pre ++ (⟨Sum.inr (inA, I, q), α⟩ : endSpace.Point) :: post).length = 2
      · have h1 := fun z => endValueState_of_letters z hI α
        obtain ⟨y, w, hyw⟩ := List.length_eq_two.1 hl
        have hm : (⟨Sum.inr (inA, I, q), α⟩ : endSpace.Point) ∈ [y, w] :=
          hyw ▸ List.mem_append_right _ (List.mem_cons_self ..)
        rw [hyw, endProductValue_pair]
        rcases List.mem_pair.1 hm with rfl | rfl <;> simp [h1]
      · exact endProductValue_of_length hl
    have h2 : ∀ a b : Unit, u ++ a :: b :: v ≠ [()] := fun a b h => by
      have := congrArg List.length h
      simp at this
      omega
    exact (h0 ⟨u ++ a :: b :: v, by simp⟩ (h2 a b)).trans ((congrArg _
      (h0 ⟨u ++ b :: a :: v, by simp⟩ (h2 b a))).trans (mul_zero _)).symm
  · have h : 0 ≤ listWeight l := List.sum_nonneg fun x hx => by
      obtain ⟨⟨_ | _, _⟩, -, rfl⟩ := List.mem_map.1 hx <;> simp
    exact coeff_endProductValue (by linarith)

/-- The value at a field of a functional of another number of fields. -/
theorem valueAtField_eq_zero {inA : Bool} {J : List Unit} {m : ℕ}
    (σ : LaurentSeries ℂ × SideForm 0 mixed.N (bif inA then mixed.aPart else mixed.aPartᶜ))
    {F : List endSpace.Point → LaurentSeries ℂ} (hF : ∀ l, l.length ≠ m → F l = 0)
    {l : List endSpace.Point} (hl : l.length + (if J = [] then 0 else 1) ≠ m) :
    valueAtField mixed.boundaryOrientation inA J σ F l = 0 := by
  rw [valueAtField]
  split_ifs with hJ h0
  · rw [finsum_eq_zero_of_forall_eq_zero, mul_zero]
    intro y
    rw [hF _ (by simpa [hJ] using hl), smul_zero]
  · exact absurd rfl h0
  · rw [hF _ (by simpa [hJ] using hl), mul_zero]

/-- The value of a field that is taken off a point. -/
theorem endValueState_awayFrom (y z : mixed.N) (x : endSpace.Point) :
    (endValueState z).1 [awayFrom rfl y x] = if z = y then 0 else (endValueState z).1 [x] := by
  obtain ⟨j | ⟨b, I, q⟩, α⟩ := x
  · exact j.2.2.elim
  · by_cases hI : I.1 = [()]
    · refine (if_pos hI).trans ?_
      by_cases hz : z = y
      · simp [removePoint, hz]
      · rw [if_neg hz]
        refine Eq.trans ?_ (if_pos hI).symm
        simp [removePoint, hz]
    · refine (if_neg hI).trans ?_
      split_ifs
      exacts [rfl, (if_neg hI).symm]

/-- At a point one of the two ends is taken off. -/
theorem valueAtField_endProduct {inA : Bool}
    (σ : LaurentSeries ℂ × SideForm 0 mixed.N (bif inA then mixed.aPart else mixed.aPartᶜ)) :
    valueAtField mixed.boundaryOrientation inA [] σ endProduct.1 [leftField, rightField] =
      valueAtField mixed.boundaryOrientation inA [] σ (endValueState leftPoint).1 [leftField] +
        valueAtField mixed.boundaryOrientation inA [] σ (endValueState rightPoint).1 [rightField] -
          valueAtField mixed.boundaryOrientation inA [] σ
            (one : List endSpace.Point → LaurentSeries ℂ) [] := by
  simp only [valueAtField, dif_pos]
  rw [← mul_add, ← mul_sub, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
    ← finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  refine congrArg _ (finsum_congr fun y => ?_)
  rw [← smul_add, ← smul_sub]
  refine congrArg _ ((endProductValue_pair _ _).trans ?_)
  have h1 : (endValueState leftPoint).1 [leftField] = 1 := endState_leftField
  simp only [List.map_cons, List.map_nil, endValueState_awayFrom, endValueState_left_rightField,
    endValueState_right_leftField, endValueState_rightField, h1, one, ite_self, mul_zero,
    add_zero]
  rcases y with y | y <;> obtain rfl := Subsingleton.elim y 0
  · simp
  · simp

/-- A field put in at an end is the field of its factor. -/
theorem valueAtField_endProduct_single {J : List Unit} (hJ : J ≠ []) :
    (∀ σ : LaurentSeries ℂ × SideForm 0 mixed.N mixed.aPart,
      valueAtField mixed.boundaryOrientation true J σ endProduct.1 [rightField] =
        valueAtField mixed.boundaryOrientation true J σ (endValueState leftPoint).1 []) ∧
    ∀ σ : LaurentSeries ℂ × SideForm 0 mixed.N mixed.aPartᶜ,
      koszulSign (LaurentSeries ℂ) (endSpace.degree leftField.1) (endSpace.degree rightField.1) *
        valueAtField mixed.boundaryOrientation false J σ endProduct.1 [leftField] =
          valueAtField mixed.boundaryOrientation false J σ (endValueState rightPoint).1 [] := by
  have h1 : (endValueState leftPoint).1 [leftField] = 1 := endState_leftField
  refine ⟨fun σ => ?_, fun σ => ?_⟩
  · rw [valueAtField, valueAtField, dif_neg hJ, dif_neg hJ]
    refine congrArg _ ((endProductValue_pair _ _).trans ?_)
    rw [endValueState_rightField, endValueState_left_rightField, zero_mul, mul_zero, add_zero,
      mul_one]
  · rw [valueAtField, valueAtField, dif_neg hJ, dif_neg hJ, mul_left_comm]
    refine congrArg _ ((congrArg _ (endProductValue_pair _ _)).trans ?_)
    rw [endValueState_right_leftField, h1, mul_zero, zero_add, one_mul]
    by_cases hJ' : J = [()]
    · subst hJ'
      obtain ⟨r, q, β⟩ := σ
      by_cases hq : q = 0
      · subst hq
        rw [← mul_assoc, koszulSign_comm]
        exact (congrArg (· * _) (koszulSign_mul_self _ _)).trans (one_mul _)
      · have h2 : (endValueState rightPoint).1 [⟨Sum.inr (false, ⟨[()], hJ⟩, q), β⟩] = 0 := by
          rw [ResidualStates.sideForms_eq_zero hq β]
          refine (if_pos rfl).trans ?_
          simp
        rw [h2, mul_zero, mul_zero]
    · rw [endValueState_of_letters _ hJ', mul_zero, mul_zero]

/-- **A simple operator acts on one factor at a time**: its value on the product is the sum of the
values with one of the two factors left alone, less the one with both left alone. -/
theorem simpleOperator_endProduct (inA : Bool) (J : List Unit)
    (L : List (List Unit) → SideForm 0 mixed.N (bif inA then mixed.aPart else mixed.aPartᶜ)) :
    simpleOperator mixed.boundaryOrientation inA J L endProduct.1 [leftField, rightField] =
      simpleOperator mixed.boundaryOrientation inA J L (endValueState leftPoint).1 [leftField] +
        simpleOperator mixed.boundaryOrientation inA J L (endValueState rightPoint).1 [rightField] -
          simpleOperator mixed.boundaryOrientation inA J L
            (one : List endSpace.Point → LaurentSeries ℂ) [] := by
  have h2 : ∀ l, l.length ≠ 2 → endProduct.1 l = 0 := fun l hl => endProductValue_of_length hl
  have h1 : ∀ z, ∀ l : List endSpace.Point, l.length ≠ 1 → (endValueState z).1 l = 0 :=
    fun z l hl => PointFunctional.endValue_of_length () z 0 1 hl
  have h0 : ∀ l : List endSpace.Point, l.length ≠ 0 → (one l : LaurentSeries ℂ) = 0 :=
    fun l hl => if_neg hl
  have hv : ∀ (F : List endSpace.Point → LaurentSeries ℂ) r,
      multipliedValue mixed.boundaryOrientation inA J L F [] r =
        valueAtField mixed.boundaryOrientation inA J (1, L []) F r := fun F r => by
    simp [multipliedValue, lettersOut]
  have hv' : ∀ (x : endSpace.Point) (_ : fieldWord x = [()])
      (F : List endSpace.Point → LaurentSeries ℂ) r,
      multipliedValue mixed.boundaryOrientation inA J L F [x] r =
        valueAtField mixed.boundaryOrientation inA J (timesField (1, L [[()]]) x) F r :=
    fun x hx F r => by
      simp [multipliedValue, hx, lettersOut, wordSplits]
  have hl : (∃ c, leftField.1 = Sum.inr c ∧ c.1 = inA) ↔ inA = true :=
    ⟨fun ⟨c, h, h'⟩ => h' ▸ Sum.inr.inj h ▸ rfl, fun h => ⟨_, rfl, h.symm⟩⟩
  have hr : (∃ c, rightField.1 = Sum.inr c ∧ c.1 = inA) ↔ inA = false :=
    ⟨fun ⟨c, h, h'⟩ => h' ▸ Sum.inr.inj h ▸ rfl, fun h => ⟨_, rfl, h.symm⟩⟩
  have hn : simpleOperator mixed.boundaryOrientation inA J L
      (one : List endSpace.Point → LaurentSeries ℂ) [] =
        valueAtField mixed.boundaryOrientation inA J (1, L [])
          (one : List endSpace.Point → LaurentSeries ℂ) [] := by
    simp [simpleOperator, splits, hv]
  have hb : ¬(inA = true ∧ inA = false) := fun h => Bool.noConfusion (h.1.symm.trans h.2)
  rw [simpleOperator_one_variable, simpleOperator_one_variable, simpleOperator_two_variables, hn]
  simp only [hl, hr, hv, if_neg hb, zero_add]
  by_cases hJ : J = []
  · subst hJ
    have h3 : ∀ (x : endSpace.Point) (hx : fieldWord x = [()]) (y : endSpace.Point),
        multipliedValue mixed.boundaryOrientation inA [] L endProduct.1 [x] [y] = 0 ∧
          ∀ z, multipliedValue mixed.boundaryOrientation inA [] L (endValueState z).1 [x] [] = 0 :=
      fun x hx y => ⟨(hv' x hx _ _).trans (valueAtField_eq_zero _ h2 (by simp)), fun z =>
        (hv' x hx _ _).trans (valueAtField_eq_zero _ (h1 z) (by simp))⟩
    rw [(h3 _ rfl _).1, (h3 _ rfl _).1, (h3 _ rfl leftField).2, (h3 _ rfl leftField).2, mul_zero]
    simp only [ite_self, zero_add]
    exact valueAtField_endProduct _
  · rw [valueAtField_eq_zero _ h2 (by simp [hJ]), valueAtField_eq_zero _ (h1 _) (by simp [hJ]),
      valueAtField_eq_zero _ (h1 _) (by simp [hJ]), valueAtField_eq_zero _ h0 (by simp [hJ]),
      add_zero, add_zero, add_zero, sub_zero, hv' _ rfl, hv' _ rfl, hv' _ rfl, hv' _ rfl]
    cases inA
    · simpa using (valueAtField_endProduct_single hJ).2 _
    · simpa using (valueAtField_endProduct_single hJ).1 _

end IntervalWitness

end FieldTheoryResults.BVBFV

end

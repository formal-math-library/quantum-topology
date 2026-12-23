import Canon.FieldTheoryResults.BVBFV.BoundedOrder
import Canon.FieldTheoryResults.BVBFV.StateSpace.Sanity
import Canon.Lemmas.FieldTheoryResults.BVBFV.SideForm
import Canon.Lemmas.QuantisationTheory.BVBFV.WordPowers

noncomputable section

namespace FieldTheoryResults.BVBFV.BoundedOrderSanity

open scoped Manifold ContDiff Classical
open _root_.BVBFV

set_option maxSynthPendingDepth 3

section BoundedOrder

/-- The empty boundary has the charts of a curve. -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Empty :=
  ChartedSpace.empty _ _

/-- The empty boundary is smooth. -/
local instance : IsManifold (𝓡 1) ∞ Empty where
  compatible := fun h => absurd h (Set.notMem_empty _)

/-- The weight counts the letters of a composite field and one for a residual variable. -/
theorem listWeight_values (α : sideForms 1 Empty (∅ : Set Empty) 0) :
    listWeight (n := 1) (N := Empty) (ι := Unit) (ρ := Unit) (aPart := (∅ : Set Empty))
      (deg := fun _ => 0) [⟨Sum.inl (false, (), ()), (1 : ℝ)⟩,
        fieldVariable true ⟨[(), ()], List.cons_ne_nil _ _⟩ ⟨0, α⟩] = 3 :=
  rfl

/-- The value of a variable that is the `B`-residual coordinate, zero for the others. -/
def residualValue : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point → ℝ
  | ⟨Sum.inl (false, _, _), v⟩ => v
  | _ => 0

/-- The powers of the residual coordinate, the one of degree `m` times `ħ ^ w m`. -/
def residualPowers (w : ℕ → ℤ)
    (l : List (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point) :
    LaurentSeries ℂ :=
  HahnSeries.single (w l.length) (((l.map residualValue).prod : ℝ) : ℂ)

/-- A list with a field on the empty boundary has zero residual powers. -/
theorem residualPowers_eq_zero (w : ℕ → ℤ)
    {l : List (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point}
    {c : Bool × {I : List Unit // I ≠ []} × ℕ} {α} (h : ⟨Sum.inr c, α⟩ ∈ l) :
    residualPowers w l = 0 := by
  rw [residualPowers, List.prod_eq_zero (List.mem_map.2 ⟨_, h, rfl⟩)]
  simp

theorem residualValue_add (i : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Index)
    (v v' : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).space i) :
    residualValue ⟨i, v + v'⟩ = residualValue ⟨i, v⟩ + residualValue ⟨i, v'⟩ := by
  match i, v, v' with
  | Sum.inl (false, _, _), _, _ => rfl
  | Sum.inl (true, _, _), _, _ => exact (add_zero 0).symm
  | Sum.inr _, _, _ => exact (add_zero 0).symm

theorem residualValue_smul (i : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Index)
    (r : ℝ) (v : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).space i) :
    residualValue ⟨i, r • v⟩ = r * residualValue ⟨i, v⟩ := by
  match i, v with
  | Sum.inl (false, _, _), _ => rfl
  | Sum.inl (true, _, _), _ => exact (mul_zero r).symm
  | Sum.inr _, _ => exact (mul_zero r).symm

theorem koszulSign_residualValue
    (x y : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point) :
    residualValue x * residualValue y = 0 ∨ koszulSign (LaurentSeries ℂ)
      ((compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).degree x.1)
      ((compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).degree y.1) = 1 := by
  match x, y with
  | ⟨Sum.inl (false, _, _), _⟩, ⟨Sum.inl (false, _, _), _⟩ =>
    right
    simp [koszulSign, compositeSpace]
    norm_num
  | ⟨Sum.inl (true, _, _), _⟩, _ => exact Or.inl (zero_mul _)
  | ⟨Sum.inr _, _⟩, _ => exact Or.inl (zero_mul _)
  | _, ⟨Sum.inl (true, _, _), _⟩ => exact Or.inl (mul_zero _)
  | _, ⟨Sum.inr _, _⟩ => exact Or.inl (mul_zero _)

/-- The residual powers are states on the empty boundary. -/
theorem residualPowers_mem (w : ℕ → ℤ) (o : Manifold.Orientation (𝓡 1) Empty) :
    residualPowers w ∈ stateSpace Unit (∅ : Set Empty) Unit (fun _ => 0) o := by
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v a b q α => ?_, fun r k c => ?_⟩
  · simp only [residualPowers, List.length_append, List.length_cons, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons, residualValue_add]
    rw [← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  · simp only [residualPowers, List.length_append, List.length_cons, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons, residualValue_smul]
    rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    erw [HahnSeries.single_mul_single]
    rw [zero_add]
    congr 1
    push_cast
    show _ = _
    rw [show (algebraMap ℝ ℂ) r = (r : ℂ) from rfl]
    ring
  · simp only [residualPowers, List.length_append, List.length_cons, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons]
    rcases koszulSign_residualValue x y with h | h
    · have h1 : ∀ a b : ℝ, a * (residualValue x * (residualValue y * b)) = 0 := fun a b => by
        rw [← mul_assoc (residualValue x), h, zero_mul, mul_zero]
      have h2 : ∀ a b : ℝ, a * (residualValue y * (residualValue x * b)) = 0 := fun a b => by
        rw [← mul_assoc (residualValue y), mul_comm (residualValue y), h, zero_mul, mul_zero]
      simp [h1, h2]
    · rw [h, one_mul]
      congr 1
      push_cast
      ring
  · exact (residualPowers_eq_zero w (List.mem_append_right _ List.mem_cons_self)).trans
      ((mul_eq_zero_of_right _
        (residualPowers_eq_zero w (List.mem_append_right _ List.mem_cons_self))).symm)
  · refine ⟨⟨w (r.length + k), fun e he q β => ?_⟩, fun e => ?_⟩
    · simp only [orderCoefficient, residualPowers, variableList, List.length_append,
        List.length_map, List.length_ofFn]
      exact HahnSeries.coeff_single_of_ne he.ne
    · rcases k with _ | k
      · obtain ⟨ts, hv⟩ := (((StateSpaceSanity.one_mem_stateSpace (n := 1) (N := Empty)
          (ι := Unit) (ρ := Unit) (aPart := (∅ : Set Empty)) (deg := fun _ => 0) o).2.2
            [] 0 c).2 0).const_mul ((residualPowers w (r.map residualVariable)).coeff e)
        refine ⟨ts, fun q β => Eq.trans ?_ (hv q β)⟩
        simp [orderCoefficient, variableList, BVBFV.one]
      · refine ⟨[], fun q β => ?_⟩
        simp only [orderCoefficient, variableList, List.ofFn_succ]
        refine (congrArg (fun z => HahnSeries.coeff z e)
          (residualPowers_eq_zero w (List.mem_append_right _ List.mem_cons_self))).trans ?_
        rfl

/-- **Residual variables count**: powers with `ħ ^ (-⌊m/2⌋)` in degree `m` have bounded order. -/
theorem residualPowers_mem_boundedOrderStates (o : Manifold.Orientation (𝓡 1) Empty) :
    residualPowers (fun m => -((m / 2 : ℕ) : ℤ)) ∈
      boundedOrderStates Unit Unit (∅ : Set Empty) (fun _ => 0) o := by
  refine ⟨residualPowers_mem _ o, 0, fun l e he => ?_⟩
  have hw : ∀ l : List (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point,
      (l.length : ℤ) ≤ listWeight l := by
    intro l
    induction l with
    | nil => simp [listWeight]
    | cons x l ih =>
      rcases x with ⟨i | ⟨b, I, q⟩, v⟩
      · simp [listWeight] at ih ⊢
        linarith
      · have : 1 ≤ I.1.length := List.length_pos_iff.2 I.2
        simp [listWeight] at ih ⊢
        omega
  refine HahnSeries.coeff_single_of_ne fun h => ?_
  have := hw l
  simp only at h
  omega

/-- **States of unbounded order are excluded**: powers with `ħ ^ (-m)` in degree `m`. -/
theorem not_residualPowers_mem_boundedOrderStates (o : Manifold.Orientation (𝓡 1) Empty) :
    residualPowers (fun m => -(m : ℤ)) ∉
      boundedOrderStates Unit Unit (∅ : Set Empty) (fun _ => 0) o := by
  rintro ⟨-, c, hc⟩
  let x : (compositeSpace 1 Empty Unit Unit (∅ : Set Empty) fun _ => 0).Point :=
    ⟨Sum.inl (false, (), ()), (1 : ℝ)⟩
  let m : ℕ := (-c).toNat + 1
  have hw : listWeight (List.replicate m x) = m := by
    simp only [listWeight, List.map_replicate]
    rw [List.sum_replicate, show x.1.elim (fun _ => (1 : ℤ)) (fun c => (c.2.1.1.length : ℤ)) = 1
      from rfl, nsmul_eq_mul, mul_one]
  have h := hc (List.replicate m x) (-(m : ℤ)) (by rw [hw]; omega)
  rw [residualPowers, List.map_replicate, show residualValue x = 1 from rfl, List.prod_replicate,
    one_pow, List.length_replicate, HahnSeries.coeff_single_same] at h
  norm_num at h

/-- **Bounded order is not enough**: a formal functional of bounded order that orders the letters
is no such state. -/
theorem exists_formal_bounded_not_state :
    ∃ F : List (compositeSpace 0 (EuclideanSpace ℝ (Fin 0)) Bool Empty
        (∅ : Set (EuclideanSpace ℝ (Fin 0))) Empty.elim).Point → LaurentSeries ℂ,
      F ∈ formalFunctionals _ (LaurentSeries ℂ) ∧
        (∃ c : ℤ, ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0) ∧
        F ∉ boundedOrderStates Bool Empty (∅ : Set (EuclideanSpace ℝ (Fin 0))) Empty.elim
          (Manifold.Orientation.euclidean 0) := by
  refine ⟨StateSpaceSanity.twoLetterValue true false, StateSpaceSanity.oneField_mem,
    ⟨0, fun l e he => ?_⟩, fun h => StateSpaceSanity.ordered_not_mem_stateSpace h.1⟩
  have hw : 0 ≤ listWeight l := by
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨⟨i | c, v⟩, -, rfl⟩ := List.mem_map.1 hz
    · exact i.2.2.elim
    · exact Int.natCast_nonneg _
  have hne : e ≠ 0 := fun h => by omega
  unfold StateSpaceSanity.twoLetterValue StateSpaceSanity.oneField
  split <;> (try split_ifs) <;> simp [hne]

/-- **A composite field counts its letters**: bounded order allows states in which twice the power
of `ħ` plus the number of fields is unbounded below, as powers of a field of two letters are. -/
theorem exists_bounded_unbounded_in_fields :
    ∃ F ∈ boundedOrderStates Bool Empty (∅ : Set (EuclideanSpace ℝ (Fin 0))) Empty.elim
        (Manifold.Orientation.euclidean 0),
      ∀ c : ℤ, ∃ l e, 2 * e + (l.length : ℤ) < c ∧ (F l).coeff e ≠ 0 :=
  ⟨_, QuantisationTheory.BVBFV.WordPowers.wordPowers_mem,
    QuantisationTheory.BVBFV.WordPowers.exists_wordPowers_coeff_ne_zero⟩

end BoundedOrder

end FieldTheoryResults.BVBFV.BoundedOrderSanity

end

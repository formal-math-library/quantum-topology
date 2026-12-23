/-
The matrices of the field theory of circles and one interval.
-/
import Canon.Lemmas.BarNatan.IntervalClosure
import Mathlib.Algebra.DualNumber

/-!
# The matrices of a surface with one interval

A surface between circles beside one interval has, between two states of the circles, a
coefficient in `A = R[X]/(X²)`: read off from the closed-up surface, the marked circle carrying `1`
at the bottom and either `1` or `X` at the top.

## Main results

* `BarNatan.Cobordism.intervalEntry_comp`, `BarNatan.Cobordism.intervalEntry_id`: functoriality.
-/

namespace BarNatan

open Finset

/-- The marked circle of a closed-up smoothing. -/
def Smoothing.markedLoop (O : Smoothing 2) : O.closeInterval.Loop := (none : Option O.Loop)

/-- A circle as a circle of the closed-up smoothing. -/
def Smoothing.otherLoop (O : Smoothing 2) : O.Loop ↪ O.closeInterval.Loop :=
  ⟨fun l => (some l : Option O.Loop), fun _ _ h => Option.some_injective _ h⟩

theorem Smoothing.markedLoop_notMem {O : Smoothing 2} (S : Finset O.Loop) :
    O.markedLoop ∉ S.map O.otherLoop := fun h => by
  obtain ⟨l, -, hl⟩ := Finset.mem_map.1 h
  exact Option.some_ne_none l hl

/-- A circle of a closed-up smoothing is the marked circle or one of the others. -/
theorem Smoothing.card_filter_closeInterval (O : Smoothing 2) (p : O.closeInterval.Loop → Prop)
    [DecidablePred p] :
    #{o | p o} = (if p O.markedLoop then 1 else 0) + #{a | p (O.otherLoop a)} := by
  rw [card_filter, card_filter]
  exact Fintype.sum_option (α := O.Loop)
    (fun o => (fun o' : O.closeInterval.Loop => if p o' then 1 else 0) o)

/-- A state of the circles as a state of the closed-up smoothing in which the marked circle
carries `1`. -/
def Smoothing.plainState {O : Smoothing 2} (S : Finset O.Loop) : Finset O.closeInterval.Loop :=
  S.map O.otherLoop

/-- A state of the circles as a state of the closed-up smoothing in which the marked circle
carries `X`. -/
def Smoothing.markedState {O : Smoothing 2} (S : Finset O.Loop) : Finset O.closeInterval.Loop :=
  insert O.markedLoop (S.map O.otherLoop)

/-- The sum over the states of a closed-up smoothing, split by the marked circle. -/
theorem sum_closeInterval_states {O : Smoothing 2} {M : Type*} [AddCommMonoid M]
    (f : Finset O.closeInterval.Loop → M) :
    ∑ T, f T = ∑ S : Finset O.Loop, (f (Smoothing.plainState S) + f (Smoothing.markedState S)) := by
  have hu : (univ : Finset O.closeInterval.Loop) =
      insert O.markedLoop (univ.map O.otherLoop) := by
    refine (eq_univ_of_forall fun o => ?_).symm
    cases o with
    | none => exact mem_insert_self _ _
    | some l => exact mem_insert_of_mem (mem_map_of_mem O.otherLoop (mem_univ l))
  rw [← powerset_univ, hu, sum_powerset_insert (Smoothing.markedLoop_notMem _), ← sum_add_distrib,
    Finset.map_eq_image, Finset.powerset_image,
    sum_image fun _ _ _ _ h => Finset.image_injective O.otherLoop.injective h, powerset_univ]
  simp only [← Finset.map_eq_image]
  rfl

namespace Cobordism

variable {R : Type*} [CommRing R] (c : R) {O O' O'' : Smoothing 2}

/-- The coefficient in `A` of a surface with one interval between two states of the circles. -/
def intervalEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) : DualNumber R :=
  TrivSqZeroExt.inl
      (deformedEntry c C.closeInterval (Smoothing.plainState S) (Smoothing.plainState S')) +
    TrivSqZeroExt.inr
      (deformedEntry c C.closeInterval (Smoothing.plainState S) (Smoothing.markedState S'))

theorem fst_intervalEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    (intervalEntry c C S S').fst =
      deformedEntry c C.closeInterval (Smoothing.plainState S) (Smoothing.plainState S') := by
  simp [intervalEntry]

theorem snd_intervalEntry (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    (intervalEntry c C S S').snd =
      deformedEntry c C.closeInterval (Smoothing.plainState S) (Smoothing.markedState S') := by
  simp [intervalEntry]

/-- The marks of a closed-up surface, by the marks of the circles and of the two marked
circles. -/
theorem markCount_closeInterval (C : Cobordism O O') (x : Port O.closeInterval O'.closeInterval)
    (T : Finset O.closeInterval.Loop) (T' : Finset O'.closeInterval.Loop) :
    markCount T T' (C.closeInterval.cls x) =
      #{l : O.Loop | O.otherLoop l ∈ T ∧ C.rel.r (closePort x) (Sum.inr (Sum.inl l))} +
        #{l : O'.Loop | O'.otherLoop l ∉ T' ∧ C.rel.r (closePort x) (Sum.inr (Sum.inr l))} +
      (if C.rel.r (closePort x) (Sum.inl 0) then
        (if O.markedLoop ∈ T then 1 else 0) + (if O'.markedLoop ∉ T' then 1 else 0)
      else 0) := by
  have e1 : #{l ∈ T | Sum.inr (Sum.inl l) ∈ C.closeInterval.cls x} =
      (if O.markedLoop ∈ T ∧ C.rel.r (closePort x) (Sum.inl 0) then 1 else 0) +
      #{l : O.Loop | O.otherLoop l ∈ T ∧ C.rel.r (closePort x) (Sum.inr (Sum.inl l))} := by
    have h := O.card_filter_closeInterval fun o =>
      o ∈ T ∧ C.closeInterval.rel.r x (Sum.inr (Sum.inl o))
    refine Eq.trans (congrArg card ?_) h
    ext o
    simp only [mem_filter, mem_cls, mem_univ, true_and]
  have e2 : #{l ∈ T'ᶜ | Sum.inr (Sum.inr l) ∈ C.closeInterval.cls x} =
      (if O'.markedLoop ∉ T' ∧ C.rel.r (closePort x) (Sum.inl 0) then 1 else 0) +
      #{l : O'.Loop | O'.otherLoop l ∉ T' ∧ C.rel.r (closePort x) (Sum.inr (Sum.inr l))} := by
    have h := O'.card_filter_closeInterval fun o =>
      o ∉ T' ∧ C.closeInterval.rel.r x (Sum.inr (Sum.inr o))
    refine Eq.trans (congrArg card ?_) h
    ext o
    simp only [mem_filter, mem_cls, mem_compl, mem_univ, true_and]
  rw [markCount, e1, e2]
  by_cases h : C.rel.r (closePort x) (Sum.inl 0)
  · simp only [h, and_true, if_true]
    omega
  · simp [h]

/-- A surface with one interval does not take `X` on the interval to `1`. -/
theorem deformedEntry_marked_plain (C : Cobordism O O') (S : Finset O.Loop) (S' : Finset O'.Loop) :
    deformedEntry c C.closeInterval (Smoothing.markedState S) (Smoothing.plainState S') = 0 := by
  let x : Port O.closeInterval O'.closeInterval := Sum.inr (Sum.inl (none : Option O.Loop))
  refine mul_eq_zero_of_left (prod_eq_zero (mem_image_of_mem _ (mem_univ x)) ?_) _
  have h := markCount_closeInterval C x (Smoothing.markedState S) (Smoothing.plainState S')
  have h2 : (if C.rel.r (closePort x) (Sum.inl 0) then
        (if O.markedLoop ∈ Smoothing.markedState S then 1 else 0) +
          (if O'.markedLoop ∉ Smoothing.plainState S' then 1 else 0)
      else 0) = 2 := by
    rw [if_pos (show C.rel.r (closePort x) (Sum.inl 0) from C.rel.refl _),
      if_pos (show O.markedLoop ∈ Smoothing.markedState S from mem_insert_self _ _),
      if_pos (show O'.markedLoop ∉ Smoothing.plainState S' from Smoothing.markedLoop_notMem S')]
  rw [h2] at h
  unfold deformedFactor
  rw [if_neg (by omega), if_neg (by omega)]

/-- A surface with one interval commutes with multiplication by `X` on the interval. -/
theorem deformedEntry_marked_marked (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    deformedEntry c C.closeInterval (Smoothing.markedState S) (Smoothing.markedState S') =
      deformedEntry c C.closeInterval (Smoothing.plainState S) (Smoothing.plainState S') := by
  unfold deformedEntry
  congr 1
  refine prod_congr rfl fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  congr 1
  rw [markCount_closeInterval, markCount_closeInterval]
  have hne : ∀ {P : Smoothing 2} (l : P.Loop), P.otherLoop l ≠ P.markedLoop :=
    fun l => Option.some_ne_none l
  simp only [Smoothing.markedState, Smoothing.plainState, mem_insert, hne, false_or, true_or,
    Smoothing.markedLoop_notMem, not_false_iff, not_true_eq_false, if_true, if_false, add_zero,
    zero_add]
  congr 1

/-- **The coefficients of a composite are the products of the coefficients.** -/
theorem intervalEntry_comp (C : Cobordism O O') (C' : Cobordism O' O'') (S : Finset O.Loop)
    (S'' : Finset O''.Loop) :
    intervalEntry c (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, intervalEntry c C S S' * intervalEntry c C' S' S'' := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_intervalEntry, closeInterval_comp, deformedEntry_comp, sum_closeInterval_states,
      TrivSqZeroExt.fst_sum]
    refine sum_congr rfl fun S' _ => ?_
    rw [TrivSqZeroExt.fst_mul, fst_intervalEntry, fst_intervalEntry, deformedEntry_marked_plain,
      mul_zero, add_zero]
  · rw [snd_intervalEntry, closeInterval_comp, deformedEntry_comp, sum_closeInterval_states,
      TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun S' _ => ?_
    rw [DualNumber.snd_mul, fst_intervalEntry, fst_intervalEntry, snd_intervalEntry,
      snd_intervalEntry, deformedEntry_marked_marked]

/-- **The coefficients of a product are those of the identity.** -/
theorem intervalEntry_id (O : Smoothing 2) (S S' : Finset O.Loop) :
    intervalEntry c (Cobordism.id O) S S' = if S = S' then 1 else 0 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_intervalEntry, closeInterval_id, deformedEntry_id]
    have h : Smoothing.plainState S = Smoothing.plainState S' ↔ S = S' :=
      (Finset.map_injective O.otherLoop).eq_iff
    by_cases hS : S = S' <;> simp [hS, h]
  · rw [snd_intervalEntry, closeInterval_id, deformedEntry_id]
    have h : Smoothing.plainState S ≠ Smoothing.markedState S' := fun e =>
      Smoothing.markedLoop_notMem S (e ▸ mem_insert_self _ _ : O.markedLoop ∈ Smoothing.plainState S)
    rw [if_neg h]
    by_cases hS : S = S' <;> simp [hS]

/-- The number of circles that carry `1` minus the number of those that carry `X`. -/
def _root_.BarNatan.Smoothing.loopDegree (O : Smoothing 2) (S : Finset O.Loop) : ℤ :=
  (Fintype.card O.Loop : ℤ) - 2 * S.card

theorem stateDegree_plainState (S : Finset O.Loop) :
    O.closeInterval.stateDegree (Smoothing.plainState S) = O.loopDegree S + 1 := by
  have hc : Fintype.card O.closeInterval.Loop = Fintype.card O.Loop + 1 := Fintype.card_option
  unfold Smoothing.stateDegree Smoothing.loopDegree
  rw [hc]
  rw [Smoothing.plainState, card_map]
  push_cast
  ring

theorem stateDegree_markedState (S : Finset O.Loop) :
    O.closeInterval.stateDegree (Smoothing.markedState S) = O.loopDegree S - 1 := by
  have hc : Fintype.card O.closeInterval.Loop = Fintype.card O.Loop + 1 := Fintype.card_option
  have hm : (Smoothing.markedState S).card = S.card + 1 := by
    rw [Smoothing.markedState, card_insert_of_notMem (Smoothing.markedLoop_notMem S), card_map]
  unfold Smoothing.stateDegree Smoothing.loopDegree
  rw [hc, hm]
  push_cast
  ring

end Cobordism

end BarNatan

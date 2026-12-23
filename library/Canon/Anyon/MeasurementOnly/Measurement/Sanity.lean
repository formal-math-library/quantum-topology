/-
Tests of adaptive measurement protocols on a qubit.
-/
import Canon.Anyon.MeasurementOnly.Measurement
import Canon.Lemmas.Anyon.MeasurementOnly.Records
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.List

/-!
# Tests of adaptive measurement protocols

The measurements of a qubit in the computational basis and in the diagonal basis, run by a fixed
list and by a protocol that alternates them until it succeeds. The probability of an outcome is
additive in its operator. For orthogonal projections of any Hilbert space a record leaves the
product of its projections divided by its norm.
-/

namespace Anyon.MeasurementSanity

open Anyon.AdaptiveProtocol Filter Topology
open scoped InnerProductSpace

/-- The squared norm of a qubit state. -/
noncomputable def qubitNormSq (v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (v 0) + Complex.normSq (v 1)

/-- The inner product of two qubit states. -/
noncomputable def qubitInner (v w : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ (v 0) * w 0 + starRingEnd ℂ (v 1) * w 1

/-- The projections of the two measurements of a qubit: `true` is the computational basis and
`false` the diagonal one. -/
noncomputable def qubitProj : Bool → Bool → (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | true, true, v => ![v 0, 0]
  | true, false, v => ![0, v 1]
  | false, true, v => ![(v 0 + v 1) / 2, (v 0 + v 1) / 2]
  | false, false, v => ![(v 0 - v 1) / 2, (v 1 - v 0) / 2]

/-- The projections are orthogonal: `⟨v|P|v⟩ = ‖P v‖²`. -/
theorem outcomeProbability_qubitProj (b o : Bool) (v : Fin 2 → ℂ) :
    outcomeProbability qubitInner (qubitProj b o) v = qubitNormSq (qubitProj b o v) := by
  cases b <;> cases o <;>
    simp [outcomeProbability, qubitInner, qubitNormSq, qubitProj, Complex.normSq_apply] <;> ring

/-- The first basis state. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- The diagonal state. -/
noncomputable def ketPlus : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℝ), ((Real.sqrt 2)⁻¹ : ℝ)]

theorem sqrt_two_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The outcomes of the computational measurement of the first basis state are certain. -/
theorem outcomeProbability_ket0 :
    outcomeProbability qubitInner (qubitProj true true) ket0 = 1 ∧
      outcomeProbability qubitInner (qubitProj true false) ket0 = 0 ∧
      outcomeProbability qubitInner (qubitProj false true) ket0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [outcomeProbability_qubitProj, qubitNormSq, qubitProj, ket0, Complex.normSq_apply]

/-- The probability is additive in the operator of the outcome, so that two exclusive outcomes
taken together have the sum of their probabilities. -/
theorem outcomeProbability_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P Q : E → E) (v : E) :
    outcomeProbability (inner ℂ) (P + Q) v =
      outcomeProbability (inner ℂ) P v + outcomeProbability (inner ℂ) Q v := by
  simp [outcomeProbability, inner_add_right]

/-- An outcome decided by a fair coin, whose operator is half the identity, has probability one
half. -/
theorem outcomeProbability_coin :
    outcomeProbability qubitInner (fun v => (1 / 2 : ℂ) • v) ket0 = 1 / 2 := by
  norm_num [outcomeProbability, qubitInner, ket0]

theorem qubitProj_diagonal_ket0 :
    qubitProj false true ket0 = ![1 / 2, 1 / 2] := by
  funext i
  fin_cases i <;> norm_num [qubitProj, ket0]

/-- The diagonal outcome of the first basis state leaves the diagonal state, of norm one. -/
theorem postMeasurement_ket0 :
    postMeasurement qubitInner (qubitProj false true) ket0 = ketPlus ∧
      qubitNormSq (postMeasurement qubitInner (qubitProj false true) ket0) = 1 := by
  have h : postMeasurement qubitInner (qubitProj false true) ket0 = ketPlus := by
    have hn : qubitNormSq (qubitProj false true ket0) = 1 / 2 := by
      norm_num [qubitNormSq, qubitProj, ket0, Complex.normSq_apply]
    have hs : (Real.sqrt (1 / 2))⁻¹ / 2 = (Real.sqrt 2)⁻¹ := by
      rw [one_div, Real.sqrt_inv, inv_inv]
      rw [eq_comm, inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [postMeasurement, outcomeProbability_qubitProj, hn, qubitProj_diagonal_ket0]
    funext i
    fin_cases i <;>
    · simp only [ketPlus, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one]
      rw [← hs]
      push_cast
      ring
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [qubitNormSq, ketPlus, Complex.normSq_apply, sqrt_two_sq]

/-- A record of a certain first measurement of the other outcome has probability zero, so the run
does not end with it; the fixed list halts after its length and not before. -/
theorem ofList_haltsWith :
    ¬ (ofList [true] : AdaptiveProtocol Bool Bool).HaltsWith qubitInner qubitProj [false] ket0 ∧
      (ofList [true] : AdaptiveProtocol Bool Bool).HaltsWith qubitInner qubitProj [true] ket0 ∧
      ¬ (ofList [true, false] : AdaptiveProtocol Bool Bool).HaltsWith qubitInner qubitProj [true]
        ket0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [HaltsWith, probability, ofList, outcomeProbability_ket0]

theorem postMeasurement_ketPlus :
    outcomeProbability qubitInner (qubitProj true false) ketPlus = 1 / 2 ∧
      postMeasurement qubitInner (qubitProj true false) ketPlus = ![0, 1] := by
  have hn : qubitNormSq (qubitProj true false ketPlus) = 1 / 2 := by
    norm_num [qubitNormSq, qubitProj, ketPlus, Complex.normSq_apply, sqrt_two_sq]
  refine ⟨(outcomeProbability_qubitProj _ _ _).trans hn, ?_⟩
  rw [postMeasurement, outcomeProbability_qubitProj, hn]
  funext i
  fin_cases i
  · simp [qubitProj]
  · simp [qubitProj, ketPlus, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

/-- The operator of a record is the product of its projections before any normalisation, the
first acting first: `+` then `1` takes `|0⟩` to `|1⟩ / 2`, and nothing follows the end. -/
theorem applyHistory_ofList :
    (ofList [false, true] : AdaptiveProtocol Bool Bool).applyHistory qubitProj [true, false] ket0 =
        ![0, 1 / 2] ∧
      (ofList [false, true] : AdaptiveProtocol Bool Bool).applyHistory qubitProj [true] ket0 =
        qubitProj false true ket0 ∧
      (ofList [false, true] : AdaptiveProtocol Bool Bool).applyHistory qubitProj [] ket0 = ket0 ∧
      (ofList [false] : AdaptiveProtocol Bool Bool).applyHistory qubitProj [true, true] ket0 =
        0 := by
  refine ⟨?_, by simp [applyHistory, ofList], by simp [applyHistory],
    by simp [applyHistory, ofList, afterFirst]⟩
  simp only [applyHistory, ofList, afterFirst, List.length_nil, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim_some]
  rw [qubitProj_diagonal_ket0]
  simp [qubitProj]

/-- The diagonal and then the computational basis: the outcomes `+`, `1` have probability one
quarter and leave the second basis state; a longer record has probability zero. -/
theorem ofList_probability :
    (ofList [false, true] : AdaptiveProtocol Bool Bool).probability qubitInner qubitProj
        [true, false] ket0 = 1 / 4 ∧
      (ofList [false, true] : AdaptiveProtocol Bool Bool).finalState qubitInner qubitProj
        [true, false] ket0 = ![0, 1] ∧
      (ofList [false, true] : AdaptiveProtocol Bool Bool).probability qubitInner qubitProj
        [true, false, true] ket0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [probability, ofList, afterFirst, outcomeProbability_ket0,
      postMeasurement_ket0, postMeasurement_ketPlus]
  · simp [finalState, ofList, afterFirst, postMeasurement_ket0, postMeasurement_ketPlus]
  · simp [probability, ofList, afterFirst]

/-- A protocol that reads the order of its outcomes: diagonal, computational, and a third time
diagonal only after the outcomes `+`, `1` in this order. -/
def orderReader : AdaptiveProtocol Bool Bool :=
  ⟨fun h => if h = [] then some false else if h.length = 1 then some true
    else if h = [true, false] then some false else none⟩

/-- The records are read oldest first: the protocol that goes on after `+`, `1` records `+`, `1`,
`+` with probability one eighth, and has halted after the outcomes `-`, `0`. -/
theorem orderReader_probability :
    orderReader.probability qubitInner qubitProj [true, false, true] ket0 = 1 / 8 ∧
      orderReader.probability qubitInner qubitProj [false, true, true] ket0 = 0 := by
  have h3 : outcomeProbability qubitInner (qubitProj false true) ![0, 1] = 1 / 2 := by
    norm_num [outcomeProbability_qubitProj, qubitNormSq, qubitProj, Complex.normSq_apply]
  refine ⟨?_, ?_⟩
  · simp [probability, orderReader, afterFirst, outcomeProbability_ket0, postMeasurement_ket0,
      postMeasurement_ketPlus, h3]
    norm_num
  · simp [probability, orderReader, afterFirst]

/-- Alternate the two measurements, the first being given, until the outcome `true`. -/
def alternateUntil (first : Bool) : AdaptiveProtocol Bool Bool :=
  ⟨fun h => if true ∈ h then none else some (if h.length % 2 = 0 then first else !first)⟩

theorem afterFirst_alternateUntil (b : Bool) :
    (alternateUntil b).afterFirst false = alternateUntil !b := by
  refine congrArg AdaptiveProtocol.mk (funext fun h => ?_)
  rcases Nat.mod_two_eq_zero_or_one h.length with h2 | h2 <;>
    cases b <;> simp [alternateUntil, Nat.add_mod, h2]

/-- The states in which the measurement `b` has both outcomes equally likely. -/
def Balanced (b : Bool) (v : Fin 2 → ℂ) : Prop :=
  qubitNormSq v = 1 ∧ if b then Complex.normSq (v 0) = Complex.normSq (v 1) else v 0 = 0 ∨ v 1 = 0

theorem balanced_step {b : Bool} {v : Fin 2 → ℂ} (h : Balanced b v) :
    outcomeProbability qubitInner (qubitProj b false) v = 1 / 2 ∧
      Balanced (!b) (postMeasurement qubitInner (qubitProj b false) v) := by
  obtain ⟨h1, h2⟩ := h
  unfold qubitNormSq at h1
  have hp : qubitNormSq (qubitProj b false v) = 1 / 2 := by
    cases b
    · rcases h2 with h2 | h2 <;> simp [h2] at h1 <;>
        simp [qubitNormSq, qubitProj, h2, h1] <;> norm_num
    · simp only [if_true] at h2
      simp [qubitNormSq, qubitProj]; linarith
  refine ⟨(outcomeProbability_qubitProj _ _ _).trans hp, ?_, ?_⟩
  · have key : ∀ (c : ℝ) (u : Fin 2 → ℂ), qubitNormSq ((c : ℂ) • u) = c * c * qubitNormSq u := by
      intro c u; simp [qubitNormSq]; ring
    rw [postMeasurement, outcomeProbability_qubitProj, key, ← mul_inv, Real.mul_self_sqrt (by rw [hp]; norm_num), hp]
    norm_num
  · cases b
    · simp only [Bool.not_false, if_true, postMeasurement, qubitProj, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_div₀]
      rcases h2 with h2 | h2 <;> simp [h2]
    · simp [postMeasurement, qubitProj]

theorem probability_alternateUntil : ∀ (n : ℕ) (b : Bool) (v : Fin 2 → ℂ), Balanced b v →
    (alternateUntil b).probability qubitInner qubitProj (List.replicate n false) v = (1 / 2) ^ n
  | 0, b, v, _ => by simp [probability]
  | n + 1, b, v, h => by
    have hnext : (alternateUntil b).next [] = some b := by simp [alternateUntil]
    rw [List.replicate_succ, probability, hnext, Option.elim_some, (balanced_step h).1,
      afterFirst_alternateUntil, probability_alternateUntil n (!b) _ (balanced_step h).2, pow_succ']

/-- Alternating from the first basis state until success: after `n` measurements it has not
halted with probability `2⁻ⁿ`, and it makes two measurements on average. -/
theorem alternateUntil_notHaltedProbability :
    (∀ n, (alternateUntil false).notHaltedProbability qubitInner qubitProj n ket0 =
        (1 / 2) ^ n) ∧
      (alternateUntil false).expectedSteps qubitInner qubitProj ket0 = 2 := by
  have hb : Balanced false ket0 := by
    refine ⟨by simp [qubitNormSq, ket0], ?_⟩
    simp [ket0]
  have hn : ∀ n, (alternateUntil false).notHaltedProbability qubitInner qubitProj n ket0 =
      (1 / 2) ^ n := fun n => by
    have hset : {h : List Bool | h.length = n ∧ ((alternateUntil false).next h).isSome} =
        {List.replicate n false} := by
      ext h
      by_cases ht : true ∈ h
      · simp [alternateUntil, ht, List.eq_replicate_iff]
      · simp only [alternateUntil, Set.mem_setOf_eq, ht, if_false, Option.isSome_some, and_true,
          Set.mem_singleton_iff, List.eq_replicate_iff]
        refine iff_self_and.2 fun _ x hx => ?_
        cases x
        · rfl
        · exact absurd hx ht
    rw [notHaltedProbability, hset, finsum_mem_singleton, probability_alternateUntil n false ket0 hb]
  refine ⟨hn, ?_⟩
  rw [expectedSteps_eq_tsum]
  simp only [hn]
  have : ∀ n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2 : ENNReal)⁻¹ ^ n := fun n => by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  simp only [this, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- The counted measurements alone: in the alternation the diagonal measurement is the first,
third, fifth, and so on, and is made `4/3` times on average, out of two measurements. -/
theorem alternateUntil_expected_counted :
    (alternateUntil false).expectedSteps qubitInner qubitProj ket0 (· = false) =
      ENNReal.ofReal (4 / 3) := by
  have hb : Balanced false ket0 := ⟨by simp [qubitNormSq, ket0], by simp [ket0]⟩
  have hf : ∀ n, (∑ᶠ h ∈ {h : List Bool | h.length = n ∧
        ∃ m ∈ (alternateUntil false).next h, m = false},
      (alternateUntil false).probability qubitInner qubitProj h ket0) =
      if Even n then (1 / 2) ^ n else 0 := fun n => by
    have hset : {h : List Bool | h.length = n ∧ ∃ m ∈ (alternateUntil false).next h, m = false} =
        if Even n then {List.replicate n false} else ∅ := by
      ext h
      by_cases ht : true ∈ h
      · split_ifs <;> simp [alternateUntil, ht, List.eq_replicate_iff]
      · have hf : ∀ x ∈ h, x = false := fun x hx => by cases x; rfl; exact absurd hx ht
        split_ifs with he <;> rw [Nat.even_iff] at he <;>
          simp +contextual [alternateUntil, ht, List.eq_replicate_iff, he, hf]
    rw [hset]
    split_ifs with he
    · rw [finsum_mem_singleton, probability_alternateUntil n false ket0 hb]
    · rw [finsum_mem_empty]
  simp only [expectedSteps, hf]
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq (f := fun n : ℕ =>
    ENNReal.ofReal (if Even n then ((1 : ℝ) / 2) ^ n else 0)) fun n hn => ?_]
  · simp only [even_two_mul, if_true, pow_mul]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · by_contra h
    have hodd : ¬ Even n := fun ⟨k, hk⟩ => h ⟨k, by simp; omega⟩
    simp [hodd] at hn

/-- A single measurement is under way before it and over after it: one step on average. -/
theorem ofList_expectedSteps :
    (ofList [true] : AdaptiveProtocol Bool Bool).notHaltedProbability qubitInner qubitProj 0
        ket0 = 1 ∧
      (ofList [true] : AdaptiveProtocol Bool Bool).notHaltedProbability qubitInner qubitProj 1
        ket0 = 0 ∧
      (ofList [true] : AdaptiveProtocol Bool Bool).expectedSteps qubitInner qubitProj ket0 = 1 := by
  have hn : ∀ n, (ofList [true] : AdaptiveProtocol Bool Bool).notHaltedProbability qubitInner
      qubitProj n ket0 = if n = 0 then 1 else 0 := fun n => by
    rcases n with _ | n
    · have : {h : List Bool | h.length = 0 ∧
          ((ofList [true] : AdaptiveProtocol Bool Bool).next h).isSome} = {[]} := by
        ext h; simp +contextual [ofList, List.length_eq_zero_iff]
      rw [notHaltedProbability, this, finsum_mem_singleton]
      simp [probability]
    · have : {h : List Bool | h.length = n + 1 ∧
          ((ofList [true] : AdaptiveProtocol Bool Bool).next h).isSome} = ∅ := by
        ext h
        simpa [ofList] using fun h1 h2 => by simp [h2] at h1
      rw [notHaltedProbability, this, finsum_mem_empty]
      simp
  refine ⟨by simp [hn], by simp [hn], ?_⟩
  simp only [expectedSteps_eq_tsum, hn]
  rw [tsum_eq_single 0 (fun n hn' => by simp [hn'])]
  simp

/-- A measurement that is not made is never counted: the computational one alone counts no
diagonal measurement. -/
theorem ofList_counted :
    (ofList [true] : AdaptiveProtocol Bool Bool).expectedSteps qubitInner qubitProj ket0
      (· = false) = 0 := by
  have : ∀ n, {h : List Bool | h.length = n ∧
      ∃ m ∈ (ofList [true] : AdaptiveProtocol Bool Bool).next h, m = false} = ∅ := fun n => by
    ext h; rcases h with _ | ⟨o, h⟩ <;> simp [ofList]
  simp only [expectedSteps, this, finsum_mem_empty, ENNReal.ofReal_zero, tsum_zero]

/-- Measuring the first basis state again and again in its own basis never halts: after any
number of measurements it has not halted with probability one and the expected number of them is
infinite. -/
theorem neverHalting_expectedSteps :
    (∀ n, (⟨fun _ => some true⟩ : AdaptiveProtocol Bool Bool).notHaltedProbability qubitInner
        qubitProj n ket0 = 1) ∧
      (⟨fun _ => some true⟩ : AdaptiveProtocol Bool Bool).expectedSteps qubitInner qubitProj
        ket0 = ⊤ := by
  set p : AdaptiveProtocol Bool Bool := ⟨fun _ => some true⟩ with hp
  obtain ⟨hp1, hp0, -⟩ := outcomeProbability_ket0
  have hpost : postMeasurement qubitInner (qubitProj true true) ket0 = ket0 := by
    rw [postMeasurement, hp1]
    funext i
    fin_cases i <;> simp [qubitProj, ket0]
  have hrep : ∀ n, p.probability qubitInner qubitProj (List.replicate n true) ket0 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, probability, hp]
      simp only [Option.elim_some, afterFirst, hp1, hpost, one_mul]
      exact ih
  have hzero : ∀ h : List Bool, false ∈ h → p.probability qubitInner qubitProj h ket0 = 0 := by
    intro h
    induction h with
    | nil => simp
    | cons o h ih =>
      intro hm
      rw [probability, hp]
      cases o
      · simp [hp0]
      · simp only [Option.elim_some, afterFirst, hpost]
        rw [show probability qubitInner qubitProj ⟨fun _ => some true⟩ h ket0 = 0 from
          ih (by simpa using hm), mul_zero]
  have hn : ∀ n, p.notHaltedProbability qubitInner qubitProj n ket0 = 1 := fun n => by
    rw [notHaltedProbability, finsum_mem_eq_sum_of_inter_support_eq _
      (t := {List.replicate n true})]
    · rw [Finset.sum_singleton, hrep]
    · ext h
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.coe_singleton,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hl, -⟩, hne⟩
        refine ⟨List.eq_replicate_iff.2 ⟨hl, fun x hx => ?_⟩, hne⟩
        cases x
        · exact absurd (hzero h hx) hne
        · rfl
      · rintro ⟨rfl, hne⟩
        exact ⟨⟨List.length_replicate, rfl⟩, hne⟩
  refine ⟨hn, ?_⟩
  rw [expectedSteps_eq_tsum]
  simp only [hn, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- There is a protocol with records of every length at which it goes on, as forced measurement
needs: no number of measurements is enough for all records. -/
theorem exists_unbounded : ∃ p : AdaptiveProtocol Bool Bool,
    ∀ n, ∃ h : List Bool, h.length = n ∧ (p.next h).isSome :=
  ⟨⟨fun h => if true ∈ h then none else some false⟩,
    fun n => ⟨List.replicate n false, by simp, by simp [List.mem_replicate]⟩⟩

/-- In a balanced state the wanted outcome has probability one half. -/
theorem balanced_true {b : Bool} {v : Fin 2 → ℂ} (h : Balanced b v) :
    outcomeProbability qubitInner (qubitProj b true) v = 1 / 2 := by
  obtain ⟨h1, h2⟩ := h
  unfold qubitNormSq at h1
  cases b
  · rcases h2 with h2 | h2 <;> simp [h2] at h1 <;>
      simp [outcomeProbability_qubitProj, qubitNormSq, qubitProj, h2, h1] <;> norm_num
  · simp only [if_true] at h2
    simp [outcomeProbability_qubitProj, qubitNormSq, qubitProj]; linarith

/-- Alternation from a balanced state halts exactly with the records whose first `true` is
their last outcome: the first attainment of the wanted outcome. -/
theorem haltsWith_alternateUntil : ∀ (h : List Bool) (b : Bool) (v : Fin 2 → ℂ), Balanced b v →
    ((alternateUntil b).HaltsWith qubitInner qubitProj h v ↔
      ∃ n, h = List.replicate n false ++ [true])
  | [], b, v, _ => by
    simp [HaltsWith, alternateUntil, eq_comm (a := ([] : List Bool))]
  | true :: h, b, v, hv => by
    have hn : ∀ n, true :: h = List.replicate n false ++ [true] ↔ n = 0 ∧ h = [] := fun n => by
      rcases n with _ | n <;> simp [List.replicate_succ]
    simp only [HaltsWith, hn, exists_eq_left]
    rcases h with _ | ⟨o, h⟩
    · simp [alternateUntil, probability, balanced_true hv]
    · simp [alternateUntil, probability, afterFirst]
  | false :: h, b, v, hv => by
    have hn : (∃ n, false :: h = List.replicate n false ++ [true]) ↔
        ∃ n, h = List.replicate n false ++ [true] := by
      constructor
      · rintro ⟨n, e⟩
        rcases n with _ | n <;> simp [List.replicate_succ] at e
        exact ⟨n, e⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n + 1, rfl⟩
    rw [hn, ← haltsWith_alternateUntil h (!b) _ (balanced_step hv).2, ← afterFirst_alternateUntil]
    have hnext : (alternateUntil b).next [] = some b := by simp [alternateUntil]
    simp only [HaltsWith, probability, hnext, Option.elim_some, (balanced_step hv).1]
    simp [afterFirst]

/-- From the first basis state exactly the records `-`, …, `-`, `+` end a run. -/
theorem haltsWith_alternateUntil_ket0 (h : List Bool) :
    (alternateUntil false).HaltsWith qubitInner qubitProj h ket0 ↔
      ∃ n, h = List.replicate n false ++ [true] :=
  haltsWith_alternateUntil h false ket0 ⟨by simp [qubitNormSq, ket0], by simp [ket0]⟩

/-- Forced measurement on a qubit: the computational basis is measured until it gives the wanted
outcome `true`, and after each failure the diagonal basis is measured, whatever its outcome. -/
def forcedQubit : AdaptiveProtocol Bool Bool :=
  ⟨fun h => if h.length % 2 = 0 then some true else if h.getLast? = some true then none
    else some false⟩

/-- The first step of the protocol splits the probability of not having halted. -/
theorem notHaltedProbability_succ (p : AdaptiveProtocol Bool Bool) (n : ℕ) (v : Fin 2 → ℂ)
    (m : Bool) (hm : p.next [] = some m) :
    p.notHaltedProbability qubitInner qubitProj (n + 1) v =
      ∑ o, outcomeProbability qubitInner (qubitProj m o) v *
        (p.afterFirst o).notHaltedProbability qubitInner qubitProj n
          (postMeasurement qubitInner (qubitProj m o) v) := by
  have hset : {h : List Bool | h.length = n + 1 ∧ (p.next h).isSome} =
      List.cons true '' {h | h.length = n ∧ ((p.afterFirst true).next h).isSome} ∪
        List.cons false '' {h | h.length = n ∧ ((p.afterFirst false).next h).isSome} := by
    ext h
    rcases h with _ | ⟨o, h⟩
    · simp
    · cases o <;> simp [afterFirst]
  have hfin : ∀ b : Bool,
      (List.cons b '' {h | h.length = n ∧ ((p.afterFirst b).next h).isSome}).Finite :=
    fun b => (((List.finite_length_eq Bool n).subset fun _ h => h.1).image _)
  rw [notHaltedProbability, hset, finsum_mem_union
    (Set.disjoint_left.2 fun h => by rintro ⟨x, -, rfl⟩ ⟨y, -, hy⟩; simp at hy) (hfin _) (hfin _),
    finsum_mem_image List.cons_injective.injOn, finsum_mem_image List.cons_injective.injOn,
    Fintype.sum_bool]
  simp only [probability, hm, Option.elim_some, notHaltedProbability]
  rw [mul_finsum_mem, mul_finsum_mem]
    <;> exact (List.finite_length_eq Bool n).subset fun _ h => h.1

/-- Either outcome from a balanced state leaves a state balanced for the other measurement. -/
theorem balanced_step_true {b : Bool} {v : Fin 2 → ℂ} (h : Balanced b v) :
    Balanced (!b) (postMeasurement qubitInner (qubitProj b true) v) := by
  have hp : qubitNormSq (qubitProj b true v) = 1 / 2 :=
    (outcomeProbability_qubitProj _ _ _).symm.trans (balanced_true h)
  refine ⟨?_, ?_⟩
  · have key : ∀ (c : ℝ) (u : Fin 2 → ℂ), qubitNormSq ((c : ℂ) • u) = c * c * qubitNormSq u := by
      intro c u; simp [qubitNormSq]; ring
    rw [postMeasurement, outcomeProbability_qubitProj, key, ← mul_inv,
      Real.mul_self_sqrt (by rw [hp]; norm_num), hp]
    norm_num
  · cases b
    · simp [postMeasurement, qubitProj]
    · simp [postMeasurement, qubitProj]

/-- An attempt of forced measurement takes two measurements: from a state in which the wanted
outcome has probability `1/2` more than `N` attempts are needed with probability
`Prob(f₁, …, f_N ≠ 0) = (1 - 1/2) ^ N`, the value at `2N`. -/
theorem forcedQubit_notHaltedProbability : ∀ (N : ℕ) (v : Fin 2 → ℂ), Balanced true v →
    forcedQubit.notHaltedProbability qubitInner qubitProj (2 * N) v = (1 / 2) ^ N
  | 0, v, _ => by
    have : {h : List Bool | h.length = 0 ∧ (forcedQubit.next h).isSome} = {[]} := by
      ext h; simp +contextual [forcedQubit, List.length_eq_zero_iff]
    rw [mul_zero, notHaltedProbability, this, finsum_mem_singleton]
    simp [probability]
  | N + 1, v, hv => by
    have hstop : ∀ n w, (forcedQubit.afterFirst true).notHaltedProbability qubitInner qubitProj n
        w = 0 := fun n w => by
      rw [notHaltedProbability]
      refine finsum_mem_of_eqOn_zero fun h hh => ?_
      rcases h with _ | ⟨o, h⟩
      · simp [afterFirst, forcedQubit] at hh
      · simp [probability, afterFirst, forcedQubit]
    have hnext : forcedQubit.next [] = some true := by simp [forcedQubit]
    have hretry : (forcedQubit.afterFirst false).next [] = some false := by
      simp [afterFirst, forcedQubit]
    have hagain : ∀ o, (forcedQubit.afterFirst false).afterFirst o = forcedQubit := fun o => by
      refine congrArg AdaptiveProtocol.mk (funext fun h => ?_)
      rcases h with _ | ⟨x, h⟩
      · simp [afterFirst, forcedQubit]
      · simp [afterFirst, forcedQubit, List.getLast?_cons_cons,
          show (h.length + 1 + 1 + 1) % 2 = (h.length + 1) % 2 by omega]
    have h1 : Balanced false (postMeasurement qubitInner (qubitProj true false) v) :=
      (balanced_step hv).2
    have h2 : ∀ o, Balanced true (postMeasurement qubitInner (qubitProj false o)
        (postMeasurement qubitInner (qubitProj true false) v)) := fun o => by
      cases o
      exacts [(balanced_step h1).2, balanced_step_true h1]
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      notHaltedProbability_succ _ _ _ _ hnext, Fintype.sum_bool, hstop, mul_zero, zero_add,
      notHaltedProbability_succ _ _ _ _ hretry, Fintype.sum_bool, hagain, hagain,
      forcedQubit_notHaltedProbability N _ (h2 true),
      forcedQubit_notHaltedProbability N _ (h2 false),
      balanced_true h1, (balanced_step h1).1, (balanced_step hv).1, pow_succ]
    ring

/-- The average number of attempts of forced measurement is `⟨n⟩ = 2`, the reciprocal of the
probability of success. -/
theorem forcedQubit_expected_attempts (v : Fin 2 → ℂ) (hv : Balanced true v) :
    forcedQubit.expectedSteps qubitInner qubitProj v (· = true) = 2 := by
  have hset : ∀ n, {h : List Bool | h.length = n ∧ ∃ m ∈ forcedQubit.next h, m = true} =
      if Even n then {h | h.length = n ∧ (forcedQubit.next h).isSome} else ∅ := fun n => by
    ext h
    split_ifs with he <;> rw [Nat.even_iff] at he <;>
      simp +contextual [forcedQubit, he]
  rw [expectedSteps]
  simp only [hset]
  rw [← (mul_right_injective₀ (two_ne_zero (α := ℕ))).tsum_eq fun n hn => ?_]
  · simp only [even_two_mul, if_true]
    simp only [← notHaltedProbability.eq_def, forcedQubit_notHaltedProbability _ v hv]
    have : ∀ n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2 : ENNReal)⁻¹ ^ n := fun n => by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp only [this, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  · by_contra h
    have hodd : ¬ Even n := fun ⟨k, hk⟩ => h ⟨k, by simp; omega⟩
    simp [hodd] at hn

/-- From the diagonal state the qubit forced measurement fails three times with probability `1/8`
and needs two attempts on average. -/
theorem forcedQubit_ketPlus :
    forcedQubit.notHaltedProbability qubitInner qubitProj 6 ketPlus = 1 / 8 ∧
      forcedQubit.expectedSteps qubitInner qubitProj ketPlus (· = true) = 2 := by
  have hv : Balanced true ketPlus := by
    refine ⟨?_, by simp [ketPlus]⟩
    norm_num [qubitNormSq, ketPlus, Complex.normSq_apply, sqrt_two_sq]
  exact ⟨(forcedQubit_notHaltedProbability 3 _ hv).trans (by norm_num),
    forcedQubit_expected_attempts _ hv⟩

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For an orthogonal projection of a Hilbert space the probability `⟨v|P|v⟩` is `‖P v‖²`, and
the state left is `P v / ‖P v‖`. -/
theorem outcome_innerProduct (P : V →ₗ[ℂ] V) (hs : P.IsSymmetric) (hi : ∀ v, P (P v) = P v)
    (v : V) :
    outcomeProbability (inner ℂ) P v = ‖P v‖ ^ 2 ∧
      postMeasurement (inner ℂ) P v = (((‖P v‖)⁻¹ : ℝ) : ℂ) • P v := by
  have h : (⟪v, P v⟫_ℂ).re = ‖P v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hs v (P v), hi]
    rfl
  exact ⟨h, by rw [postMeasurement, outcomeProbability, h, Real.sqrt_sq (norm_nonneg _)]⟩

/-- For an orthogonal projection of a Hilbert space an outcome of positive probability leaves a
unit vector in the range of the projection, so the same measurement gives it again for certain. -/
theorem postMeasurement_repeat (P : V →ₗ[ℂ] V) (hs : P.IsSymmetric) (hi : ∀ v, P (P v) = P v)
    (v : V) (h : 0 < outcomeProbability (inner ℂ) P v) :
    ‖postMeasurement (inner ℂ) P v‖ = 1 ∧
      P (postMeasurement (inner ℂ) P v) = postMeasurement (inner ℂ) P v ∧
      outcomeProbability (inner ℂ) P (postMeasurement (inner ℂ) P v) = 1 := by
  obtain ⟨h1, h2⟩ := outcome_innerProduct P hs hi v
  have hne : ‖P v‖ ≠ 0 := fun h0 => h.ne' (by rw [h1, h0, zero_pow two_ne_zero])
  have hn : ‖postMeasurement (inner ℂ) P v‖ = 1 := by
    rw [h2, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hne]
  have hP : P (postMeasurement (inner ℂ) P v) = postMeasurement (inner ℂ) P v := by
    rw [h2, map_smul, hi]
  exact ⟨hn, hP, by rw [(outcome_innerProduct P hs hi _).1, hP, hn, one_pow]⟩

/-- For projectors of a Hilbert space the record of a repeated outcome is the projector itself:
the operator of a record of linear maps is their composite. -/
theorem applyHistory_repeat (P : V →ₗ[ℂ] V) (hi : ∀ v, P (P v) = P v) :
    ∀ (n : ℕ) (v : V), (ofList (List.replicate (n + 1) ()) : AdaptiveProtocol Unit Unit).applyHistory
      (fun _ _ => P) (List.replicate (n + 1) ()) v = P v
  | 0, v => by simp [applyHistory, ofList]
  | n + 1, v => by
    have h : (ofList (List.replicate (n + 1 + 1) ()) : AdaptiveProtocol Unit Unit).afterFirst () =
        ofList (List.replicate (n + 1) ()) := by
      simp only [afterFirst, ofList, List.replicate_succ (n := n + 1), List.length_cons,
        List.getElem?_cons_succ]
    rw [List.replicate_succ (n := n + 1), applyHistory]
    simp only [ofList, List.length_nil, List.getElem?_cons_zero, Option.elim_some]
    rw [show (⟨fun h => (() :: List.replicate (n + 1) ())[h.length]?⟩ :
        AdaptiveProtocol Unit Unit).afterFirst () = ofList (List.replicate (n + 1) ()) from h,
      applyHistory_repeat P hi n, hi]

end InnerProduct

section Records

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {M O : Type*}

/-- The source's record operator in every Hilbert space: for orthogonal projections and a unit
state a record has the probability `A² = ‖Π_{oₙ} ⋯ Π_{o₁} v‖²`, a run can end with it exactly
when the protocol stops there and `A ≠ 0`, and a possible record leaves
`A⁻¹ Π_{oₙ} ⋯ Π_{o₁} v`. -/
theorem record_innerProduct (P : M → O → V →ₗ[ℂ] V) (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (p : AdaptiveProtocol M O) (h : List O) (v : V)
    (hv : ‖v‖ = 1) :
    p.probability (inner ℂ) (fun m o => P m o) h v =
        ‖p.applyHistory (fun m o => P m o) h v‖ ^ 2 ∧
      (p.HaltsWith (inner ℂ) (fun m o => P m o) h v ↔
        p.next h = none ∧ p.applyHistory (fun m o => P m o) h v ≠ 0) ∧
      (0 < p.probability (inner ℂ) (fun m o => P m o) h v →
        p.finalState (inner ℂ) (fun m o => P m o) h v =
          ((‖p.applyHistory (fun m o => P m o) h v‖⁻¹ : ℝ) : ℂ) •
            p.applyHistory (fun m o => P m o) h v) :=
  ⟨probability_eq_norm_sq hs hi p h hv, haltsWith_iff_ne_zero hs hi p h hv,
    finalState_eq_inv_norm_smul hs hi p h hv⟩

end Records

/-- Alternation that fails once and then succeeds leaves the product of its two projections
divided by its norm `A = 1 / 2`, the wanted state `|0⟩` of the second measurement. -/
theorem finalState_alternateUntil :
    (alternateUntil false).applyHistory qubitProj [false, true] ket0 = (1 / 2 : ℂ) • ket0 ∧
      qubitNormSq ((alternateUntil false).applyHistory qubitProj [false, true] ket0) = 1 / 4 ∧
      (alternateUntil false).finalState qubitInner qubitProj [false, true] ket0 = ket0 := by
  have h : (alternateUntil false).applyHistory qubitProj [false, true] ket0 =
      (1 / 2 : ℂ) • ket0 := by
    funext i
    fin_cases i <;> norm_num [applyHistory, alternateUntil, afterFirst, qubitProj, ket0]
  have hn : qubitNormSq ((1 / 2 : ℂ) • ket0) = 1 / 4 := by
    norm_num [qubitNormSq, ket0, Complex.normSq_apply]
  have hp : outcomeProbability qubitInner (qubitProj false false) ket0 = 1 / 2 := by
    norm_num [outcomeProbability_qubitProj, qubitNormSq, qubitProj, ket0, Complex.normSq_apply]
  refine ⟨h, h ▸ hn, ?_⟩
  set c : ℝ := (Real.sqrt (1 / 2))⁻¹ with hc
  have hc2 : c * c = 2 := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hq : outcomeProbability qubitInner (qubitProj true true)
      ((c : ℂ) • qubitProj false false ket0) = 1 / 2 := by
    rw [outcomeProbability_qubitProj]
    simp [qubitNormSq, qubitProj, ket0, Complex.normSq_apply]
    nlinarith [hc2]
  have e1 : postMeasurement qubitInner (qubitProj false false) ket0 =
      (c : ℂ) • qubitProj false false ket0 := by rw [postMeasurement, hp, ← hc]
  have e2 : postMeasurement qubitInner (qubitProj true true)
      ((c : ℂ) • qubitProj false false ket0) =
        (c : ℂ) • qubitProj true true ((c : ℂ) • qubitProj false false ket0) := by
    rw [postMeasurement, hq, ← hc]
  have e : (alternateUntil false).finalState qubitInner qubitProj [false, true] ket0 =
      postMeasurement qubitInner (qubitProj true true)
        (postMeasurement qubitInner (qubitProj false false) ket0) := by
    simp [finalState, alternateUntil, afterFirst]
  rw [e, e1, e2]
  have hcc : (c : ℂ) * (c : ℂ) = 2 := by exact_mod_cast hc2
  funext i
  fin_cases i
  · simp [qubitProj, ket0]
    linear_combination hcc / 2
  · simp [qubitProj, ket0]

/-- With each projection followed by its renormalisation as the map of an outcome, as the
transformations `Π_μ[·]` of the qubit teleportation are, the composite of a record is `finalState`. -/
theorem applyHistory_postMeasurement {V : Type*} [AddCommGroup V] [Module ℂ V] {M O : Type*}
    (ip : V → V → ℂ) (P : M → O → V → V) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v : V),
      p.applyHistory (fun m o => postMeasurement ip (P m o)) h v = p.finalState ip P h v
  | [], _, _ => by simp [applyHistory, finalState]
  | o :: h, p, v => by
    rw [applyHistory, finalState]
    cases p.next [] with
    | none => rfl
    | some m => exact applyHistory_postMeasurement ip P h _ _

/-- For linear effects the unnormalised state of a record is linear in the initial state, so a
record acts by an operator, unlike `finalState`. -/
theorem applyHistory_linear {V : Type*} [AddCommGroup V] [Module ℂ V] {M O : Type*}
    (P : M → O → V →ₗ[ℂ] V) (c : ℂ) :
    ∀ (h : List O) (p : AdaptiveProtocol M O) (v w : V),
      p.applyHistory (fun m o => P m o) h (c • v + w) =
        c • p.applyHistory (fun m o => P m o) h v + p.applyHistory (fun m o => P m o) h w
  | [], _, v, w => by simp [applyHistory]
  | o :: h, p, v, w => by
    rw [applyHistory, applyHistory, applyHistory]
    cases p.next [] with
    | none => simp
    | some m =>
      simp only [Option.elim_some, map_add, map_smul]
      exact applyHistory_linear P c h _ _ _

/-- The source's renormalised operator in a Hilbert space: the product of the projectors of a
possible run, divided by the factor `A` that is its norm on the unit state, gives the state that
the run leaves. -/
theorem applyHistory_norm_eq_finalState {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {M O : Type*} (P : M → O → V →ₗ[ℂ] V) (hs : ∀ m o, (P m o).IsSymmetric)
    (hi : ∀ m o v, P m o (P m o v) = P m o v) (p : AdaptiveProtocol M O) (h : List O) (v : V)
    (hv : ‖v‖ = 1) (hpos : 0 < p.probability (inner ℂ) (fun m o => P m o) h v) :
    (‖p.applyHistory (fun m o => P m o) h v‖ : ℂ)⁻¹ • p.applyHistory (fun m o => P m o) h v =
      p.finalState (inner ℂ) (fun m o => P m o) h v := by
  rw [(record_innerProduct P hs hi p h v hv).2.2 hpos, Complex.ofReal_inv]

end Anyon.MeasurementSanity

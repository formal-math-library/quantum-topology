/-
Sums over the execution paths of programs with random bits.
-/
import Canon.Computability.Probabilistic.Algorithm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over execution paths

The expected value of a function of the memory in which a program with random bits halts is a sum
over the paths that lead to a halt.  It solves the equation of one step and is the least solution.

## Main definitions

* `ComplementaryLemmas.RandRAM.pathSum P g s`: the sum of `2 ^ (-|w|) * g m` over the paths `w` that lead
  `P` from `s` to a halt with the memory `m`.
* `ComplementaryLemmas.RandRAM.pathSumUpTo P g k s`: the part of the paths with at most `k` steps.

## Main results

* `ComplementaryLemmas.RandRAM.pathSum_eq`: the equation of one step.
* `ComplementaryLemmas.RandRAM.pathSum_eq_iSup`: the sum is the supremum of its parts.
* `ComplementaryLemmas.RandRAM.pathSum_le`: it lies below every solution.
* `ComplementaryLemmas.RandRAM.haltingProb_eq_pathSum`: the halting probability is such a sum.
* `ComplementaryLemmas.RandRAM.tsum_mul_pathSum_ite`: so is the expected value of a function of the output.
-/

open Computability Computability.RandRAM
open scoped ENNReal

noncomputable section

namespace ComplementaryLemmas.RandRAM

/-- A sum over lists splits into the empty list and the lists with a first term. -/
theorem tsum_list {α : Type*} (f : List α → ℝ≥0∞) :
    ∑' u, f u = f [] + ∑' (a : α) (u : List α), f (a :: u) := by
  classical
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := fun p q h => by
    simpa [Prod.ext_iff] using h
  rw [ENNReal.tsum_eq_add_tsum_ite [], ← ENNReal.tsum_prod (f := fun a u => f (a :: u)),
    ← hinj.tsum_eq fun u hu => ?_]
  · simp
  · cases u with
    | nil => simp at hu
    | cons a u => exact ⟨(a, u), rfl⟩

variable (P : List Instr) (g : (ℕ → ℤ) → ℝ≥0∞)

/-- The share of one path, `w.1` followed by `w.2`, in the sum over all paths from `s` to a halt. -/
def pathTerm (s : RAM.State) (w : List Bool × Bool) : ℝ≥0∞ :=
  pathWeight (w.1 ++ [w.2]) *
    (drive P w.1 s).elim 0 fun t => (step P w.2 t).elim (g t.mem) fun _ => 0

/-- The sum of `2 ^ (-|w|) * g m` over the paths `w` on which `P`, started in the state `s`, halts
exactly at the last step, `m` being the memory at the halt. -/
def pathSum (s : RAM.State) : ℝ≥0∞ :=
  ∑' w, pathTerm P g s w

/-- The part of this sum over the paths with at most `k` steps, from step to step. -/
def pathSumUpTo : ℕ → RAM.State → ℝ≥0∞
  | 0, _ => 0
  | k + 1, s => ∑ b : Bool, 2⁻¹ * (step P b s).elim (g s.mem) (pathSumUpTo k)

/-- The equation of one step, for a sum in which the paths are weighted by their lengths. -/
theorem tsum_mul_pathTerm (φ : ℕ → ℝ≥0∞) (s : RAM.State) :
    ∑' w, φ w.1.length * pathTerm P g s w =
      ∑ b : Bool, 2⁻¹ * (step P b s).elim (φ 0 * g s.mem)
        fun t => ∑' w, φ (w.1.length + 1) * pathTerm P g t w := by
  rw [ENNReal.tsum_prod (f := fun u b => φ u.length * pathTerm P g s (u, b)), tsum_list,
    tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : step P b s with
  | none => simp [pathTerm, drive, h, pathWeight, mul_left_comm]
  | some t =>
    rw [Option.elim_some,
      ENNReal.tsum_prod (f := fun u b => φ (u.length + 1) * pathTerm P g t (u, b)),
      ← ENNReal.tsum_mul_left]
    simp only [pathTerm, drive, h, Option.elim_some, Option.bind_some, mul_zero, zero_add,
      List.length_cons, List.nil_append, List.cons_append, List.length_nil]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [pathWeight, List.length_cons, pow_succ, pathWeight]
    ring

/-- **The equation of one step.** -/
theorem pathSum_eq (s : RAM.State) :
    pathSum P g s = ∑ b : Bool, 2⁻¹ * (step P b s).elim (g s.mem) (pathSum P g) := by
  simpa [pathSum] using! tsum_mul_pathTerm P g (fun _ => 1) s

/-- The part with at most `k` steps is the sum over the paths with at most `k` steps. -/
theorem pathSumUpTo_eq_tsum (k : ℕ) (s : RAM.State) :
    pathSumUpTo P g k s = ∑' w, (if w.1.length < k then 1 else 0) * pathTerm P g s w := by
  induction k generalizing s with
  | zero => simp [pathSumUpTo]
  | succ k ih =>
    rw [tsum_mul_pathTerm P g fun n => if n < k + 1 then 1 else 0]
    simp only [pathSumUpTo, funext ih, Nat.zero_lt_succ, if_true, one_mul,
      Nat.add_lt_add_iff_right]

/-- The parts grow. -/
theorem pathSumUpTo_mono (s : RAM.State) : Monotone fun k => pathSumUpTo P g k s := by
  intro k l h
  simp only [pathSumUpTo_eq_tsum]
  gcongr with w
  split_ifs <;> first | omega | simp

/-- **The sum over all paths is the supremum of its parts.** -/
theorem pathSum_eq_iSup (s : RAM.State) : pathSum P g s = ⨆ k, pathSumUpTo P g k s := by
  refine le_antisymm ?_ (iSup_le fun k => ?_)
  · rw [pathSum, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => le_iSup_of_le (S.sup (fun w => w.1.length) + 1) ?_
    rw [pathSumUpTo_eq_tsum]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum S)
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [if_pos (Nat.lt_succ_of_le (Finset.le_sup (f := fun w : List Bool × Bool => w.1.length) hw)),
      one_mul]
  · rw [pathSumUpTo_eq_tsum, pathSum]
    gcongr with w
    split_ifs <;> simp

/-- The parts lie below the sum over all paths. -/
theorem pathSumUpTo_le_pathSum (k : ℕ) (s : RAM.State) : pathSumUpTo P g k s ≤ pathSum P g s :=
  pathSum_eq_iSup P g s ▸ le_iSup (fun k => pathSumUpTo P g k s) k

variable {P g}

/-- An upper bound for all parts bounds the sum over all paths. -/
theorem pathSum_le_of_forall {s : RAM.State} {c : ℝ≥0∞} (h : ∀ k, pathSumUpTo P g k s ≤ c) :
    pathSum P g s ≤ c :=
  pathSum_eq_iSup P g s ▸ iSup_le h

/-- **The sum over all paths is the least solution of the equation of one step**, on every set of
states that no step leaves. -/
theorem pathSum_le {I : Set RAM.State} (hI : ∀ s ∈ I, ∀ b t, step P b s = some t → t ∈ I)
    {F : RAM.State → ℝ≥0∞}
    (hF : ∀ s ∈ I, ∑ b : Bool, 2⁻¹ * (step P b s).elim (g s.mem) F ≤ F s) {s : RAM.State}
    (hs : s ∈ I) : pathSum P g s ≤ F s := by
  refine pathSum_le_of_forall fun k => ?_
  induction k generalizing s with
  | zero => exact zero_le
  | succ k ih =>
    refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hF s hs)
    gcongr
    cases h : step P b s with
    | none => exact le_rfl
    | some t => exact ih (hI s hs b t h)

/-- A step that uses no random bit does not change the sum. -/
theorem pathSum_of_step {s t : RAM.State} (h : ∀ b, step P b s = some t) :
    pathSum P g s = pathSum P g t := by
  rw [pathSum_eq]
  simp only [h, Option.elim_some, Fintype.sum_bool, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- At a halt the sum is the value of the memory. -/
theorem pathSum_of_halt {s : RAM.State} (h : ∀ b, step P b s = none) :
    pathSum P g s = g s.mem := by
  rw [pathSum_eq]
  simp only [h, Option.elim_none, Fintype.sum_bool, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

variable (P)

/-- The sum grows with the function. -/
theorem pathSum_mono {g h : (ℕ → ℤ) → ℝ≥0∞} (hg : ∀ m, g m ≤ h m) (s : RAM.State) :
    pathSum P g s ≤ pathSum P h s := by
  refine ENNReal.tsum_le_tsum fun w => ?_
  rw [pathTerm, pathTerm]
  gcongr
  cases drive P w.1 s with
  | none => exact le_rfl
  | some t =>
    cases h' : step P w.2 t with
    | none => simpa [h'] using hg t.mem
    | some _ => simp [h']

/-- The sum is additive in the function, also for infinitely many. -/
theorem pathSum_tsum {β : Type*} (f : β → (ℕ → ℤ) → ℝ≥0∞) (s : RAM.State) :
    pathSum P (fun m => ∑' y, f y m) s = ∑' y, pathSum P (f y) s := by
  simp only [pathSum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  simp only [pathTerm, ENNReal.tsum_mul_left]
  congr 1
  cases drive P w.1 s with
  | none => simp
  | some t => cases h' : step P w.2 t <;> simp [h']

/-- A constant factor of the function is one of the sum. -/
theorem pathSum_const_mul (c : ℝ≥0∞) (g : (ℕ → ℤ) → ℝ≥0∞) (s : RAM.State) :
    pathSum P (fun m => c * g m) s = c * pathSum P g s := by
  simp only [pathSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  simp only [pathTerm]
  cases drive P w.1 s with
  | none => simp
  | some t => cases h' : step P w.2 t <;> simp [h', mul_left_comm]

open Classical in
/-- The probability that a program started in `s` halts with a memory in `q`, as a sum over the
paths to such halts. -/
theorem pathSum_ite (q : (ℕ → ℤ) → Prop) (s : RAM.State) :
    pathSum P (fun m => if q m then 1 else 0) s =
      ∑' w : {w // ∃ u b t, w = u ++ [b] ∧ drive P u s = some t ∧ step P b t = none ∧ q t.mem},
        pathWeight w.1 := by
  have hinj : Function.Injective fun p : List Bool × Bool => p.1 ++ [p.2] := fun p p' h =>
    Prod.ext (List.append_inj_left' h rfl) (List.singleton_injective (List.append_inj_right' h rfl))
  refine Eq.trans ?_ (tsum_subtype {w | ∃ u b t, w = u ++ [b] ∧ drive P u s = some t ∧
    step P b t = none ∧ q t.mem} pathWeight).symm
  rw [← hinj.tsum_eq fun w hw => ?_]
  · refine tsum_congr fun w => ?_
    have key : w.1 ++ [w.2] ∈ {w | ∃ u b t, w = u ++ [b] ∧ drive P u s = some t ∧
        step P b t = none ∧ q t.mem} ↔
        ∃ t, drive P w.1 s = some t ∧ step P w.2 t = none ∧ q t.mem := by
      refine ⟨?_, fun ⟨t, h⟩ => ⟨w.1, w.2, t, rfl, h⟩⟩
      rintro ⟨u, b, t, h, h'⟩
      obtain rfl : w = (u, b) := hinj h
      exact ⟨t, h'⟩
    simp only [Set.indicator_apply, key, pathTerm]
    cases drive P w.1 s with
    | none => simp
    | some t => cases h' : step P w.2 t <;> simp [h']
  · obtain ⟨u, b, t, rfl, -⟩ := Set.mem_of_indicator_ne_zero hw
    exact ⟨(u, b), rfl⟩

/-- **The halting probability is a sum over paths.** -/
theorem haltingProb_eq_pathSum (xs : List ℤ) :
    haltingProb P xs = pathSum P (fun _ => 1) (RAM.initState xs) := by
  have h := pathSum_ite P (fun _ => True) (RAM.initState xs)
  have hset : {w | ∃ u b t, w = u ++ [b] ∧ drive P u (RAM.initState xs) = some t ∧
      step P b t = none ∧ True} = {w | IsExactPath P xs w} := by simp only [and_true]; rfl
  simp only [if_true] at h
  exact (h.trans (congrArg (fun S : Set (List Bool) => ∑' w : S, pathWeight w.1) hset)).symm

open Classical in
/-- **The expected value of a function of the output**, the output being read off the memory at the
halt, is a sum over paths. -/
theorem tsum_mul_pathSum_ite {β : Type*} (read : (ℕ → ℤ) → β) (g : β → ℝ≥0∞) (s : RAM.State) :
    ∑' y, g y * pathSum P (fun m => if read m = y then 1 else 0) s =
      pathSum P (fun m => g (read m)) s := by
  simp only [← pathSum_const_mul, ← pathSum_tsum]
  congr 1
  funext m
  rw [tsum_eq_single (read m) fun y hy => by rw [if_neg hy.symm, mul_zero], if_pos rfl, mul_one]

end ComplementaryLemmas.RandRAM

end

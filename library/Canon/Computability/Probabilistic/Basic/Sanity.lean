import Canon.Computability.Probabilistic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Distributions.Uniform

open scoped ENNReal
open Computability Computability.ProbabilisticExecution

namespace Computability.ProbabilisticExecution.Sanity

/-- The execution with no exact execution path (it never halts). -/
def never : ProbabilisticExecution Unit where
  run _ := none
  prefix_free _ _ _ _ h _ := by simp at h
  length_le _ _ _ h := by simp at h

/-- Flip a coin (one step per flip) until it shows `true`; output the last flip. -/
def coinLoop : ProbabilisticExecution (List Bool) :=
  rejectionSampling (uniformBits 1) fun σ => deterministic 0 (σ == [true])

theorem run_val {β : Type} (p : ProbabilisticExecution β) (ω : p.sampleSpace) :
    p.run ω = some (p.runningTime ω, p.output ω) :=
  (Option.some_get ω.2).symm

theorem mem_sampleSpace_uniformBits {n : ℕ} {ω : List Bool} :
    ω ∈ (uniformBits n).sampleSpace ↔ ω.length = n := by
  by_cases h : ω.length = n <;> simp [sampleSpace, uniformBits, h]

theorem runningTime_output_uniformBits {n : ℕ} (ω : (uniformBits n).sampleSpace) :
    (uniformBits n).runningTime ω = n ∧ (uniformBits n).output ω = ω.1 := by
  have h1 : (uniformBits n).run ω.1 = some (n, ω.1) := if_pos (mem_sampleSpace_uniformBits.1 ω.2)
  exact Prod.mk.inj (Option.some.inj ((run_val _ ω).symm.trans h1))

theorem mem_sampleSpace_deterministic {β : Type} {t : ℕ} {y : β} {ω : List Bool} :
    ω ∈ (deterministic t y).sampleSpace ↔ ω = [] := by
  by_cases h : ω = [] <;> simp [sampleSpace, deterministic, h]

/-- Degenerate generate-and-test: if `A` reads no bit and `B` rejects its output without reading a
bit, every round repeats forever, so no amount of fuel reaches an exact path. -/
theorem rejectionLoop_eq_none {α : Type} (A : ProbabilisticExecution α)
    (B : α → ProbabilisticExecution Bool) {t₀ t₁ : ℕ} {y₀ : α} (hA : A.run [] = some (t₀, y₀))
    (hB : (B y₀).run [] = some (t₁, false)) (n : ℕ) (σ : List Bool) :
    rejectionLoop A B n σ = none := by
  have hs : ∀ {γ : Type} (r : List Bool → Option γ) (g : γ) (σ : List Bool),
      r [] = some g → firstSplit r σ = some (g, σ) := by
    intro γ r g σ h
    cases σ <;> simp [firstSplit, h]
  induction n generalizing σ with
  | zero => rfl
  | succ n ih => simp [rejectionLoop, hs A.run _ σ hA, hs (B y₀).run _ σ hB, ih]

/-- Degenerate generate-and-test: if `A` and `B` read no bit and `B` rejects, `C` never halts (it
has no exact execution path). -/
theorem rejectionSampling_run_eq_none {α : Type} (A : ProbabilisticExecution α)
    (B : α → ProbabilisticExecution Bool) {t₀ t₁ : ℕ} {y₀ : α} (hA : A.run [] = some (t₀, y₀))
    (hB : (B y₀).run [] = some (t₁, false)) (σ : List Bool) :
    (rejectionSampling A B).run σ = none :=
  rejectionLoop_eq_none A B hA hB _ σ

/-- The `n`-bit sampler halts with probability 1: `Σ_{|ω| = n} 2^{-n} = 1`. -/
theorem haltingProb_uniformBits (n : ℕ) : (uniformBits n).haltingProb = 1 := by
  let e : List.Vector Bool n ≃ (uniformBits n).sampleSpace :=
    Equiv.subtypeEquivRight fun ω => mem_sampleSpace_uniformBits.symm
  have h : ∀ v : List.Vector Bool n, pathProb (e v : List Bool) = 2⁻¹ ^ n := fun v => by
    show (2 : ℝ≥0∞)⁻¹ ^ v.1.length = _
    rw [v.2]
  rw [haltingProb, ← e.tsum_eq, tsum_fintype]
  simp only [h, Finset.sum_const, Finset.card_univ, card_vector, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

/-- The execution with no path halts with probability 0. -/
theorem haltingProb_never : never.haltingProb = 0 :=
  ENNReal.tsum_eq_zero.2 fun ω => absurd ω.2 (by simp [sampleSpace, never])

/-- The output of the `n`-bit sampler is uniform: each `n`-bit string has probability `2^{-n}`. -/
theorem outputDistribution_uniformBits (n : ℕ) (h : (uniformBits n).haltingProb = 1)
    (y : List Bool) :
    (uniformBits n).outputDistribution h y = if y.length = n then 2⁻¹ ^ n else 0 := by
  rw [outputDistribution, PMF.map_apply]
  split_ifs with hy
  · rw [tsum_eq_single ⟨y, mem_sampleSpace_uniformBits.2 hy⟩]
    · rw [(runningTime_output_uniformBits _).2, if_pos rfl]
      show (2 : ℝ≥0∞)⁻¹ ^ y.length = _
      rw [hy]
    · intro ω hω
      rw [(runningTime_output_uniformBits ω).2, if_neg]
      intro e
      exact hω (Subtype.ext e.symm)
  · refine ENNReal.tsum_eq_zero.2 fun ω => ?_
    rw [(runningTime_output_uniformBits ω).2, if_neg]
    intro e
    exact hy (by rw [e]; exact mem_sampleSpace_uniformBits.1 ω.2)

/-- An execution that never halts has infinite expected running time. -/
theorem expectedRunningTime_never : never.expectedRunningTime = ⊤ := by
  rw [expectedRunningTime, dif_neg (by rw [haltingProb_never]; exact zero_ne_one)]

/-- Reading `n` bits at one step each has expected running time `n`. -/
theorem expectedRunningTime_uniformBits (n : ℕ) : (uniformBits n).expectedRunningTime = n := by
  have h := haltingProb_uniformBits n
  rw [expectedRunningTime, dif_pos h]
  have : ∀ ω : (uniformBits n).sampleSpace,
      (uniformBits n).distribution h ω * ((uniformBits n).runningTime ω : ℝ≥0∞) =
        pathProb ω * n := fun ω => by
    rw [(runningTime_output_uniformBits ω).1]
    rfl
  rw [tsum_congr this, ENNReal.tsum_mul_right]
  change (uniformBits n).haltingProb * n = n
  rw [h, one_mul]

/-- A deterministic execution of `t` steps has expected running time `t`. -/
theorem expectedRunningTime_deterministic {β : Type} (t : ℕ) (y : β) :
    (deterministic t y).expectedRunningTime = t := by
  have hs : ∀ b : (deterministic t y).sampleSpace,
      b = ⟨[], mem_sampleSpace_deterministic.2 rfl⟩ :=
    fun b => Subtype.ext (mem_sampleSpace_deterministic.1 b.2)
  have h : (deterministic t y).haltingProb = 1 := by
    rw [haltingProb, tsum_eq_single ⟨[], mem_sampleSpace_deterministic.2 rfl⟩
      fun b hb => absurd (hs b) hb]
    simp [pathProb]
  have hZ : (deterministic t y).runningTime ⟨[], mem_sampleSpace_deterministic.2 rfl⟩ = t := rfl
  rw [expectedRunningTime, dif_pos h, tsum_eq_single ⟨[], mem_sampleSpace_deterministic.2 rfl⟩
    fun b hb => absurd (hs b) hb, hZ]
  change pathProb [] * (t : ℝ≥0∞) = t
  simp [pathProb]

/-- Reading `n` bits on input `n` runs in strict polynomial time (`n ≤ 1·n¹ + 1`). -/
theorem strictPolynomialTime_uniformBits :
    ProbabilisticAlgorithm.StrictPolynomialTime id uniformBits := by
  refine ⟨1, 1, 1, fun n σ hσ => ⟨σ.take n, σ.drop n, n, σ.take n,
    (List.take_append_drop n σ).symm, ?_, by simp⟩⟩
  have : (σ.take n).length = n := by
    rw [List.length_take]
    simp only [id_eq, one_mul, pow_one] at hσ
    omega
  exact if_pos this

/-- An algorithm that never halts is not in strict polynomial time (the bound must cover every
outcome of the coin flips, not only the exact paths). -/
theorem not_strictPolynomialTime_never :
    ¬ ProbabilisticAlgorithm.StrictPolynomialTime (fun _ : ℕ => 0) fun _ => never := by
  rintro ⟨a, b, c, h⟩
  obtain ⟨ω, τ, t, y, -, hω, -⟩ := h 0 (List.replicate (a * 0 ^ b + c) false) (by simp)
  simp [never] at hω

/-- With every input of size 1, taking `x` steps on input `x` is not strict polynomial time: the
constants may not depend on the input. -/
theorem not_strictPolynomialTime_deterministic :
    ¬ ProbabilisticAlgorithm.StrictPolynomialTime (fun _ : ℕ => 1) fun x => deterministic x () := by
  rintro ⟨a, b, c, h⟩
  obtain ⟨ω, τ, t, y, -, hω, ht⟩ := h (a + c + 1) (List.replicate (a * 1 ^ b + c) false)
    (by simp)
  dsimp only at hω ht
  have h0 : ω = [] :=
    (mem_sampleSpace_deterministic (t := a + c + 1) (y := ())).1 (by simp [sampleSpace, hω])
  subst h0
  have e : (a + c + 1, ()) = (t, y) := Option.some.inj hω
  have := (Prod.mk.inj e).1
  simp only [one_pow, mul_one] at ht
  omega

/-- A deterministic execution of `t` steps is strictly bounded by `t` (Shoup: every execution path
of length `t` is complete), not only by `t + 1`. -/
theorem timeStrictlyBoundedBy_deterministic {β : Type} (t : ℕ) (y : β) :
    (deterministic t y).TimeStrictlyBoundedBy t :=
  fun σ _ => ⟨[], σ, t, y, rfl,
    (if_pos rfl : (if ([] : List Bool) = [] then some (t, y) else none) = _), le_rfl⟩

/-- Reading `n` bits on input `n` runs in expected polynomial time. -/
theorem expectedPolynomialTime_uniformBits :
    ProbabilisticAlgorithm.ExpectedPolynomialTime id uniformBits :=
  ⟨1, 1, 0, fun n => by rw [expectedRunningTime_uniformBits]; simp⟩

/-- An algorithm that never halts is not in expected polynomial time. -/
theorem not_expectedPolynomialTime_never :
    ¬ ProbabilisticAlgorithm.ExpectedPolynomialTime (fun _ : ℕ => 0) fun _ => never := by
  rintro ⟨a, b, c, h⟩
  have := h 0
  rw [expectedRunningTime_never] at this
  exact ENNReal.natCast_ne_top _ (top_le_iff.1 this)

/-- With every input of size 1, expected time `x` on input `x` is finite on each input but not
expected polynomial time: the constants may not depend on the input. -/
theorem not_expectedPolynomialTime_deterministic :
    ¬ ProbabilisticAlgorithm.ExpectedPolynomialTime (fun _ : ℕ => 1)
      fun x => deterministic x () := by
  rintro ⟨a, b, c, h⟩
  have := h (a + c + 1)
  rw [expectedRunningTime_deterministic] at this
  have h' : a + c + 1 ≤ a * 1 ^ b + c := by exact_mod_cast this
  rw [one_pow, mul_one] at h'
  omega

/-- Shoup's oracle: `I(1 0) = 2` (the first bit is the most significant). -/
theorem bitStringValue_one_zero : bitStringValue [true, false] = 2 := by decide

/-- Shoup's oracle: `I(0 1) = 1`. -/
theorem bitStringValue_zero_one : bitStringValue [false, true] = 1 := by decide

/-- The empty string has value `0`. -/
theorem bitStringValue_nil : bitStringValue [] = 0 := rfl

/-- Leading zeros do not change `I(σ)` (a least-significant-bit-first reading doubles instead). -/
theorem bitStringValue_false_cons (σ : List Bool) :
    bitStringValue (false :: σ) = bitStringValue σ := by
  simp [bitStringValue, Nat.ofDigits_append]

/-- RN on `m = 3` (`ℓ = 2`): `1 1` gives `3`, rejected; `0 1` gives `1`, accepted; `2·(2 + 1)`
steps. -/
theorem uniformBelow_three_reject_accept :
    (uniformBelow 3).run [true, true, false, true] = some (6, 1) := by decide

/-- RN on `m = 3`: the value `3` is rejected, so `1 1` is not an exact execution path. -/
theorem uniformBelow_three_reject : (uniformBelow 3).run [true, true] = none := by decide

/-- RN on a power of two, `m = 4`: no rejection, `1 1` outputs `3` after `2 + 1` steps. -/
theorem uniformBelow_four : (uniformBelow 4).run [true, true] = some (3, 3) := by decide

/-- RN on `m = 0` never halts: there is no exact execution path. -/
theorem uniformBelow_zero_run (σ : List Bool) : (uniformBelow 0).run σ = none :=
  rejectionLoop_eq_none ((uniformBits (Nat.clog 2 0)).map bitStringValue)
    (fun y => deterministic 1 (decide (y < 0))) (t₀ := 0) (y₀ := 0) (t₁ := 1) (by decide)
    (by decide) _ σ

/-- `y ← {5, 6, 7}`: RN on `3`, path `1 0` outputs `2`, shifted to `7`. -/
theorem uniformIcc_five_seven : (uniformIcc 5 7).run [true, false] = some (3, 7) := by decide

/-- `y ← {1, …, 0}`, the empty interval, never halts. -/
theorem uniformIcc_empty (σ : List Bool) : (uniformIcc 1 0).run σ = none := by
  simp [uniformIcc, map, uniformBelow_zero_run]

/-- `y ← ℤ₃`: the RN path `1 1 0 1` gives the residue class of `1`. -/
theorem uniformZMod_three : (uniformZMod 3).run [true, true, false, true] = some (6, 1) := by
  decide

/-- The `1`-bit sampler is uniform on `{0, 1}`. -/
theorem isUniformOn_uniformBits_one : (uniformBits 1).IsUniformOn {[false], [true]} := by
  refine ⟨haltingProb_uniformBits 1, fun y => ?_⟩
  rw [outputDistribution_uniformBits]
  have hT : ({[false], [true]} : Finset (List Bool)).card = 2 := by decide
  have hmem : y ∈ ({[false], [true]} : Finset (List Bool)) ↔ y.length = 1 := by
    rw [List.length_eq_one_iff]
    constructor
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      cases a <;> simp
  by_cases hy : y.length = 1
  · rw [if_pos hy, if_pos (hmem.2 hy), hT]
    simp
  · rw [if_neg hy, if_neg (mt hmem.1 hy)]

/-- The `1`-bit sampler is not uniform on a set containing a value it never outputs. -/
theorem not_isUniformOn_uniformBits_one :
    ¬ (uniformBits 1).IsUniformOn {[false], [true], [true, true]} := by
  rintro ⟨h, hu⟩
  have := hu [true, true]
  rw [outputDistribution_uniformBits, if_neg (show ¬ [true, true].length = 1 by decide),
    if_pos (show [true, true] ∈ ({[false], [true], [true, true]} : Finset (List Bool)) by decide)]
    at this
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _) this.symm

/-- `IsUniformOn` agrees with Mathlib's uniform distribution on a finset. -/
theorem isUniformOn_iff_uniformOfFinset {β : Type} [DecidableEq β] (p : ProbabilisticExecution β)
    (T : Finset β) :
    p.IsUniformOn T ↔
      ∃ hT : T.Nonempty, ∃ h, p.outputDistribution h = PMF.uniformOfFinset T hT := by
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨y, hy⟩ := (p.outputDistribution h).support_nonempty
    have hyT : y ∈ T := by
      by_contra hn
      exact (PMF.mem_support_iff _ _).1 hy (by rw [hu, if_neg hn])
    have hT : T.Nonempty := ⟨y, hyT⟩
    refine ⟨hT, h, PMF.ext fun z => ?_⟩
    by_cases hz : z ∈ T
    · rw [hu, if_pos hz, PMF.uniformOfFinset_apply_of_mem hT hz]
    · rw [hu, if_neg hz, PMF.uniformOfFinset_apply_of_notMem hT hz]
  · rintro ⟨hT, h, e⟩
    refine ⟨h, fun y => ?_⟩
    by_cases hy : y ∈ T
    · rw [e, if_pos hy, PMF.uniformOfFinset_apply_of_mem hT hy]
    · rw [e, if_neg hy, PMF.uniformOfFinset_apply_of_notMem hT hy]

/-- No execution samples the empty set uniformly (a distribution has total mass `1`). -/
theorem not_isUniformOn_empty {β : Type} [DecidableEq β] (p : ProbabilisticExecution β) :
    ¬ p.IsUniformOn (∅ : Finset β) := fun hp => by
  obtain ⟨hT, -⟩ := (isUniformOn_iff_uniformOfFinset p ∅).1 hp
  exact Finset.not_nonempty_empty hT

/-- RN′ on `m = 3`, `k = 1`: `ℓ + k = 3` bits `1 1 1` give `7 mod 3 = 1`. -/
theorem almostUniformBelow_three_one :
    (almostUniformBelow 3 1).run [true, true, true] = some (3, 1) := by decide

/-- RN′ has no loop: its running time is strictly bounded by `⌈log₂ m⌉ + k`. -/
theorem timeStrictlyBoundedBy_almostUniformBelow (m k : ℕ) :
    (almostUniformBelow m k).TimeStrictlyBoundedBy (Nat.clog 2 m + k) := by
  intro σ hσ
  refine ⟨σ.take (Nat.clog 2 m + k), σ.drop (Nat.clog 2 m + k), Nat.clog 2 m + k,
    bitStringValue (σ.take (Nat.clog 2 m + k)) % m, (List.take_append_drop _ σ).symm, ?_,
    le_rfl⟩
  have : (σ.take (Nat.clog 2 m + k)).length = Nat.clog 2 m + k := by
    rw [List.length_take]
    omega
  show Option.map _ (if (σ.take (Nat.clog 2 m + k)).length = Nat.clog 2 m + k then
    some (Nat.clog 2 m + k, σ.take (Nat.clog 2 m + k)) else none) = _
  rw [if_pos this]
  rfl

/-- Degenerate case: RN′ on `m = 0`, `k = 1` reads `⌈log₂ 0⌉ + 1 = 1` bit and, since Lean's
`n % 0 = n`, outputs `I(σ)` itself: the bit `1` gives `1`, in `1` step. -/
theorem almostUniformBelow_zero_one : (almostUniformBelow 0 1).run [true] = some (1, 1) := by
  decide

/-- Flip until `true`: tails, tails, heads is an exact path of `3` steps with output `1`. -/
theorem coinLoop_run_tails_tails_heads :
    coinLoop.run [false, false, true] = some (3, [true]) := by decide

/-- Flip until `true`: the loop stops at the first heads, so `1 0` is not an exact path. -/
theorem coinLoop_run_heads_tails : coinLoop.run [true, false] = none := by decide

theorem rejectionLoop_coin_nil (n : ℕ) :
    rejectionLoop (uniformBits 1) (fun σ => deterministic 0 (σ == [true])) n [] = none := by
  cases n <;> rfl

theorem rejectionLoop_coin_cons (n : ℕ) (b : Bool) (σ : List Bool) :
    rejectionLoop (uniformBits 1) (fun σ => deterministic 0 (σ == [true])) (n + 1) (b :: σ) =
      if b then (if σ = [] then some (1, [true]) else none) else
        (rejectionLoop (uniformBits 1) (fun σ => deterministic 0 (σ == [true])) n σ).map
          fun r => (1 + 0 + r.1, r.2) := by
  have hA : firstSplit (uniformBits 1).run (b :: σ) = some ((1, [b]), σ) := by
    cases σ <;> rfl
  have hB : ∀ y : List Bool, firstSplit (deterministic 0 (y == [true])).run σ =
      some ((0, y == [true]), σ) := fun y => by
    cases σ <;> rfl
  rw [rejectionLoop, hA, Option.bind_some]
  dsimp only
  rw [hB, Option.bind_some]
  cases b <;> rfl

theorem rejectionLoop_coin (n : ℕ) (σ : List Bool) (t : ℕ) (y : List Bool) :
    rejectionLoop (uniformBits 1) (fun σ => deterministic 0 (σ == [true])) n σ = some (t, y) ↔
      ∃ k < n, σ = List.replicate k false ++ [true] ∧ t = k + 1 ∧ y = [true] := by
  induction n generalizing σ t with
  | zero => simp only [rejectionLoop, reduceCtorEq, false_iff]; rintro ⟨k, hk, -⟩; omega
  | succ n ih =>
    cases σ with
    | nil =>
      rw [rejectionLoop_coin_nil]
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro k _ h
      exact absurd h.symm (by simp)
    | cons b σ =>
      rw [rejectionLoop_coin_cons]
      cases b with
      | true =>
        simp only [if_true]
        constructor
        · intro h
          split at h
          · rename_i hσ
            subst hσ
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨0, by omega, rfl, rfl, rfl⟩
          · cases h
        · rintro ⟨k, -, h, rfl, rfl⟩
          cases k with
          | zero =>
            obtain rfl : σ = [] := by simpa using h
            rfl
          | succ k => simp [List.replicate_succ] at h
      | false =>
        simp only [Bool.false_eq_true, if_false, Option.map_eq_some_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨t', y'⟩, hr, rfl, rfl⟩
          obtain ⟨k, hk, rfl, rfl, rfl⟩ := (ih σ t').1 hr
          exact ⟨k + 1, by omega, rfl, by omega, rfl⟩
        · rintro ⟨k, hk, h, rfl, rfl⟩
          cases k with
          | zero => simp at h
          | succ k =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            exact ⟨(k + 1, [true]), (ih σ (k + 1)).2 ⟨k, by omega, h, rfl, rfl⟩, by omega, rfl⟩

theorem coinLoop_run (σ : List Bool) (t : ℕ) (y : List Bool) :
    coinLoop.run σ = some (t, y) ↔
      ∃ k, σ = List.replicate k false ++ [true] ∧ t = k + 1 ∧ y = [true] := by
  refine (rejectionLoop_coin _ σ t y).trans ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, ?_, h⟩⟩
  rw [h.1]
  simp

/-- The path `false^k true` of the coin-flip loop. -/
def coinPath (k : ℕ) : coinLoop.sampleSpace :=
  ⟨List.replicate k false ++ [true], by
    show (coinLoop.run _).isSome
    rw [(coinLoop_run _ (k + 1) [true]).2 ⟨k, rfl, rfl, rfl⟩]
    rfl⟩

theorem coinPath_bijective : Function.Bijective coinPath := by
  constructor
  · intro j k h
    have := congrArg (fun ω : coinLoop.sampleSpace => ω.1.length) h
    simpa [coinPath] using this
  · intro ω
    obtain ⟨k, hk, -⟩ := (coinLoop_run ω.1 _ _).1 (run_val _ ω)
    exact ⟨k, Subtype.ext hk.symm⟩

theorem runningTime_coinPath (k : ℕ) : coinLoop.runningTime (coinPath k) = k + 1 := by
  have h := (Option.some_get (coinPath k).2).symm
  obtain ⟨j, hj, ht, -⟩ := (coinLoop_run _ _ _).1 h
  have : j = k := by
    have := congrArg List.length hj
    simpa [coinPath] using this.symm
  subst this
  exact ht

theorem pathProb_coinPath (k : ℕ) : pathProb (coinPath k : List Bool) = 2⁻¹ ^ (k + 1) := by
  simp [pathProb, coinPath]

/-- The coin-flip loop halts with probability 1. -/
theorem haltingProb_coinLoop : coinLoop.haltingProb = 1 := by
  rw [haltingProb, ← (Equiv.ofBijective _ coinPath_bijective).tsum_eq]
  simp only [Equiv.ofBijective_apply, pathProb_coinPath]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Shoup Example 9.9: flipping until heads, one step per flip, has expected running time
`Σ_{j ≥ 1} j 2^{-j} = 2`. -/
theorem expectedRunningTime_coinLoop : coinLoop.expectedRunningTime = 2 := by
  rw [expectedRunningTime, dif_pos haltingProb_coinLoop,
    ← (Equiv.ofBijective _ coinPath_bijective).tsum_eq]
  simp only [Equiv.ofBijective_apply]
  change ∑' k, pathProb (coinPath k : List Bool) * (coinLoop.runningTime (coinPath k) : ℝ≥0∞) = 2
  simp only [pathProb_coinPath, runningTime_coinPath]
  have hr : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
    rw [← hasSum_nat_add_iff' 1] at h
    norm_num at h ⊢
    exact h
  have hnn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := fun n => by positivity
  have := ENNReal.ofReal_tsum_of_nonneg hnn hr.summable
  rw [hr.tsum_eq, ENNReal.ofReal_ofNat] at this
  refine Eq.trans (tsum_congr fun n => ?_) this.symm
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, mul_comm]

/-- The coin-flip loop of Shoup, Example 9.9 (flip a coin, one step per flip, until it shows
heads), `coinLoop`: its exact paths are `false^k true`,
one for each `k`, with running time `k + 1` and output `[true]`.
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
def coin : ProbabilisticExecution (List Bool) := coinLoop

/-- The inhabitant `coin` is not degenerate: it halts with probability 1 along infinitely many
exact paths, its running time is not constant (`Z = 3` on `0 0 1`) and its expected running time
is `2`.
Catalogue: nt-def-running-time-and-output-random-variables-of-a-probabilistic. -/
theorem coin_haltingProb_expectedRunningTime :
    coin.haltingProb = 1 ∧ coin.expectedRunningTime = 2 ∧ coin.runningTime (coinPath 2) = 3 :=
  ⟨haltingProb_coinLoop, expectedRunningTime_coinLoop, runningTime_coinPath 2⟩

end Computability.ProbabilisticExecution.Sanity


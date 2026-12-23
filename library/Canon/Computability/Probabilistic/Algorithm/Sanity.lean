import Canon.Lemmas.ComplementaryLemmas.Computability.Loop
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped ENNReal

namespace Computability.RandRAM

/-- `HALT`. -/
def haltProg : List Instr := [.base .halt]

/-- `IF 0 = 0 GOTO 0`, which never halts. -/
def loopProg : List Instr := [goto 0]

/-- `m[0] ← RAND; HALT`. -/
def randHalt : List Instr := [.rand (.direct 0), .base .halt]

/-- `m[0] ← RAND; IF m[0] ≠ 0 GOTO 3; GOTO 0` (index `3` is past the end: HALT). -/
def untilHeads : List Instr :=
  [.rand (.direct 0), .base (.branch .ne (.cell (.direct 0)) (.const 0) 3), goto 0]

/-- `m[1] ← m[1] + 1; HALT`, or `[a] ↦ [a + 1]`. -/
def incProg : List Instr := ofRAM [.arith .add (.direct 1) (.cell (.direct 1)) (.const 1), .halt]

/-- `m[1] ← m[1] · 2; HALT`, or `[a] ↦ [2a]`. -/
def dblProg : List Instr := ofRAM [.arith .mul (.direct 1) (.cell (.direct 1)) (.const 2), .halt]

/-- `m[1] ← m[1] - 3`, or `[a] ↦ [a - 3]` (true iff `a ≠ 3`). -/
def testProg : List Instr := ofRAM [.arith .sub (.direct 1) (.cell (.direct 1)) (.const 3)]

/-- `m[0] ← 1; m[1] ← c`, or `x ↦ [c]`. -/
def setProg (c : ℤ) : List Instr :=
  ofRAM [.arith .add (.direct 0) (.const 1) (.const 0),
    .arith .add (.direct 1) (.const c) (.const 0)]

/-- `m[0] ← 1; m[1] ← RAND`, or `x ↦ [b]` for a random bit `b`. -/
def coinProg : List Instr :=
  [.base (.arith .add (.direct 0) (.const 1) (.const 0)), .rand (.direct 1)]

/-- `m[1] ← m[1] - 1; m[2] ← m[2] + 1`, or `[a, b] ↦ [a - 1, b + 1]`. -/
def decCount : List Instr :=
  ofRAM [.arith .sub (.direct 1) (.cell (.direct 1)) (.const 1),
    .arith .add (.direct 2) (.cell (.direct 2)) (.const 1)]

/-- The bit strings of length `1`. -/
def F2 : Finset (List Bool) := {[false], [true]}

/-- The bit strings of length `2`. -/
def F4 : Finset (List Bool) := {[false, false], [false, true], [true, false], [true, true]}

/-- A path set that is all `2^k` strings of length `k` has total weight `1`. -/
theorem tsum_eq_one_of_iff {p : List Bool → Prop} (F : Finset (List Bool)) (k : ℕ)
    (hp : ∀ w, p w ↔ w ∈ F) (hF : ∀ w ∈ F, w.length = k) (hc : F.card = 2 ^ k) :
    ∑' w : {w // p w}, (2⁻¹ : ℝ≥0∞) ^ w.1.length = 1 := by
  have hS : {w | p w} = (F : Set (List Bool)) := Set.ext hp
  show ∑' w : ({w | p w} : Set (List Bool)), (2⁻¹ : ℝ≥0∞) ^ w.1.length = 1
  rw [hS, Finset.tsum_subtype' F (fun w => (2⁻¹ : ℝ≥0∞) ^ w.length),
    Finset.sum_congr rfl (g := fun _ => (2⁻¹ : ℝ≥0∞) ^ k) fun w hw => by simp only [hF w hw],
    Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

/-- A path along which the machine is still running is not complete. -/
theorem not_isCompletePath_of_isSome {P : List Instr} {xs : List ℤ} {w : List Bool}
    (h : (drive P w (RAM.initState xs)).isSome = true) : ¬ IsCompletePath P xs w := fun hc => by
  unfold IsCompletePath at hc; rw [hc] at h; cases h

/-- `loopProg` stays at `I₀` with its memory unchanged, whatever the bits. -/
theorem drive_loopProg : ∀ (u : List Bool) (m : ℕ → ℤ), drive loopProg u ⟨0, m⟩ = some ⟨0, m⟩
  | [], _ => rfl
  | b :: u, m => by
    rw [drive, show step loopProg b ⟨0, m⟩ = some ⟨0, m⟩ from rfl]; exact drive_loopProg u m

/-- `m[0] ← RAND` driven by the bit `1` stores `1`, and by the bit `0` stores `0` (over the input
`m[0] = 7`).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
theorem drive_rand_stores_bit :
    (drive [.rand (.direct 0)] [true] (RAM.initState [7])).map (fun s => s.mem 0) = some 1 ∧
      (drive [.rand (.direct 0)] [false] (RAM.initState [7])).map (fun s => s.mem 0) = some 0 := by
  decide

/-- On a program without RAND instructions a step is the deterministic RAM's step, whatever the
random bit.
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
theorem step_ofRAM (P : List RAM.Instr) (b : Bool) (s : RAM.State) :
    step (ofRAM P) b s = RAM.step P s := by
  have h2 : (ofRAM P).map Instr.toRAM = P := by
    show (P.map Instr.base).map Instr.toRAM = P
    induction P with
    | nil => rfl
    | cons i P ih => exact congrArg (i :: ·) ih
  have h1 : (ofRAM P).getD s.pc (.base .halt) = .base (P.getD s.pc .halt) :=
    List.getD_map P .halt Instr.base
  unfold step; rw [h1]; exact congrArg (RAM.step · s) h2

/-- `m[m[0]] ← RAND` with `m[0] = -1` names no cell, so the machine halts (the RAM's convention).
Catalogue: nt-def-random-bit-instruction-for-the-random-access-machine. -/
theorem step_rand_indirect_neg : step [.rand (.indirect 0)] true (RAM.initState [-1]) = none :=
  rfl

/-- `y ←$ {0,1}^{×2}` into `m[0], m[1]` driven by `b₀ b₁` stores exactly the string `b₀ b₁`, for
each of the four strings.
Catalogue: nt-not-high-level-notation-for-random-bit-and-random-bit-string-ass. -/
theorem drive_randBits : ∀ b₀ b₁ : Bool,
    (drive (randBits 0 2) [b₀, b₁] (RAM.initState [])).map (fun s => (s.mem 0, s.mem 1)) =
      some ((b₀.toNat : ℤ), (b₁.toNat : ℤ)) := by
  decide

/-- A program is deterministic exactly when it is not probabilistic.
Catalogue: nt-def-probabilistic-algorithm. -/
theorem isDeterministic_iff_not_isProbabilistic (P : List Instr) :
    IsDeterministic P ↔ ¬ IsProbabilistic P := by
  constructor
  · rintro ⟨Q, rfl⟩ ⟨γ, hγ⟩
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hγ
    cases hi
  · intro h
    induction P with
    | nil => exact ⟨[], rfl⟩
    | cons I P ih =>
      cases I with
      | base i =>
        obtain ⟨Q, hQ⟩ := ih fun ⟨γ, hγ⟩ => h ⟨γ, List.mem_cons_of_mem _ hγ⟩
        exact ⟨i :: Q, by rw [hQ]; rfl⟩
      | rand γ => exact absurd ⟨γ, List.mem_cons_self⟩ h

/-- Sampling `l + 1` random bits is probabilistic; sampling none is deterministic.
Catalogue: nt-def-probabilistic-algorithm. -/
theorem randBits_isProbabilistic (a l : ℕ) :
    IsProbabilistic (randBits a (l + 1)) ∧ IsDeterministic (randBits a 0) :=
  ⟨⟨.direct (a + 0), List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos l), rfl⟩⟩, ⟨[], rfl⟩⟩

/-- The exact paths of `HALT` are the strings of length `1`: HALT is the first step executed.
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
theorem isExactPath_haltProg_iff (xs : List ℤ) (w : List Bool) :
    IsExactPath haltProg xs w ↔ w.length = 1 := by
  constructor
  · rintro ⟨u, b, s, rfl, hu, -⟩
    cases u with
    | nil => rfl
    | cons a u =>
      have h : drive haltProg (a :: u) (RAM.initState xs) = none := rfl
      rw [h] at hu; cases hu
  · intro hw
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hw
    exact ⟨[], b, _, rfl, rfl, rfl⟩

/-- For `HALT`, the path `10` is complete but not exact.
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
theorem haltProg_complete_not_exact (xs : List ℤ) :
    IsCompletePath haltProg xs [true, false] ∧ ¬ IsExactPath haltProg xs [true, false] :=
  ⟨rfl, fun h => absurd ((isExactPath_haltProg_iff xs _).mp h) (by decide)⟩

/-- `GOTO 0` has no complete execution path.
Catalogue: nt-def-execution-path-complete-execution-path-and-exact-execution-p. -/
theorem not_isCompletePath_loopProg (xs : List ℤ) (w : List Bool) :
    ¬ IsCompletePath loopProg xs w := by
  have h := drive_loopProg w (RAM.initState xs).mem
  change drive loopProg w (RAM.initState xs) = _ at h
  exact not_isCompletePath_of_isSome (by rw [h]; rfl)

/-- The exact paths of `m[0] ← RAND; HALT` are the four strings of length `2`. -/
theorem isExactPath_randHalt_iff (xs : List ℤ) (w : List Bool) :
    IsExactPath randHalt xs w ↔ w ∈ F4 := by
  constructor
  · rintro ⟨u, b, s, rfl, hu, hs⟩
    rcases u with _ | ⟨a, _ | ⟨c, u⟩⟩
    · obtain rfl := Option.some.inj hu
      have h : (step randHalt b (RAM.initState xs)).isSome = true := rfl
      rw [hs] at h; cases h
    · cases a <;> cases b <;> decide
    · have h : drive randHalt (a :: c :: u) (RAM.initState xs) = none := rfl
      rw [h] at hu; cases hu
  · intro hw
    have key : ∀ a b, IsExactPath randHalt xs [a, b] := fun a b => ⟨[a], b, _, rfl, rfl, rfl⟩
    simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact key _ _

/-- `m[0] ← RAND; HALT` halts with probability `1` (its exact paths are the four strings of length
`2`, each of weight `1/4`): Example 9.1, with a running time strictly bounded by `2`.
Catalogue: nt-def-halting-probability-of-a-probabilistic-algorithm-and-its-ass. -/
theorem haltingProb_randHalt (xs : List ℤ) : haltingProb randHalt xs = 1 :=
  tsum_eq_one_of_iff F4 2 (isExactPath_randHalt_iff xs) (by decide) (by decide)

/-- `GOTO 0` halts with probability `0`.
Catalogue: nt-def-halting-probability-of-a-probabilistic-algorithm-and-its-ass. -/
theorem haltingProb_loopProg (xs : List ℤ) : haltingProb loopProg xs = 0 := by
  refine ENNReal.tsum_eq_zero.mpr ?_
  rintro ⟨_, u, b, s, -, hu, hs⟩
  have h := drive_loopProg u (RAM.initState xs).mem
  change drive loopProg u (RAM.initState xs) = _ at h
  rw [h] at hu; cases hu
  rw [show step loopProg b ⟨0, (RAM.initState xs).mem⟩ = some ⟨0, (RAM.initState xs).mem⟩
    from rfl] at hs
  cases hs

/-- The running time of `m[0] ← RAND; HALT` is strictly bounded by `2` and by `3`, not by `1`.
Catalogue: nt-def-running-time-strictly-bounded-by-a-given-value. -/
theorem runningTimeStrictlyBoundedBy_randHalt (xs : List ℤ) :
    RunningTimeStrictlyBoundedBy randHalt xs 2 ∧ RunningTimeStrictlyBoundedBy randHalt xs 3 ∧
      ¬ RunningTimeStrictlyBoundedBy randHalt xs 1 := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun h => ?_⟩
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hw; rfl
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hw; rfl
  · exact not_isCompletePath_of_isSome (P := randHalt) (xs := xs) (w := [false]) rfl (h _ rfl)

/-- Flipping until heads is not strictly bounded by `3`, although the path `1··` completes: the
path `000` is still running.
Catalogue: nt-def-running-time-strictly-bounded-by-a-given-value. -/
theorem not_runningTimeStrictlyBoundedBy_untilHeads (xs : List ℤ) :
    ¬ RunningTimeStrictlyBoundedBy untilHeads xs 3 := fun h =>
  not_isCompletePath_of_isSome (P := untilHeads) (xs := xs) (w := [false, false, false]) rfl
    (h _ rfl)

end Computability.RandRAM

/-! ### Composed programs -/

namespace ComplementaryLemmas.RandRAM

open Computability Computability.RandRAM

/-- `incProg` takes `[a]` to `[a + 1]`. -/
theorem law_incProg (G : List ℤ → ℝ≥0∞) (a : ℤ) : law incProg G [a] = G [a + 1] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]; rfl

/-- `dblProg` takes `[a]` to `[2a]`. -/
theorem law_dblProg (G : List ℤ → ℝ≥0∞) (a : ℤ) : law dblProg G [a] = G [a * 2] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]; rfl

/-- `testProg` takes `[a]` to `[a - 3]`. -/
theorem law_testProg (G : List ℤ → ℝ≥0∞) (a : ℤ) : law testProg G [a] = G [a - 3] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]; rfl

/-- `decCount` takes `[a, b]` to `[a - 1, b + 1]`. -/
theorem law_decCount (G : List ℤ → ℝ≥0∞) (a b : ℤ) : law decCount G [a, b] = G [a - 1, b + 1] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]
  rfl

/-- `setProg c` puts out `[c]`. -/
theorem law_setProg (G : List ℤ → ℝ≥0∞) (c : ℤ) (x : List ℤ) : law (setProg c) G x = G [c] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]
  exact congrArg (fun c => G [c]) (add_zero c)

/-- `coinProg` puts out `[0]` or `[1]`, each with probability `1/2`. -/
theorem law_coinProg (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law coinProg G x = 2⁻¹ * G [0] + 2⁻¹ * G [1] := by
  rw [law, pathSum_of_step fun _ => rfl, pathSum_eq, Fintype.sum_bool, add_comm]
  congr 2
  · exact (pathSum_of_halt fun _ => rfl).trans rfl
  · exact (pathSum_of_halt fun _ => rfl).trans rfl

/-- The output of the serial composition on `x` is distributed like `B(A(x))`.
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
theorem outputProb_serial (A B : List Instr) (x z : List ℤ) :
    outputProb (serial A B) x z = ∑' y, outputProb A x y * outputProb B y z := by
  simp only [outputProb_eq_law _ _ z, law_serial]
  exact law_eq_tsum A _ x

/-- If `A` and `B` halt with probability `1` on all inputs, so does their serial composition.
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
theorem haltingProb_serial {A B : List Instr} (hA : ∀ x : List ℤ, haltingProb A (x.length :: x) = 1)
    (hB : ∀ x : List ℤ, haltingProb B (x.length :: x) = 1) (x : List ℤ) :
    haltingProb (serial A B) (x.length :: x) = 1 := by
  simp only [haltingProb_eq_law] at hA hB ⊢
  rw [law_serial, (funext hB : law B 1 = 1), hA]

/-- The second algorithm does not see what the first one has left besides its output. Here `A` puts
out the empty list, after writing `1` in a cell beside it, and `B` puts out what it finds in this
cell, which is `0`.
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
theorem serial_unused_cell :
    let P := serial (ofRAM [.arith .add (.direct 1) (.const 1) (.const 0)])
      (ofRAM [.arith .add (.direct 0) (.const 1) (.const 0)])
    ∀ u b s, drive P u (RAM.initState [0]) = some s → step P b s = none →
      RAM.readOutput s.mem = [0] := by
  refine fun u b s hu hs => readOutput_eq_of_law (x := []) ?_ hu hs
  rw [law_serial, law, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]
  refine Eq.trans (congrArg (law _ _) (rfl : _ = [])) ?_
  rw [law, pathSum_of_step fun _ => rfl, pathSum_of_halt fun _ => rfl]
  exact if_pos rfl

/-- The output of the conditional on `x` is distributed like `B(x)` where `A(x)` is true, and like
`C(x)` where it is false.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem outputProb_cond (A B C : List Instr) (x z : List ℤ) :
    outputProb (cond A B C) x z = ∑' y, outputProb A x y *
      if y.headD 0 ≠ 0 then outputProb B x z else outputProb C x z := by
  simp only [outputProb_eq_law _ _ z, law_cond]
  exact law_eq_tsum A _ x

/-- If `A`, `B` and `C` halt with probability `1` on all inputs, so does the conditional.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem haltingProb_cond {A B C : List Instr}
    (hA : ∀ x : List ℤ, haltingProb A (x.length :: x) = 1)
    (hB : ∀ x : List ℤ, haltingProb B (x.length :: x) = 1)
    (hC : ∀ x : List ℤ, haltingProb C (x.length :: x) = 1) (x : List ℤ) :
    haltingProb (cond A B C) (x.length :: x) = 1 := by
  simp only [haltingProb_eq_law] at hA hB hC ⊢
  simp only [law_cond, hB, hC, ite_self]
  exact hA x

/-- With a random bit as the test, `if b then [1] else [2]` puts out either list with probability
`1/2`.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem cond_coinProg (x : List ℤ) :
    outputProb (cond coinProg (setProg 1) (setProg 2)) x [1] = 2⁻¹ ∧
      outputProb (cond coinProg (setProg 1) (setProg 2)) x [2] = 2⁻¹ := by
  simp [outputProb_eq_law, law_cond, law_coinProg, law_setProg]

/-- The branches get the input `x` itself, not what the test has made of it: with a test that always
puts out `[0]`, and two branches that do nothing, the output is `x`.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem cond_input (x : List ℤ) :
    let P := cond (ofRAM [.arith .add (.direct 0) (.const 1) (.const 0),
      .arith .add (.direct 1) (.const 0) (.const 0)]) [] []
    ∀ u b s, drive P u (RAM.initState (x.length :: x)) = some s → step P b s = none →
      RAM.readOutput s.mem = x := by
  refine fun u b s hu hs => readOutput_eq_of_law ?_ hu hs
  rw [law_cond]
  exact (law_setProg _ 0 x).trans ((if_neg (not_not.2 rfl)).trans
    ((law_of_halt fun _ => rfl).trans (if_pos rfl)))

/-- The output of the loop on `x` is distributed like that of the loop on `B(x)` where `A(x)` is
true, and is `x` where it is false.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem outputProb_whileLoop (A B : List Instr) (x z : List ℤ) :
    outputProb (whileLoop A B) x z = ∑' y, outputProb A x y *
      if y.headD 0 ≠ 0 then ∑' x', outputProb B x x' * outputProb (whileLoop A B) x' z
      else if x = z then 1 else 0 := by
  simp only [outputProb_eq_law _ _ z, ← law_eq_tsum]
  exact law_whileLoop_eq A B _ x

/-- A loop whose test fails at once puts out its input: here the test always puts out `[0]`.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem whileLoop_input (x : List ℤ) :
    let P := whileLoop (ofRAM [.arith .add (.direct 0) (.const 1) (.const 0),
      .arith .add (.direct 1) (.const 0) (.const 0)]) []
    ∀ u b s, drive P u (RAM.initState (x.length :: x)) = some s → step P b s = none →
      RAM.readOutput s.mem = x := by
  refine fun u b s hu hs => readOutput_eq_of_law ?_ hu hs
  rw [law_whileLoop_eq]
  exact (law_setProg _ 0 x).trans ((if_neg (not_not.2 rfl)).trans (if_pos rfl))

/-- One round of a truncated loop. -/
theorem law_whileTrunc_succ (A B : List Instr) (n : ℕ) (G : List ℤ → ℝ≥0∞) (x : List ℤ) :
    law (whileTrunc A B (n + 1)) G x = law A (fun b => if b.headD 0 ≠ 0 then
      law B (law (whileTrunc A B n) G) x else G x) x := by
  rw [whileTrunc, unroll, law_cond, law_serial]
  simp only [law_of_halt (P := [.base .halt]) fun _ => rfl]
  rfl

/-- The output of `C_{n+1}` on `x` is distributed like that of `C_n` on `B(x)` where `A(x)` is true.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem outputProb_whileTrunc_succ (A B : List Instr) (n : ℕ) (x z : List ℤ) :
    outputProb (whileTrunc A B (n + 1)) x z = ∑' y, outputProb A x y *
      if y.headD 0 ≠ 0 then ∑' x', outputProb B x x' * outputProb (whileTrunc A B n) x' z
      else if x = z then 1 else 0 := by
  simp only [outputProb_eq_law _ _ z, ← law_eq_tsum]
  exact law_whileTrunc_succ A B n _ x

/-- Where the test fails, the truncation `C_1` puts out its input: here the test always puts out
`[0]`.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem whileTrunc_input (x : List ℤ) :
    let P := whileTrunc (ofRAM [.arith .add (.direct 0) (.const 1) (.const 0),
      .arith .add (.direct 1) (.const 0) (.const 0)]) [] 1
    ∀ u b s, drive P u (RAM.initState (x.length :: x)) = some s → step P b s = none →
      RAM.readOutput s.mem = x := by
  refine fun u b s hu hs => readOutput_eq_of_law ?_ hu hs
  rw [law_whileTrunc_succ]
  exact (law_setProg _ 0 x).trans ((if_neg (not_not.2 rfl)).trans (if_pos rfl))

/-- If `A` and `B` halt with probability `1` on all inputs, so does every truncation, and the loop
halts with probability `1 - β`.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem haltingProb_loop {A B : List Instr} (hA : ∀ x : List ℤ, haltingProb A (x.length :: x) = 1)
    (hB : ∀ x : List ℤ, haltingProb B (x.length :: x) = 1) (x : List ℤ) :
    (∀ n, haltingProb (whileTrunc A B n) (x.length :: x) = 1) ∧
      haltingProb (whileLoop A B) (x.length :: x) = 1 - whileIterProbLim A B (x.length :: x) :=
  ⟨fun n => haltingProb_whileTrunc hA hB n x, haltingProb_whileLoop hA hB x⟩

/-- The numbers `β_n` do not increase.
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
theorem whileIterProb_antitone (A B : List Instr) (x : List ℤ) :
    Antitone (whileIterProb A B (x.length :: x)) := antitone_whileIterProb A B x

/-- `β_1 = 0` for a loop whose test is always false: `C_1` never reaches `C_0`. So `β = 0`.
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
theorem whileIterProb_setProg_zero (B : List Instr) (x : List ℤ) :
    whileIterProb (setProg 0) B (x.length :: x) 1 = 0 ∧
      whileIterProbLim (setProg 0) B (x.length :: x) = 0 := by
  have h : whileIterProb (setProg 0) B (x.length :: x) 1 = 0 := by
    rw [whileIterProb_succ, law_setProg]; exact if_neg (not_not.2 rfl)
  exact ⟨h, le_antisymm ((iInf_le _ 1).trans h.le) zero_le⟩

/-- An infinite loop: if the test is always true, then `β_n = 1` for every `n`, and the loop halts
with probability `0`.
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
theorem whileIterProb_setProg_one (x : List ℤ) (n : ℕ) :
    whileIterProb (setProg 1) [] (x.length :: x) n = 1 ∧
      haltingProb (whileLoop (setProg 1) []) (x.length :: x) = 0 := by
  have h (n : ℕ) (x : List ℤ) : whileIterProb (setProg 1) [] (x.length :: x) n = 1 := by
    induction n with
    | zero => exact whileIterProb_zero ..
    | succ n ih =>
      rw [whileIterProb_succ, law_setProg]
      exact (if_pos one_ne_zero).trans ((law_of_halt fun _ => rfl).trans ih)
  refine ⟨h n x, ?_⟩
  rw [haltingProb_whileLoop (fun x => by rw [haltingProb_eq_law, law_setProg]; rfl)
    fun x => by rw [haltingProb_eq_law]; exact law_of_halt fun _ => rfl]
  simp [whileIterProbLim, h]

/-- A coin is tossed until it shows `0`. Then `β_n = 2 ^ (-n)` for every `n`, so that the loop halts
with probability `1`, although the number of its rounds is not bounded.
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
theorem whileIterProb_coinProg (x : List ℤ) (n : ℕ) :
    whileIterProb coinProg [] (x.length :: x) n = 2⁻¹ ^ n ∧
      haltingProb (whileLoop coinProg []) (x.length :: x) = 1 := by
  constructor
  · induction n with
    | zero => exact (whileIterProb_zero ..).trans (pow_zero _).symm
    | succ n ih =>
      rw [whileIterProb_succ, law_coinProg]
      simp only [List.headD_cons, ne_eq, not_true_eq_false, if_false, one_ne_zero,
        not_false_eq_true, if_true, mul_zero, zero_add, pow_succ', ← ih]
      exact congrArg _ (law_of_halt fun _ => rfl)
  · rw [haltingProb_eq_law]
    have h : law (whileLoop coinProg []) 1 x = 2⁻¹ + 2⁻¹ * law (whileLoop coinProg []) 1 x := by
      conv_lhs => rw [law_whileLoop_eq, law_coinProg]
      simp [law_of_halt (P := []) fun _ => rfl]
    have hne : 2⁻¹ * law (whileLoop coinProg []) 1 x ≠ ⊤ := ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (law_one_le _ x))
    have h' : 2⁻¹ * law (whileLoop coinProg []) 1 x + 2⁻¹ * law (whileLoop coinProg []) 1 x =
        2⁻¹ * law (whileLoop coinProg []) 1 x + 2⁻¹ * 1 := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, mul_one, add_comm, ← h]
    exact (ENNReal.mul_right_inj (by simp) (by simp)).1 ((ENNReal.add_right_inj hne).1 h')

/-- A loop that is infinite on some inputs: it halts with probability `1/2` when its input is a
random bit.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem haltingProb_serial_coinProg_whileLoop (x : List ℤ) :
    haltingProb (serial coinProg (whileLoop [] [])) (x.length :: x) = 2⁻¹ := by
  have h (y : List ℤ) : law (whileLoop [] []) 1 y ≤ if y.headD 0 ≠ 0 then 0 else 1 := by
    rw [law_whileLoop]
    refine OrderHom.lfp_le (turn [] [] 1) (a := fun y => if y.headD 0 ≠ 0 then 0 else 1)
      (fun y => ?_) y
    rw [turn_apply, law_of_halt fun _ => rfl, law_of_halt fun _ => rfl]
    by_cases hy : y.headD 0 ≠ 0
    · exact (if_pos hy).le
    · exact ((if_neg hy).trans (if_neg hy).symm).le
  have h₁ : law (whileLoop [] []) 1 [1] = 0 := le_antisymm (h [1]) zero_le
  have h₀ : law (whileLoop [] []) 1 [0] = 1 := by
    rw [law_whileLoop_eq, law_of_halt fun _ => rfl]; rfl
  rw [haltingProb_eq_law, law_serial, law_coinProg, h₀, h₁, mul_one, mul_zero, add_zero]

end ComplementaryLemmas.RandRAM

/-! ### Examples of composed programs -/

namespace Computability.RandRAM

open ComplementaryLemmas.RandRAM

/-- On the list `[3]`, the serial composition of `m[1] ← m[1] + 1` and `m[1] ← m[1] · 2` puts out
`[8]` (`B(A(x))`, not `A(B(x))`, which is `[7]`).
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
theorem serial_incProg_dblProg : outputProb (serial incProg dblProg) [3] [8] = 1 := by
  rw [outputProb_eq_law, law_serial, law_incProg, law_dblProg]
  exact if_pos rfl

/-- The serial composition of `HALT` (the identity) with `m[1] ← m[1] · 2` runs the second: on `[3]`
it puts out `[6]`.
Catalogue: nt-con-serial-composition-of-two-probabilistic-algorithms. -/
theorem serial_haltProg_dblProg : outputProb (serial haltProg dblProg) [3] [6] = 1 := by
  rw [outputProb_eq_law, law_serial, law_of_halt fun _ => rfl, law_dblProg]
  exact if_pos rfl

/-- `if a ≠ 3 then [1] else [2]` puts out `[1]` on `[5]` and `[2]` on `[3]`.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem cond_testProg : outputProb (cond testProg (setProg 1) (setProg 2)) [5] [1] = 1 ∧
    outputProb (cond testProg (setProg 1) (setProg 2)) [3] [2] = 1 := by
  simp [outputProb_eq_law, law_cond, law_testProg, law_setProg]

/-- When both branches loop forever, the conditional does not halt.
Catalogue: nt-con-conditional-construct-built-from-probabilistic-algorithms. -/
theorem haltingProb_cond_loops (A : List Instr) (x : List ℤ) :
    haltingProb (cond A [goto 0] [goto 0]) (x.length :: x) = 0 := by
  simp only [haltingProb_eq_law, law_cond, law_goto, ite_self]
  rw [law]
  simpa using pathSum_const_mul A 0 0 ⟨0, start x⟩

/-- `while a ≠ 0 do (a ← a - 1; b ← b + 1)` puts out `[0, 2]` on `[2, 0]` and `[0, 0]` on `[0, 0]`
(the test is made again in every round and may fail at once).
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem whileLoop_decCount : outputProb (whileLoop haltProg decCount) [2, 0] [0, 2] = 1 ∧
    outputProb (whileLoop haltProg decCount) [0, 0] [0, 0] = 1 := by
  have h (G : List ℤ → ℝ≥0∞) (a b : ℤ) : law (whileLoop haltProg decCount) G [a, b] =
      if a ≠ 0 then law (whileLoop haltProg decCount) G [a - 1, b + 1] else G [a, b] := by
    rw [law_whileLoop_eq, law_of_halt fun _ => rfl, law_decCount]; rfl
  constructor
  · rw [outputProb_eq_law, h, if_pos (by decide), h, if_pos (by decide), h, if_neg (by decide)]
    exact if_pos rfl
  · rw [outputProb_eq_law, h, if_neg (by decide)]
    exact if_pos rfl

/-- The truncation `C_2` of the countdown loop on `[1, 0]` runs one round (`C_1(B(x))`) and then
halts through the test, with the output `[0, 1]`. On `[3, 0]` it halts in `C_0`, after two rounds.
Catalogue: nt-con-iterative-while-loop-construct-built-from-probabilistic-algo. -/
theorem whileTrunc_two_decCount : outputProb (whileTrunc haltProg decCount 2) [1, 0] [0, 1] = 1 ∧
    outputProb (whileTrunc haltProg decCount 2) [3, 0] [1, 2] = 1 := by
  have h (G : List ℤ → ℝ≥0∞) (a b : ℤ) (n : ℕ) :
      law (whileTrunc haltProg decCount (n + 1)) G [a, b] =
      if a ≠ 0 then law (whileTrunc haltProg decCount n) G [a - 1, b + 1] else G [a, b] := by
    rw [law_whileTrunc_succ, law_of_halt fun _ => rfl, law_decCount]; rfl
  constructor
  · rw [outputProb_eq_law, h, if_pos (by decide), h, if_neg (by decide)]
    exact if_pos rfl
  · rw [outputProb_eq_law, h, if_pos (by decide), h, if_pos (by decide)]
    exact (law_of_halt fun _ => rfl).trans (if_pos rfl)

/-- `β_0 = 1`: `C_0` always terminates by executing `C_0`.
Catalogue: nt-def-probability-beta-n-that-the-while-loop-construct-executes-at. -/
theorem whileIterProb_zero (A B : List Instr) (xs : List ℤ) : whileIterProb A B xs 0 = 1 :=
  (haltingProb_eq_pathSum _ xs).trans (pathSum_of_halt fun _ => rfl)

end Computability.RandRAM

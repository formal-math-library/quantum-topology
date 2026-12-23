import Canon.Lemmas.Complexity.UniversalBQP.RowProgram
import Canon.Lemmas.Quantum.Wire.Sampling

/-!
# The majority of three runs of a quantum circuit

A circuit is run on three copies of its register, and each bit of the answer is the majority of the
three bits of the copies. If one run gives an outcome in a set `S` with probability `p`, then at
least two of the three runs do so with probability `3 p ^ 2 - 2 p ^ 3`, which is more than `p` for
`1 / 2 < p < 1`.

## Main results

* `Quantum.Wire.wireCircuitMatrix_copySteps_mulVec_prodState`: a circuit on the wires of one copy.
* `Quantum.Wire.sum_normSq_prodState_mul_assemble`: the outcomes of the copies are independent.
* `Quantum.Wire.le_sum_prod_mul_of_two_mem`: at least two of three independent trials succeed.
* `Quantum.Wire.le_measureProb_majoritySteps`: the majority circuit.
-/

namespace Quantum.Wire

open Complexity.CircuitAcceptance Matrix

/-- The outcomes of independent copies: the sum, over all bit strings, of the squared absolute
values of the amplitudes of a product state times a weight is the sum over the outcomes `z t` of the
copies of the weight times the product of their probabilities. -/
theorem sum_normSq_prodState_mul_assemble {X Tt : Type} [Fintype Tt] {q : ℕ} [Fintype X]
    [DecidableEq X] [DecidableEq Tt] (ι : Tt → Fin q → X)
    (hι : ∀ t t' m m', ι t m = ι t' m' → t = t' ∧ m = m') (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) (F : (X → Bool) → ℝ) :
    ∑ y, Complex.normSq (prodState ι s φ y) * F y =
      ∑ z : Tt → Fin q → Bool, (∏ t, Complex.normSq (φ t (z t))) * F (assemble ι s z) := by
  symm
  refine Fintype.sum_of_injective (assemble ι s) (fun z z' h => ?_) _ _ (fun y hy => ?_)
    fun z => ?_
  · funext t m
    have := congrFun h (ι t m)
    rwa [assemble_apply ι hι, assemble_apply ι hι] at this
  · have hcl : ¬∀ i, IsClassical ι i → y i = s i := by
      intro hcl
      refine hy ⟨fun t m => y (ι t m), funext fun i => ?_⟩
      by_cases hi : IsClassical ι i
      · rw [assemble_of_isClassical ι s _ hi, hcl i hi]
      · unfold IsClassical at hi
        simp only [not_forall, not_not] at hi
        obtain ⟨t, m, rfl⟩ := hi
        rw [assemble_apply ι hι]
    rw [prodState, if_neg hcl, Complex.normSq_zero, zero_mul]
  · rw [prodState, if_pos fun i hi => assemble_of_isClassical ι s z hi, map_prod]
    simp only [assemble_apply ι hι]

section Copy

variable {ι : Type*} (C : ι → Gate) {n base q Tn : ℕ}

/-- The steps of a wire circuit on a register of `q + 1` qubits, carried out on the copy `t`. -/
def copySteps (base q t : ℕ) (c : List (ι × List ℕ)) : List (ι × List ℕ) :=
  c.map fun x => (x.1, x.2.map fun j => base + t * (q + 1) + j)

/-- The wires of a step, carried out on a copy, are valid. -/
theorem isValid_map_copy (h : base + Tn * (q + 1) ≤ n) (t : Fin Tn) {k : ℕ} {ws : List ℕ}
    (hv : IsValid k (q + 1) ws) : IsValid k n (ws.map fun j => base + t * (q + 1) + j) := by
  have h1 : (t.val + 1) * (q + 1) ≤ Tn * (q + 1) := Nat.mul_le_mul_right _ t.2
  rw [Nat.succ_mul] at h1
  refine ⟨by simp [hv.1], hv.2.1.map fun a b hab => Nat.add_left_cancel hab, fun a ha => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  have := hv.2.2 j hj
  omega

/-- A wire circuit on the wires of the copy `t` acts on the state of that copy. -/
theorem wireCircuitMatrix_copySteps_mulVec_prodState (h : base + Tn * (q + 1) ≤ n)
    (s : Fin n → Bool) (t : Fin Tn) (c : List (ι × List ℕ))
    (hc : ∀ x ∈ c, IsValid (C x.1).1 (q + 1) x.2) (φ : Fin Tn → (Fin (q + 1) → Bool) → ℂ) :
    (wireCircuitMatrix C n (copySteps base q t c)).mulVec (prodState (copyWire h) s φ) =
      prodState (copyWire h) s
        (Function.update φ t ((wireCircuitMatrix C (q + 1) c).mulVec (φ t))) := by
  induction c generalizing φ with
  | nil =>
    rw [copySteps, List.map_nil, wireCircuitMatrix_nil, wireCircuitMatrix_nil, Matrix.one_mulVec,
      Matrix.one_mulVec, Function.update_eq_self]
  | cons x c ih =>
    have hv := hc x List.mem_cons_self
    have hL := isValid_map_copy h t hv
    have hfun : toFun hL = fun m => copyWire h t (toFun hv m) := by
      funext m
      refine Fin.ext ?_
      rw [copyWire_val, toFun_val, toFun_val, List.getElem_map]
    rw [copySteps, List.map_cons, wireCircuitMatrix_cons, wireCircuitMatrix_cons,
      ← Matrix.mulVec_mulVec, wireStepMatrix_of_isValid C n (s := (x.1, _)) hL,
      wireStepMatrix_of_isValid C (q + 1) hv, hfun,
      opAt_mulVec_prodState _ (copyWire h) (copyWire_inj h) s φ t (toFun_injective hv)]
    exact (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) _).trans (by
      rw [Function.update_self, Function.update_idem, Matrix.mulVec_mulVec])

end Copy

/-! ### Two of three independent trials -/

/-- In three independent trials with outcomes in `U`, each outcome `u` having the probability `P u`,
a weight that is at least `1` whenever two of the outcomes lie in `S` has at least the expectation
`3 p ^ 2 - 2 p ^ 3`, where `p` is the probability of `S`. -/
theorem le_sum_prod_mul_of_two_mem {U : Type} [Fintype U] [DecidableEq U] {P : U → ℝ}
    (hP : ∀ u, 0 ≤ P u) (hP1 : ∑ u, P u = 1) (S : Set U) {F : (Fin 3 → U) → ℝ}
    (hF : ∀ z, 0 ≤ F z) (hF1 : ∀ z i j, i ≠ j → z i ∈ S → z j ∈ S → 1 ≤ F z) :
    3 * (∑ u, S.indicator P u) ^ 2 - 2 * (∑ u, S.indicator P u) ^ 3 ≤
      ∑ z : Fin 3 → U, (∏ t, P (z t)) * F z := by
  classical
  have hprod (h : Fin 3 → U → ℝ) : ∑ z : Fin 3 → U, ∏ t, h t (z t) = ∏ t, ∑ u, h t u := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have e₁ := hprod ![S.indicator P, S.indicator P, P]
  have e₂ := hprod ![P, S.indicator P, S.indicator P]
  have e₃ := hprod ![S.indicator P, P, S.indicator P]
  have e₄ := hprod ![S.indicator P, S.indicator P, S.indicator P]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, hP1] at e₁ e₂ e₃ e₄
  have key : 3 * (∑ u, S.indicator P u) ^ 2 - 2 * (∑ u, S.indicator P u) ^ 3 =
      ∑ z : Fin 3 → U, (S.indicator P (z 0) * S.indicator P (z 1) * P (z 2) +
        P (z 0) * S.indicator P (z 1) * S.indicator P (z 2) +
          S.indicator P (z 0) * P (z 1) * S.indicator P (z 2) -
            2 * (S.indicator P (z 0) * S.indicator P (z 1) * S.indicator P (z 2))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      e₁, e₂, e₃, e₄]
    ring
  rw [key]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Fin.prod_univ_three]
  have h₀ : 0 ≤ P (z 0) * P (z 1) * P (z 2) := by
    have := hP (z 0)
    have := hP (z 1)
    have := hP (z 2)
    positivity
  have h₁ := hF z
  have h₂ := hF1 z 0 1 (by decide)
  have h₃ := hF1 z 1 2 (by decide)
  have h₄ := hF1 z 0 2 (by decide)
  by_cases ha : z 0 ∈ S <;> by_cases hb : z 1 ∈ S <;> by_cases hc : z 2 ∈ S <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, ha, hb, hc, not_false_eq_true,
      forall_true_left, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h₂ h₃ h₄ ⊢ <;>
    nlinarith

/-! ### The majority circuit -/

/-- The majority of three bits. -/
def majority (a b c : Bool) : Bool :=
  xor (a && b) (xor (b && c) (a && c))

/-- The program that writes the word of the first `k` wires on each of the three copies of a
register of `q + 1` qubits that follow the first `q + 1` wires, and clears it there. -/
def spreadOps (q k : ℕ) : List (List ℕ) :=
  rowOps (fun i => q + 1 + i) (fun i => [[i]]) k ++
    (rowOps (fun i => q + 1 + (q + 1) + i) (fun i => [[i]]) k ++
      (rowOps (fun i => q + 1 + 2 * (q + 1) + i) (fun i => [[i]]) k ++
        rowOps (fun i => i) (fun i => [[q + 1 + i]]) k))

/-- The program that writes the majorities of the first `m` wires of the three copies on the first
`m` wires. -/
def majorityOps (q m : ℕ) : List (List ℕ) :=
  rowOps (fun j => j) (fun j =>
    [[q + 1 + j, q + 1 + (q + 1) + j], [q + 1 + (q + 1) + j, q + 1 + 2 * (q + 1) + j],
      [q + 1 + j, q + 1 + 2 * (q + 1) + j]]) m

/-- The values of the wires after a word has been written on the three copies. -/
theorem runOps_spreadOps {q : ℕ} (x : List Bool) (h : x.length ≤ q + 1) :
    (∀ i < q + 1, runOps (spreadOps q x.length) (loadWord 0 x) i = false) ∧
      ∀ t < 3, ∀ i < q + 1,
        runOps (spreadOps q x.length) (loadWord 0 x) (q + 1 + t * (q + 1) + i) =
          x.getD i false := by
  have h₀ (j : ℕ) : loadWord 0 x j = x.getD j false := by
    rw [← Nat.zero_add j, loadWord_add, Nat.zero_add]
  have h₀' (j : ℕ) (hj : x.length ≤ j) : loadWord 0 x j = false := by
    rw [h₀, List.getD_eq_default _ _ hj]
  obtain ⟨s₁, e₁⟩ : ∃ s, s = runOps (rowOps (fun i => q + 1 + i) (fun i => [[i]]) x.length)
    (loadWord 0 x) := ⟨_, rfl⟩
  obtain ⟨s₂, e₂⟩ : ∃ s, s = runOps (rowOps (fun i => q + 1 + (q + 1) + i) (fun i => [[i]])
    x.length) s₁ := ⟨_, rfl⟩
  obtain ⟨s₃, e₃⟩ : ∃ s, s = runOps (rowOps (fun i => q + 1 + 2 * (q + 1) + i) (fun i => [[i]])
    x.length) s₂ := ⟨_, rfl⟩
  obtain ⟨s₄, e₄⟩ : ∃ s, s = runOps (rowOps (fun i => i) (fun i => [[q + 1 + i]]) x.length) s₃ :=
    ⟨_, rfl⟩
  have h₁ := congrFun (e₁.trans (runOps_rowOps_copy h _))
  have h₂ := congrFun (e₂.trans (runOps_rowOps_copy (by omega) _))
  have h₃ := congrFun (e₃.trans (runOps_rowOps_copy (by omega) _))
  have h₄ := congrFun (e₄.trans (runOps_rowOps_clear h _))
  rw [spreadOps, runOps_append, runOps_append, runOps_append, ← e₁, ← e₂, ← e₃, ← e₄]
  -- the values on the first wires and on the first copy before the last row
  have hf (i : ℕ) (hi : i < q + 1) : s₃ i = x.getD i false := by
    rw [h₃, if_neg (by omega), h₂, if_neg (by omega), h₁, if_neg (by omega), h₀]
  have hc (i : ℕ) (hi : i < q + 1) : s₃ (q + 1 + i) = x.getD i false := by
    rw [h₃, if_neg (by omega), h₂, if_neg (by omega), h₁, Nat.add_sub_cancel_left]
    split_ifs with hk
    · rw [h₀' _ (by omega), h₀, Bool.false_xor]
    · rw [h₀' _ (by omega), List.getD_eq_default _ _ (by omega)]
  refine ⟨fun i hi => ?_, fun t ht i hi => ?_⟩
  · rw [h₄, hf i hi, hc i hi]
    split_ifs with hk
    · exact Bool.xor_self _
    · exact List.getD_eq_default _ _ (by omega)
  · rw [h₄, if_neg (by omega)]
    interval_cases t
    · rw [Nat.zero_mul, Nat.add_zero, hc i hi]
    · rw [Nat.one_mul, h₃, if_neg (by omega), h₂]
      split_ifs with hk
      · rw [Nat.add_sub_cancel_left, h₁, if_neg (by omega), h₀' _ (by omega), h₁,
          if_neg (by omega), h₀, Bool.false_xor]
      · rw [h₁, if_neg (by omega), h₀' _ (by omega), List.getD_eq_default _ _ (by omega)]
    · rw [h₃]
      split_ifs with hk
      · rw [Nat.add_sub_cancel_left, h₂, if_neg (by omega), h₁, if_neg (by omega),
          h₀' _ (by omega), h₂, if_neg (by omega), h₁, if_neg (by omega), h₀, Bool.false_xor]
      · rw [h₂, if_neg (by omega), h₁, if_neg (by omega), h₀' _ (by omega),
          List.getD_eq_default _ _ (by omega)]

/-- The value that the program of the majorities leaves on one of the first `m` wires. -/
theorem runOps_majorityOps {q m j : ℕ} (hm : m ≤ q + 1) (hj : j < m) (s : ℕ → Bool) :
    runOps (majorityOps q m) s j = xor (s j)
      (majority (s (q + 1 + j)) (s (q + 1 + (q + 1) + j)) (s (q + 1 + 2 * (q + 1) + j))) := by
  have h := (runOps_rowOps (dst := fun j => j) (terms := fun j =>
    [[q + 1 + j, q + 1 + (q + 1) + j], [q + 1 + (q + 1) + j, q + 1 + 2 * (q + 1) + j],
      [q + 1 + j, q + 1 + 2 * (q + 1) + j]]) (m := m) (fun i _ j _ h => h)
    (fun i hi ctl hc a ha j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;> omega) s).1 j hj
  rw [majorityOps, h]
  simp [termsVal_cons, termsVal_nil, majority]

/-- The controlled negations of the program that writes a word on the three copies. -/
theorem forall_mem_spreadOps {q k n : ℕ} (hk : k ≤ q + 1) (hn : 4 * (q + 1) ≤ n) :
    ∀ op ∈ spreadOps q k, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n := by
  intro op hop
  simp only [spreadOps, List.mem_append] at hop
  rcases hop with hop | hop | hop | hop <;>
    exact forall_mem_rowOps (fun j hj => by omega) (by simp; omega) op hop

/-- The controlled negations of the program of the majorities. -/
theorem forall_mem_majorityOps {q m n : ℕ} (hm : m ≤ q + 1) (hn : 4 * (q + 1) ≤ n) :
    ∀ op ∈ majorityOps q m, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n :=
  forall_mem_rowOps (fun j hj => by omega) (by simp; omega)

section Circuit

variable {ι : Type*} (C : ι → Gate) (idx : ℕ → ι)

/-- The majority circuit of a wire circuit `c` on `q + 1` qubits, for inputs of length `k` and
answers of length `m`: the input is written on three copies of the register, `c` is run on each of
them, and the majorities of the answers are written on the first wires. -/
def majoritySteps (q k m : ℕ) (c : List (ι × List ℕ)) : List (ι × List ℕ) :=
  ((spreadOps q k).map fun op => (idx op.length, op)) ++
    (copySteps (q + 1) q 0 c ++ (copySteps (q + 1) q 1 c ++ (copySteps (q + 1) q 2 c ++
      (majorityOps q m).map fun op => (idx op.length, op))))

/-- **The majority circuit.** If a circuit gives an answer in `S` with probability `p`, where `S`
contains with any two answers the majorities of their letters and those of any third one, then its
majority circuit gives an answer in `S` with probability at least `3 p ^ 2 - 2 p ^ 3`. -/
theorem le_measureProb_majoritySteps (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k)
    {n q m : ℕ} (hn : 4 * (q + 1) ≤ n) (hm : m ≤ q + 1) (c : List (ι × List ℕ))
    (hc : ∀ x ∈ c, IsValid (C x.1).1 (q + 1) x.2)
    (hU : wireCircuitMatrix C (q + 1) c ∈ Matrix.unitaryGroup (Fin (q + 1) → Bool) ℂ)
    (x : List Bool) (hx : x.length ≤ q + 1) (S : Set (List Bool))
    (hS : ∀ u v w : Fin (q + 1) → Bool, (List.ofFn u).take m ∈ S → (List.ofFn v).take m ∈ S →
      (List.ofFn fun i => majority (u i) (v i) (w i)).take m ∈ S) {p : ℝ}
    (hp : measureProb (wireCircuitMatrix C (q + 1) c) (fun i => x.getD i false)
      {y | (List.ofFn y).take m ∈ S} = p) :
    3 * p ^ 2 - 2 * p ^ 3 ≤ measureProb
      (wireCircuitMatrix C n (majoritySteps idx q x.length m c)) (fun i => x.getD i false)
        {y | (List.ofFn y).take m ∈ S} := by
  classical
  have h : q + 1 + 3 * (q + 1) ≤ n := by omega
  have hext : extend (fun i : Fin n => x.getD i false) = loadWord 0 x := by
    funext j
    rw [← Nat.zero_add j, loadWord_add, Nat.zero_add]
    rcases lt_or_ge j n with hj | hj
    · rw [extend_of_lt _ hj]
    · rw [extend_of_le _ hj, List.getD_eq_default _ _ (by omega)]
  obtain ⟨s, hs⟩ : ∃ s, s = opsFun n (spreadOps q x.length) fun i => x.getD i false := ⟨_, rfl⟩
  obtain ⟨hs₁, hs₂⟩ := runOps_spreadOps x hx
  have hs₁' (i : Fin n) (hi : (i : ℕ) < q + 1) : s i = false := by
    rw [hs, opsFun, hext, hs₁ i hi]
  have hs₂' (t : Fin 3) :
      (fun j => s (copyWire h t j)) = fun j : Fin (q + 1) => x.getD j false := by
    funext j
    rw [hs, opsFun, hext, copyWire_val, hs₂ t t.2 j j.2]
  -- the state before the program of the majorities
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (wireCircuitMatrix C (q + 1) c).mulVec
    (Pi.single (fun j : Fin (q + 1) => x.getD j false) 1) := ⟨_, rfl⟩
  have hcopy (t : Fin 3) (φ : Fin 3 → (Fin (q + 1) → Bool) → ℂ) :
      (wireCircuitMatrix C n (copySteps (q + 1) q t c)).mulVec (prodState (copyWire h) s φ) =
        prodState (copyWire h) s
          (Function.update φ t ((wireCircuitMatrix C (q + 1) c).mulVec (φ t))) :=
    wireCircuitMatrix_copySteps_mulVec_prodState C h s t c hc φ
  have hstate : (wireCircuitMatrix C n (majoritySteps idx q x.length m c)).mulVec
      (Pi.single (fun i : Fin n => x.getD i false) 1) =
      (wireCircuitMatrix C n ((majorityOps q m).map fun op => (idx op.length, op))).mulVec
        (prodState (copyWire h) s fun _ => ψ) := by
    have h₀ := hcopy 0
    have h₁ := hcopy 1
    have h₂ := hcopy 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h₀ h₁ h₂
    rw [majoritySteps, wireCircuitMatrix_append, wireCircuitMatrix_append,
      wireCircuitMatrix_append, wireCircuitMatrix_append, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      wireCircuitMatrix_ops_mulVec_single C idx hidx _ (forall_mem_spreadOps hx hn), ← hs,
      single_eq_prodState (copyWire h) s, h₀, h₁, h₂]
    congr 2
    funext t
    fin_cases t <;> simp [hs₂', hψ]
  -- the outcomes of the three copies are independent
  have hcol (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y x : Fin n → Bool) :
      U y x = U.mulVec (Pi.single x 1) y := by
    rw [Matrix.mulVec_single_one]
    rfl
  obtain ⟨A, hA⟩ : ∃ A, A = {y : Fin n → Bool | (List.ofFn y).take m ∈ S} := ⟨_, rfl⟩
  have hprob : measureProb (wireCircuitMatrix C n (majoritySteps idx q x.length m c))
      (fun i => x.getD i false) A = ∑ z : Fin 3 → Fin (q + 1) → Bool,
        (∏ t, Complex.normSq (ψ (z t))) *
          (opsFun n (majorityOps q m) ⁻¹' A).indicator 1 (assemble (copyWire h) s z) := by
    rw [← sum_normSq_prodState_mul_assemble (copyWire h) (copyWire_inj h) s (fun _ => ψ)]
    unfold measureProb
    simp only [hcol, hstate]
    rw [sum_indicator_normSq_ops_mulVec C idx hidx _ (forall_mem_majorityOps hm hn)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ opsFun n (majorityOps q m) ⁻¹' A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  have hψ₁ (u : Fin (q + 1) → Bool) : ψ u =
      wireCircuitMatrix C (q + 1) c u fun i => x.getD i false := by
    rw [hψ, Matrix.mulVec_single_one]
    rfl
  have hsum : ∑ u, Complex.normSq (ψ u) = 1 := by
    simp only [hψ₁]
    simpa [measureProb] using measureProb_univ_eq_one hU fun i => x.getD i false
  have hp' : ∑ u, {u : Fin (q + 1) → Bool | (List.ofFn u).take m ∈ S}.indicator
      (fun u => Complex.normSq (ψ u)) u = p := by
    rw [← hp]
    simp only [hψ₁]
    rfl
  rw [← hA, hprob, ← hp']
  refine le_sum_prod_mul_of_two_mem (fun u => Complex.normSq_nonneg _) hsum _
    (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) _) fun z i j hij hi hj => ?_
  have hmaj : (List.ofFn fun i => majority (z 0 i) (z 1 i) (z 2 i)).take m ∈ S := by
    have hdec : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ f : Fin 3 → Bool,
        majority (f 0) (f 1) (f 2) = majority (f i) (f j) (f k) := by decide
    obtain ⟨k, hk⟩ := hdec i j hij
    have e : (fun i => majority (z 0 i) (z 1 i) (z 2 i)) =
        fun l => majority (z i l) (z j l) (z k l) := funext fun l => hk fun t => z t l
    rw [e]
    exact hS _ _ _ hi hj
  have hmem : assemble (copyWire h) s z ∈ opsFun n (majorityOps q m) ⁻¹' A := by
    rw [Set.mem_preimage, hA]
    change (List.ofFn _).take m ∈ S
    convert hmaj using 1
    refine List.ext_getElem (by simp; omega) fun l h₁ h₂ => ?_
    have hl : l < m := by
      rw [List.length_take] at h₁
      omega
    have hcl : assemble (copyWire h) s z ⟨l, by omega⟩ = false := by
      rw [assemble_of_isClassical _ _ _ (isClassical_copyWire h (Or.inl (by simp; omega))), hs₁']
      simp
      omega
    have hcp (t : Fin 3) (a : ℕ) (ha : a = q + 1 + t * (q + 1) + l) :
        extend (assemble (copyWire h) s z) a = z t ⟨l, by omega⟩ := by
      have hlt : a < n := by
        have := t.2
        interval_cases hv : (t : ℕ) <;> omega
      rw [extend_of_lt _ hlt, ← assemble_apply (copyWire h) (copyWire_inj h) s z t ⟨l, by omega⟩]
      exact congrArg _ (Fin.ext ha)
    rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn, opsFun,
      runOps_majorityOps hm hl, extend_of_lt _ (by omega), hcl, Bool.false_xor,
      hcp 0 _ (by simp), hcp 1 _ (by simp), hcp 2 _ (by simp)]
  rw [Set.indicator_of_mem hmem]
  exact le_rfl

end Circuit

end Quantum.Wire

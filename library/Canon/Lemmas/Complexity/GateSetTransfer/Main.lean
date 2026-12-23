import Canon.Lemmas.Complexity.GateSetTransfer.Substitute
import Canon.Lemmas.Complexity.PolyTime.RawCircuit

/-!
# Transfer of a uniform family of circuits to another gate set

A uniform family of circuits over a family `H` of gates is turned into a uniform family over a
family `G` when every gate of `H` is compiled over `G`: approximated within `1 / m` by a circuit
over `G` that is computed in polynomial time from `m` in unary. Each step of the circuit for the
inputs of length `n` is replaced by the compiled circuit of its gate, at a precision that is a
constant times the number of steps, so that the probabilities of the outcomes move by less than
any given constant.

* `Complexity.GateSetTransfer.substStepsUnary`, `Complexity.GateSetTransfer.map_substSteps`,
  `Complexity.GateSetTransfer.polyTime_substStepsUnary`: the substitution on circuits whose
  steps carry their positions in unary is computed in polynomial time.
* `Complexity.InBQP.SolvedWith.of_compile`: a search problem solved with probability at least
  `θ'` over `H` is solved with every probability `θ < θ'` over `G`.
-/

namespace Complexity.GateSetTransfer

open Quantum PCode

variable {K K' : ℕ} (G : Fin K → Gate) (H : Fin K' → Gate)

/-- The substitution of circuits for gates, on circuits whose steps carry their positions in
unary: `W i` is the circuit of the gate `H i`, the register has `N.length` qubits. -/
def substStepsUnary (W : Fin K' → List (Fin K × List Unit)) (N : List Unit)
    (D : List (Fin K' × List Unit)) : List (Fin K × List Unit) :=
  D.flatMap fun s =>
    if s.2.length + (H s.1).1 ≤ N.length then
      ((W s.1).filter fun t => decide (t.2.length + (G t.1).1 ≤ (H s.1).1)).map
        fun t => (t.1, t.2 ++ s.2)
    else []

/-- The substitution on steps with positions in unary is the substitution. -/
theorem map_substSteps (sub : Fin K' → List (Fin K × ℕ)) (n : ℕ) (c : List (Fin K' × ℕ)) :
    (substSteps G H sub n c).map (fun s => (s.1, List.replicate s.2 ())) =
      substStepsUnary G H (fun i => (sub i).map fun s => (s.1, List.replicate s.2 ()))
        (List.replicate n ()) (c.map fun s => (s.1, List.replicate s.2 ())) := by
  unfold substSteps substStepsUnary
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun s _ => ?_
  simp only [substStep, List.length_replicate]
  split_ifs with h
  · simp only [shiftSteps, fitSteps, List.map_map, List.filter_map]
    have e : ((fun t : Fin K × List Unit => decide (t.2.length + (G t.1).1 ≤ (H s.1).1)) ∘
        fun s : Fin K × ℕ => (s.1, List.replicate s.2 ())) =
        fun t : Fin K × ℕ => decide (t.2 + (G t.1).1 ≤ (H s.1).1) := by
      funext t
      simp
    rw [e]
    refine List.map_congr_left fun t _ => ?_
    change (t.1, List.replicate (t.2 + s.2) ()) = (t.1, List.replicate t.2 () ++ _)
    rw [List.replicate_add]
  · rfl

variable {γ : Type} [PCode γ]

/-- The substitution on steps with positions in unary is computed in polynomial time from the
circuits of the gates, the size of the register and the circuit. -/
theorem polyTime_substStepsUnary {W : Fin K' → γ → List (Fin K × List Unit)}
    {N : γ → List Unit} {D : γ → List (Fin K' × List Unit)} (hW : ∀ i, PolyTime (W i))
    (hN : PolyTime N) (hD : PolyTime D) :
    PolyTime fun c => substStepsUnary G H (fun i => W i c) (N c) (D c) := by
  unfold substStepsUnary
  refine PolyTime.flatMap (g := fun c s =>
    if s.2.length + (H s.1).1 ≤ (N c).length then
      ((W s.1 c).filter fun t => decide (t.2.length + (G t.1).1 ≤ (H s.1).1)).map
        fun t => (t.1, t.2 ++ s.2)
    else []) ?_ hD
  have hH : PolyTime fun p : γ × Fin K' × List Unit => (H p.2.1).1 :=
    (PolyTime.of_fin fun i => (H i).1).comp (PolyTime.fst PolyTime.snd')
  have hG : PolyTime fun x : (γ × Fin K' × List Unit) × Fin K × List Unit => (G x.2.1).1 :=
    (PolyTime.of_fin fun i => (G i).1).comp (PolyTime.fst PolyTime.snd')
  refine PolyTime.ite (p := fun p : γ × Fin K' × List Unit =>
    p.2.2.length + (H p.2.1).1 ≤ (N p.1).length) ?_ ?_ (polyTime_const _)
  · fun_prop
  · refine PolyTime.finCases (ι := Fin K') (fun b => b) (fun _ => rfl)
      (c := fun p : γ × Fin K' × List Unit => p.2.1)
      (f := fun i p => ((W i p.1).filter fun t => decide (t.2.length + (G t.1).1 ≤ (H i).1)).map
        fun t => (t.1, t.2 ++ p.2.2)) (by fun_prop) fun i => ?_
    have hWi : PolyTime fun p : γ × Fin K' × List Unit => W i p.1 := (hW i).comp PolyTime.fst'
    fun_prop

end Complexity.GateSetTransfer

namespace Complexity

open Quantum PCode GateSetTransfer

/-- **Transfer between gate sets, from compiled gates.** Let `G` and `H` be finite families of
gates such that every gate `H i` is approximated, within `1 / m` in the Frobenius distance, by a
circuit over `G` on the qubits of `H i` that is computed in polynomial time from `m` in unary.
Then a search problem that is solved with probability at least `θ'` by a uniform family of
circuits over `H` is solved with every smaller probability `θ` by a uniform family of circuits
over `G`, with the same numbers of work qubits and of garbage bits. -/
theorem InBQP.SolvedWith.of_compile {K K' : ℕ} (G : Fin K → Gate) (H : Fin K' → Gate)
    (hcomp : ∀ i, ∃ comp : ℕ → List (Fin K × ℕ),
      PolyTime (fun l : List Unit =>
        (comp l.length).map fun s => (s.1, List.replicate s.2 ())) ∧
      ∀ m : ℕ, 1 ≤ m → ∑ a, ∑ b, Complex.normSq
        ((circuitMatrix G (H i).1 (comp m) - (H i).2.1) a b) ≤ 1 / (m : ℝ) ^ 2)
    {θ θ' : ℝ} (hθ : θ < θ') {R : List Bool → List Bool → Prop}
    (h : InBQP.SolvedWith H θ' R) : InBQP.SolvedWith G θ R := by
  obtain ⟨a, g, δ, hg, hδ, hprob⟩ := h
  choose comp hcompPT hcomp using hcomp
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 2 / (θ' - θ) ≤ C := exists_nat_ge _
  have hθ0 : 0 < θ' - θ := sub_pos.2 hθ
  have hC0 : 0 < (C : ℝ) := lt_of_lt_of_le (by positivity) hC
  have hC1 : 1 ≤ C := Nat.one_le_iff_ne_zero.2 fun h0 => by
    rw [h0, Nat.cast_zero] at hC0
    exact lt_irrefl _ hC0
  refine ⟨a, g, fun n => substSteps G H (fun i => comp i (C * ((δ n).length + 1)))
    (n + a.eval n) (δ n), hg, inFP_circuitCode_of_polyTime ?_, fun x => ?_⟩
  · have hD := polyTime_circuit_of_inFP hδ
    have hm : PolyTime fun l : List Unit =>
        List.replicate (C * ((δ l.length).length + 1)) () := by
      have h1 : PolyTime fun l : List Unit => List.replicate ((δ l.length).length + 1) () :=
        ((polyTime_const ()).cons hD.length).congr fun l => by
          rw [List.length_map]
          rfl
      exact (polyTime_const (List.replicate C ())).unaryMul h1
    have hW : ∀ i, PolyTime fun l : List Unit =>
        (comp i (C * ((δ l.length).length + 1))).map fun s => (s.1, List.replicate s.2 ()) :=
      fun i => ((hcompPT i).comp hm).congr fun l => by rw [List.length_replicate]
    have hN : PolyTime fun l : List Unit => List.replicate (l.length + a.eval l.length) () :=
      (polyTime_unary_eval (Polynomial.X + a)).congr fun l => by
        rw [Polynomial.eval_add, Polynomial.eval_X]
    exact (polyTime_substStepsUnary G H hW hN hD).congr fun l =>
      (map_substSteps G H _ _ _).symm
  · have hm1 : 1 ≤ C * ((δ x.length).length + 1) := Nat.mul_pos hC1 (Nat.succ_pos _)
    have hm0 : 0 < ((C * ((δ x.length).length + 1) : ℕ) : ℝ) := Nat.cast_pos.2 hm1
    have hsub : ∀ i, Real.sqrt (∑ a, ∑ b, Complex.normSq
        ((circuitMatrix G (H i).1 (comp i (C * ((δ x.length).length + 1))) - (H i).2.1) a b)) ≤
        1 / ((C * ((δ x.length).length + 1) : ℕ) : ℝ) := fun i => by
      refine (Real.sqrt_le_sqrt (hcomp i _ hm1)).trans (le_of_eq ?_)
      rw [one_div, one_div, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hm0.le)]
    have h1 := abs_measureProb_substSteps_sub_le hsub (x.length + a.eval x.length) (δ x.length)
      (fun i => x.getD i false)
      {y | R x ((List.ofFn y).take (x.length + a.eval x.length - g.eval x.length))}
    have h2 := hprob x
    have h3 : 2 * (((δ x.length).length : ℝ) *
        (1 / ((C * ((δ x.length).length + 1) : ℕ) : ℝ))) ≤ θ' - θ := by
      have hT : (0 : ℝ) ≤ ((δ x.length).length : ℝ) := Nat.cast_nonneg _
      have e : 2 * (((δ x.length).length : ℝ) *
          (1 / ((C * ((δ x.length).length + 1) : ℕ) : ℝ))) =
          2 / C * (((δ x.length).length : ℝ) / ((δ x.length).length + 1)) := by
        push_cast
        field_simp
      rw [e]
      have h4 : ((δ x.length).length : ℝ) / ((δ x.length).length + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      have h5 : 2 / (C : ℝ) ≤ θ' - θ := by
        rw [div_le_iff₀ hC0]
        rw [div_le_iff₀ hθ0] at hC
        linarith
      calc 2 / (C : ℝ) * (((δ x.length).length : ℝ) / ((δ x.length).length + 1))
          ≤ 2 / (C : ℝ) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ θ' - θ := by rw [mul_one]; exact h5
    have h6 := (abs_le.1 h1).1
    linarith

end Complexity

import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit
import Canon.Lemmas.Complexity.UniversalBQP.Independence

/-!
# Promise problems in BQP

A promise problem is in BQP when a uniform family of quantum circuits accepts its yes-instances with
probability at least `2/3` and its no-instances with probability at most `1/3`. Over universal gate
sets with efficiently computable entries neither the gate set nor the two thresholds matter.

## Main results

* `Complexity.inPromiseBQP_iff_acceptance`: the definition by probabilities of acceptance.
* `Complexity.inPromiseBQP_iff_of_half_lt`: the gate set and the threshold.
* `Complexity.inPromiseBQP_iff_inBQP`: promise problems as search problems.
-/

namespace Complexity

open Quantum Quantum.Register

variable {K N : ℕ} {H : Fin K → Gate} {G : Fin N → Gate} {Y No : Set (List Bool)}

/-- A measured word that starts with one letter. -/
theorem eq_of_take_ofFn_eq_singleton {k m : ℕ} {v : Fin (k + 1) → Bool} {b : Bool}
    (h : (List.ofFn v).take m = [b]) : v 0 = b := by
  cases m with
  | zero => simp at h
  | succ m =>
    rw [List.ofFn_succ, List.take_succ_cons] at h
    exact (List.cons.inj h).1

/-- **Promise problems in BQP** (`Complexity.InPromiseBQP`) are those with a uniform family of
quantum circuits, on the qubits of the input and further ones at `0`, that accepts the yes-instances
with probability at least `2/3` and the no-instances with probability at most `1/3`. An input is
accepted when the first qubit is measured to be `1`. -/
theorem inPromiseBQP_iff_acceptance :
    InPromiseBQP G Y No ↔ ∃ (a : Polynomial ℕ) (δ : ℕ → List (Fin N × ℕ)) (p : List Bool → ℝ),
      InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ ∧
        (∀ x, p x = measureProb (circuitMatrix G (x.length + a.eval x.length + 1) (δ x.length))
          (fun i => x.getD i false) {y | y 0 = true}) ∧
        (∀ x ∈ Y, 2 / 3 ≤ p x) ∧ ∀ x ∈ No, p x ≤ 1 / 3 := by
  have hset {k : ℕ} : {y : Fin (k + 1) → Bool | y 0 = true} = {y | y 0 = false}ᶜ := by
    ext y
    simp
  constructor
  · rintro ⟨a, g, δ, hg, hδ, h⟩
    have key (x : List Bool) (b : Bool) {A : Set (Fin (x.length + a.eval x.length) → Bool)}
        (hA : ∀ u ∈ A, (List.ofFn u).take (x.length + a.eval x.length - g.eval x.length) = [b]) :
        measureProb (circuitMatrix G (x.length + a.eval x.length) (δ x.length))
            (fun i => x.getD i false) A ≤
          measureProb (circuitMatrix G (x.length + a.eval x.length + 1)
            ((δ x.length).filter fun s => decide (s.2 + (G s.1).1 ≤ x.length + a.eval x.length)))
              (fun i => x.getD i false) {y | y 0 = b} := by
      have hW : 0 + (x.length + a.eval x.length) ≤ x.length + a.eval x.length + 1 := by omega
      have h1 := circuitMatrix_eq_place_of_fits G hW
        ((δ x.length).filter fun s => decide (s.2 + (G s.1).1 ≤ x.length + a.eval x.length))
        fun s hs => by simpa using (List.mem_filter.1 hs).2
      rw [h1, measureProb_place_zero, circuitMatrix_filter_fits]
      refine (CircuitAcceptance.measureProb_mono _ _ fun u hu => ?_).trans_eq
        (congrArg (measureProb _ · _) (funext fun i => by simp [window]))
      exact eq_of_take_ofFn_eq_singleton
        ((take_ofFn_splice hW _ u (Nat.sub_le _ _)).trans (hA u hu))
    refine ⟨a, _, _, inFP_filter_fits G _ (natCast_eval_eq a) hδ, fun x => rfl, fun x hx => ?_,
      fun x hx => ?_⟩
    · have h1 := (h x).trans (key x true fun u hu => hu.1 hx)
      linarith
    · have h1 := (h x).trans (key x false fun u hu => hu.2 hx)
      rw [hset, CircuitAcceptance.measureProb_compl
        (CircuitAcceptance.circuitMatrix_mem_unitaryGroup G _)]
      linarith
  · rintro ⟨a, δ, p, hδ, hp, hY, hNo⟩
    refine ⟨a + 1, Polynomial.X + a, δ, fun n => by simp, hδ, fun x => ?_⟩
    have hW : x.length + (a + 1).eval x.length = x.length + a.eval x.length + 1 := by
      simp [add_assoc]
    have hm : x.length + a.eval x.length + 1 - (Polynomial.X + a).eval x.length = 1 := by
      simp
    rw [hW, hm]
    have hU := CircuitAcceptance.circuitMatrix_mem_unitaryGroup G
      (n := x.length + a.eval x.length + 1) (δ x.length)
    refine (?_ : _ ≤ measureProb _ _ {y | (x ∈ Y → y 0 = true) ∧ (x ∈ No → y 0 = false)}).trans_eq
      (congrArg _ (by ext y; simp [List.ofFn_succ]))
    by_cases hx : x ∈ Y
    · have h1 := hY x hx
      have hn : x ∉ No := fun hn => by linarith [hNo x hn]
      simp only [hx, hn, forall_const, IsEmpty.forall_iff, and_true, ← hp]
      linarith
    by_cases hn : x ∈ No
    · have h1 := hNo x hn
      rw [hp, hset, CircuitAcceptance.measureProb_compl hU] at h1
      simp only [hx, hn, forall_const, IsEmpty.forall_iff, true_and]
      linarith
    · simp only [hx, hn, IsEmpty.forall_iff, true_and, Set.ofPred_true,
        CircuitAcceptance.measureProb_univ hU]
      norm_num

/-- **The gate set and the threshold.** A promise problem is in BQP (`Complexity.InPromiseBQP`) over
one universal gate set with efficiently computable entries if and only if it is decided over any
other one with probability at least `θ`, for any number `θ` with `1/2 < θ < 1` in place of
`2/3`. -/
theorem inPromiseBQP_iff_of_half_lt (hH : IsUniversalGateSet H)
    (hHc : ∀ i a b, IsEfficientlyComputable ((H i).2.1 a b)) (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) {θ : ℝ} (hθ : 1 / 2 < θ)
    (hθ' : θ < 1) : InPromiseBQP H Y No ↔
      InBQP.SolvedWith G θ fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) := by
  have h (x : List Bool) : (∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false])) ∨
      ∃ z, z.length = 1 ∧ ∀ y, (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) → y = z := by
    by_cases hY : x ∈ Y
    · exact .inr ⟨[true], rfl, fun y hy => hy.1 hY⟩
    by_cases hNo : x ∈ No
    · exact .inr ⟨[false], rfl, fun y hy => hy.2 hNo⟩
    · exact .inl fun y => ⟨fun h => (hY h).elim, fun h => (hNo h).elim⟩
  exact ⟨.of_half_lt (m := fun _ => 1) hG hGc hHc 1 (by simp) h (by norm_num) hθ',
    .of_half_lt (m := fun _ => 1) hH hHc hGc 1 (by simp) h hθ (by norm_num)⟩

/-- **Promise problems as search problems.** Over a universal gate set with efficiently computable
entries a promise problem is in BQP (`Complexity.InPromiseBQP`) if and only if the search problem of
answering `true` on its yes-instances and `false` on its no-instances is (`Complexity.InBQP`). -/
theorem inPromiseBQP_iff_inBQP (hG : IsUniversalGateSet G)
    (hGc : ∀ i a b, IsEfficientlyComputable ((G i).2.1 a b)) :
    InPromiseBQP G Y No ↔ InBQP G fun x y => (x ∈ Y → y = [true]) ∧ (x ∈ No → y = [false]) := by
  refine (inPromiseBQP_iff_of_half_lt hG hGc hG hGc (θ := 1 - 1 / 4) (by norm_num)
    (by norm_num)).trans ⟨InBQP.SolvedWith.inBQP, fun h => h.solvedWith (k := fun _ => 1) 1 (by simp)
      fun x => ?_⟩
  by_cases hY : x ∈ Y
  · exact .inr fun y hy => congrArg List.length (hy.1 hY)
  by_cases hNo : x ∈ No
  · exact .inr fun y hy => congrArg List.length (hy.2 hNo)
  · exact .inl fun y => ⟨fun h => (hY h).elim, fun h => (hNo h).elim⟩

end Complexity

import Canon.Lemmas.Complexity.GateSetTransfer.Universal
import Canon.Lemmas.Complexity.UniversalBQP.SpecialGates
import Canon.Lemmas.Quantum.Wire.Uniform

/-!
# Uniform families of wire circuits and BQP

In a wire circuit (`Quantum.wireCircuitMatrix`) each gate acts on a list of wires, in any order and
anywhere in the register. A problem that is solved by wire circuits over a finite gate set `H`,
written in polynomial time, is solved by uniform circuits over every universal gate set whose gates
have efficiently computable entries, with a probability as close as one likes.

## Main results

* `Complexity.InBQP.SolvedWith.of_wireCircuit`: such a problem is solved by uniform circuits over
  the gates of determinant one `Quantum.Wire.specialGates H`.
* `Complexity.InBQP.SolvedWith.of_wireCircuit_of_universal`: the result for universal gate sets.
-/

namespace Quantum

/-- Adding a gate in front of a gate set does not change the wire circuits over it. -/
theorem wireCircuitMatrix_cons_map_succ {K : ℕ} (g : Gate) (H : Fin K → Gate) (n : ℕ)
    (c : List (Fin K × List ℕ)) :
    wireCircuitMatrix (Fin.cons g H : Fin (K + 1) → Gate) n (c.map fun s => (s.1.succ, s.2)) =
      wireCircuitMatrix H n c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    rw [List.map_cons, wireCircuitMatrix_cons, wireCircuitMatrix_cons, ih]
    rfl

end Quantum

namespace Complexity

open Quantum Quantum.Wire CircuitAcceptance

variable {K : ℕ} {H : Fin K → Gate} {c : ℕ → List (Fin K × List ℕ)} {w : ℕ → ℕ} {θ : ℝ}
  {R : List Bool → List Bool → Prop}

/-- A number computed in unary in polynomial time is bounded by a polynomial. -/
theorem PolyTime.exists_le_eval_of_unary
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ()) :
    ∃ q : Polynomial ℕ, ∀ n, w n ≤ q.eval n := by
  obtain ⟨q, hq⟩ := hw.size_le
  refine ⟨q, fun n => ?_⟩
  have := hq (List.replicate n ())
  rwa [size_replicate_unit, size_replicate_unit, List.length_replicate] at this

/-- Let `c n` be wire circuits over a finite gate set `H` on the first `w n ≥ n` wires, both written
in polynomial time from `n` in unary. If on every register with these wires the circuit `c n`
answers the inputs of length `n` with probability at least `θ`, the answer being read off the first
`m n` wires, then the problem is solved with probability at least `θ` by a uniform family of
circuits over the gates `specialGates H` of determinant one. -/
theorem InBQP.SolvedWith.of_wireCircuit
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ())
    (hc : PolyTime fun l : List Unit => c l.length) (hnw : ∀ n, n ≤ w n)
    (hv : ∀ n, ∀ s ∈ c n, IsValid (H s.1).1 (w n) s.2) (m : Polynomial ℕ)
    (h : ∀ (x : List Bool) (n : ℕ), w x.length ≤ n → m.eval x.length ≤ n →
      θ ≤ measureProb (wireCircuitMatrix H n (c x.length)) (fun i => x.getD i false)
        {y | R x ((List.ofFn y).take (m.eval x.length))}) :
    InBQP.SolvedWith (specialGates H) θ R := by
  obtain ⟨q, hwq⟩ := hw.exists_le_eval_of_unary
  obtain ⟨k, hk⟩ : ∃ k, ∀ i, (H i).1 ≤ k :=
    ⟨Finset.univ.sup fun i => (H i).1, fun i => Finset.le_sup (f := fun i => (H i).1) (by simp)⟩
  have hB : PolyTime fun l : List Unit => List.replicate (w l.length + 1) () :=
    PolyTime.cons (polyTime_const ()) hw
  have hstep : PolyTime fun p : List Unit × Fin K × List ℕ =>
      (p.2.1.succ, w p.1.length :: p.2.2) := by
    have h₁ : PolyTime fun i : Fin K => i.succ := PolyTime.of_finite _
    exact (h₁.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk
      (((PolyTime.of_unary hw).comp PolyTime.fst').cons (PolyTime.snd'.comp PolyTime.snd'))
  have hc' : PolyTime fun l : List Unit => ((c l.length).map fun s => (s.1.succ, s.2)).map
      fun s => (s.1, w l.length :: s.2) :=
    (PolyTime.map (g := fun (l : List Unit) (s : Fin K × List ℕ) =>
      (s.1.succ, w l.length :: s.2)) hstep hc).congr fun l => by rw [List.map_map]; rfl
  refine ⟨q + m + Polynomial.C (k + 4), Polynomial.X + q + Polynomial.C (k + 4),
    fun n => route 0 (w n + 1) (((c n).map fun s => (s.1.succ, s.2)).map fun s =>
      (s.1, w n :: s.2)), fun n => ?_,
    inFP_circuitCode_route (k := k + 1) 0 hB hc' fun n s hs => ?_, fun x => ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [List.map_map, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have h₁ := (hv n t ht).1
    have h₂ := hk t.1
    simp only [Function.comp_apply, List.length_cons]
    omega
  · have hn : x.length + (q + m + Polynomial.C (k + 4)).eval x.length =
        x.length + q.eval x.length + m.eval x.length + (k + 4) := by
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      omega
    have hm : x.length + (q + m + Polynomial.C (k + 4)).eval x.length -
        (Polynomial.X + q + Polynomial.C (k + 4)).eval x.length = m.eval x.length := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    have hwx := hwq x.length
    have hnx := hnw x.length
    rw [hm]
    generalize x.length + (q + m + Polynomial.C (k + 4)).eval x.length = n at hn ⊢
    refine (h x n (by omega) (by omega)).trans_eq ?_
    rw [measureProb_route_idle (specialGates H) (Fin.cons swapGate H) 0
      (fun p hp => stepMatrix_specialGates_zero H hp) (show w x.length < n by omega)
      (Nat.lt_succ_self _) _ ?_ _ ?_, wireCircuitMatrix_cons_map_succ]
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      obtain ⟨h₁, h₂, h₃⟩ := hv _ t ht
      have h₄ : (H t.1).1 ≤ k := hk t.1
      refine ⟨rfl, ⟨h₁, h₂, fun a ha => (h₃ a ha).trans (by omega)⟩, h₃, ?_⟩
      change w x.length + 1 + (H t.1).1 + 2 ≤ n
      omega
    · exact List.getD_eq_default _ _ hnx

/-- **Wire circuits and universal gate sets.** Let `G` be a universal gate set whose gates have
efficiently computable entries, and let `H` be a finite gate set whose gates have entries
approximated in polynomial time. A problem that wire circuits over `H`, written in polynomial time,
answer with probability at least `θ'` is solved with every probability `θ < θ'` by a uniform family
of circuits over `G`. -/
theorem InBQP.SolvedWith.of_wireCircuit_of_universal {N : ℕ} {G : Fin N → Gate}
    (hG : IsUniversalGateSet G) (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    (hH : ∀ i a b, UnitaryApprox.IsApproxComputable ((H i).2.1 a b))
    (hw : PolyTime fun l : List Unit => List.replicate (w l.length) ())
    (hc : PolyTime fun l : List Unit => c l.length) (hnw : ∀ n, n ≤ w n)
    (hv : ∀ n, ∀ s ∈ c n, IsValid (H s.1).1 (w n) s.2) (m : Polynomial ℕ) {θ' : ℝ} (hθ : θ < θ')
    (h : ∀ (x : List Bool) (n : ℕ), w x.length ≤ n → m.eval x.length ≤ n →
      θ' ≤ measureProb (wireCircuitMatrix H n (c x.length)) (fun i => x.getD i false)
        {y | R x ((List.ofFn y).take (m.eval x.length))}) :
    InBQP.SolvedWith G θ R :=
  InBQP.SolvedWith.of_universal hG hGc (specialGates_mem_specialUnitaryGroup H)
    (isApproxComputable_specialGates hH) hθ (.of_wireCircuit hw hc hnw hv m h)

end Complexity

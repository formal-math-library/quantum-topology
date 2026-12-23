import Canon.Lemmas.Complexity.NaturalValued
import Canon.Lemmas.Complexity.UniversalBQP.FunctionProgram
import Canon.Lemmas.Complexity.UniversalBQP.WireFamily
import Canon.Lemmas.Quantum.Wire.Program

/-!
# Functions computed in polynomial time are in BQP

A function on words of bits that a deterministic machine computes in polynomial time, and whose
values on words of length `n` have length `m n` for a polynomial `m`, is computed by uniform quantum
circuits over every universal gate set whose gates have efficiently computable entries.

## Main results

* `Quantum.Wire.measureProb_ops`: the outcome of a reversible program is certain.
* `Complexity.InBQP.SolvedWith.of_inFP`: the quantum circuits of a function in FP.
-/

namespace Quantum.Wire

open Complexity.CircuitAcceptance

/-- The wire circuit of a program of controlled negations, applied to a basis state, gives with
probability one the image of its bit string under the program. -/
theorem measureProb_ops {ι : Type*} (C : ι → Gate) (idx : ℕ → ι)
    (hidx : ∀ k, k < 3 → C (idx (k + 1)) = mcxGate k) {n : ℕ} {ops : List (List ℕ)}
    (hops : ∀ op ∈ ops, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n) (x : Fin n → Bool)
    {A : Set (Fin n → Bool)} (hA : opsFun n ops x ∈ A) :
    measureProb (wireCircuitMatrix C n (ops.map fun op => (idx op.length, op))) x A = 1 := by
  have h := wireCircuitMatrix_ops_mulVec_single C idx hidx ops hops x
  have hcol (y : Fin n → Bool) :
      wireCircuitMatrix C n (ops.map fun op => (idx op.length, op)) y x =
        (Pi.single (opsFun n ops x) 1 : (Fin n → Bool) → ℂ) y := by
    rw [← h, Matrix.mulVec_single_one]
    rfl
  unfold measureProb
  simp only [hcol]
  rw [Finset.sum_eq_single (opsFun n ops x) (fun y _ hy => ?_) (by simp)]
  · rw [Set.indicator_of_mem hA, Pi.single_eq_same, map_one]
  · rw [Set.indicator_apply_eq_zero]
    intro _
    rw [Pi.single_eq_of_ne hy, map_zero]

end Quantum.Wire

namespace Complexity

open Quantum Quantum.Wire

/-- **Functions in FP are in BQP.** Let `G` be a universal gate set whose gates have efficiently
computable entries. A function on words of bits that is computed in polynomial time, and whose
values on words of length `n` have length `m n` for a polynomial `m`, is computed with every
probability `θ < 1` by a uniform family of circuits over `G`. -/
theorem InBQP.SolvedWith.of_inFP {N : ℕ} {G : Fin N → Gate} (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b)) {f : List Bool → List Bool}
    (hf : InFP (fun x : List Bool => x) (fun y : List Bool => y) f) (m : Polynomial ℕ)
    (hm : ∀ x, (f x).length = m.eval x.length) {θ : ℝ} (hθ : θ < 1) :
    InBQP.SolvedWith G θ fun x y => y = f x := by
  obtain ⟨ops, w, hops, hw, hv, hrun⟩ := exists_functionOps hf m hm
  obtain ⟨idx, hidx, hidx'⟩ : ∃ idx : ℕ → Fin 3, PolyTime idx ∧ ∀ k (hk : k < 3),
      idx (k + 1) = ⟨k, hk⟩ := by
    refine ⟨fun k => if k ≤ 1 then 0 else if k ≤ 2 then 1 else 2,
      PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 1)) (polyTime_const 0)
        (PolyTime.ite (PolyTime.natLE polyTime_id (polyTime_const 2)) (polyTime_const 1)
          (polyTime_const 2)), fun k hk => ?_⟩
    interval_cases k <;> rfl
  have hgate (k : ℕ) (hk : k < 3) : (fun i : Fin 3 => mcxGate i) (idx (k + 1)) = mcxGate k := by
    rw [hidx' k hk]
  have hc : PolyTime fun l : List Unit => (ops l.length).map fun op => (idx op.length, op) :=
    PolyTime.map (g := fun (_ : List Unit) (op : List ℕ) => (idx op.length, op))
      ((hidx.comp (PolyTime.natLength PolyTime.snd')).prodMk PolyTime.snd') hops
  refine InBQP.SolvedWith.of_wireCircuit_of_universal (H := fun i : Fin 3 => mcxGate i)
    (c := fun n => (ops n).map fun op => (idx op.length, op)) hG hGc
    (fun i => isApproxComputable_permMatrix (mcxPerm i)) hw hc (fun n => (hv n).1)
    (fun n s hs => ?_) m hθ fun x n hn hmn => ?_
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (hv n).2 op hop
    obtain ⟨k, hk⟩ : ∃ k, op.length = k + 1 :=
      ⟨op.length - 1, by have := List.length_pos_iff.2 h₁; omega⟩
    refine ⟨?_, h₃, h₄⟩
    change op.length = ((fun i : Fin 3 => mcxGate i) (idx op.length)).1
    rw [hk, hgate k (by omega)]
    rfl
  · refine (measureProb_ops _ idx hgate (fun op hop => ?_) _ ?_).ge
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := (hv x.length).2 op hop
      exact ⟨h₁, h₂, h₃, fun a ha => (h₄ a ha).trans_le hn⟩
    · have hx : extend (fun i : Fin n => x.getD i false) = loadWord 0 x := by
        funext j
        rw [← Nat.zero_add j, loadWord_add, Nat.zero_add]
        rcases lt_or_ge j n with hj | hj
        · rw [extend_of_lt _ hj]
        · rw [extend_of_le _ hj, List.getD_eq_default _ _ ((hv x.length).1.trans (hn.trans hj))]
      refine List.ext_getElem (by simp [hm, hmn]) fun j h₁ h₂ => ?_
      have hj : j < m.eval x.length := by rwa [← hm]
      rw [List.getElem_take, List.getElem_ofFn, opsFun, hx, hrun x j hj,
        List.getD_eq_getElem _ _ h₂]

/-- A problem `R` is in BQP as soon as a problem is solved with probability at least `3/4` whose
valid answers start with `m n` letters that form a valid answer for `R`, on every input of length
`n`, for a polynomial `m` with natural values. -/
theorem InBQP.SolvedWith.inBQP_of_take {N : ℕ} {G : Fin N → Gate}
    {R R' : List Bool → List Bool → Prop} (h : InBQP.SolvedWith G (1 - 1 / 4) R') {m : ℕ → ℕ}
    (P : Polynomial ℚ) (hP : ∀ n : ℕ, (m n : ℚ) = P.eval (n : ℚ))
    (hR : ∀ x y, R' x y → m x.length ≤ y.length ∧ R x (y.take (m x.length))) : InBQP G R := by
  obtain ⟨a, g, δ, -, hδ, h⟩ := h
  have hm (n : ℕ) : m n ≤ n + a.eval n := by
    by_contra hn
    have h₁ := h (List.replicate n false)
    rw [List.length_replicate, Set.eq_empty_of_forall_notMem
      (s := {y : Fin (n + a.eval n) → Bool | R' (List.replicate n false)
        ((List.ofFn y).take (n + a.eval n - g.eval n))}) fun y hy => hn ?_] at h₁
    · simp only [measureProb, Set.indicator_empty, Finset.sum_const_zero] at h₁
      norm_num at h₁
    · have h₂ := (hR _ _ hy).1
      rw [List.length_replicate] at h₂
      refine h₂.trans ?_
      simp
  refine ⟨fun n => a.eval n, fun n => n + a.eval n - m n, m, _,
    Polynomial.X + a.map (Nat.castRingHom ℚ) - P, δ, natCast_eval_eq a, fun n => ?_,
    fun n => (Nat.add_sub_cancel' (hm n)).symm, hδ, fun x => ?_⟩
  · rw [Nat.cast_sub (hm n), Nat.cast_add, natCast_eval_eq, hP, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X]
  · refine ((by norm_num : (3 / 4 : ℝ) = 1 - 1 / 4).trans_le (h x)).trans
      (CircuitAcceptance.measureProb_mono _ _ fun y hy => ?_)
    obtain ⟨h₁, h₂⟩ := hR _ _ hy
    rw [List.take_take, min_eq_left] at h₂
    · exact h₂
    · exact h₁.trans (by simp)

/-- **FP is contained in BQP.** Let `G` be a universal gate set whose gates have efficiently
computable entries. The problem of computing a function on words of bits is in BQP over `G` if a
deterministic machine computes the function in polynomial time and its values on words of length `n`
have length `m n`, for a polynomial `m` with natural values. -/
theorem InBQP.of_inFP {N : ℕ} {G : Fin N → Gate} (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b)) {f : List Bool → List Bool}
    (hf : InFP (fun x : List Bool => x) (fun y : List Bool => y) f) {m : ℕ → ℕ} (P : Polynomial ℚ)
    (hP : ∀ n : ℕ, (m n : ℚ) = P.eval (n : ℚ)) (hm : ∀ x, (f x).length = m x.length) :
    InBQP G fun x y => y = f x := by
  obtain ⟨A, hA⟩ := exists_le_eval P hP
  obtain ⟨M, p, hM⟩ := hf.2.2
  have hfP : PolyTime f := (polyFun_iff.2 ⟨M, p, hM⟩).polyTime
  have hAP : PolyTime fun x : List Bool => List.replicate (A.eval x.length) () :=
    ((polyTime_unary_eval A).comp polyTime_length).congr fun x => by rw [List.length_replicate]
  have hg : PolyTime fun x : List Bool =>
      (f x ++ List.replicate (A.eval x.length) false).take (A.eval x.length) :=
    PolyTime.take hAP (hfP.append (PolyTime.replicate hAP (polyTime_const false)))
  obtain ⟨M', p', hM'⟩ := polyFun_iff.1 hg.polyFun
  refine (InBQP.SolvedWith.of_inFP hG hGc ⟨fun _ _ h => h, fun _ _ h => h, M', p', hM'⟩ A
    (fun x => by simp) (θ := 1 - 1 / 4) (by norm_num)).inBQP_of_take P hP ?_
  rintro x _ rfl
  have h := hA x.length
  refine ⟨by simp [h], ?_⟩
  rw [List.take_take, min_eq_left h, ← hm, List.take_left]

end Complexity

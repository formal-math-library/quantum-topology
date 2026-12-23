/-
Circuits of depth one and range zero are the transversal gates.
-/
import Canon.Lemmas.Quantum.LocalOperator
import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Quantum.LocalCircuit

/-!
# Transversal gates

A transversal gate on a register of qubits is a product of unitary operators on the single qubits,
one for each qubit. These are exactly the circuits of depth one and range zero.

## Main results

* `Checks.TransversalGates.isLocalCircuit_iff_transversal`
-/

namespace Checks.TransversalGates

open Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary operator on the qubit `s` can be put into the factor of that qubit in a transversal
gate. -/
theorem mul_prod_map (g : ι → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hg : ∀ i, SupportedOn {i} (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) {s : ι}
    (u : unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hu : SupportedOn {s} (u : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    ∀ L : List ι, L.Nodup → s ∈ L →
      u * (L.map g).prod = (L.map (Function.update g s (u * g s))).prod
  | [], _, h => absurd h List.not_mem_nil
  | a :: L, hL, h => by
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases ha : a = s
    · subst ha
      rw [Function.update_self, ← mul_assoc]
      congr 2
      refine List.map_congr_left fun b hb => (Function.update_of_ne ?_ _ _).symm
      rintro rfl
      exact hL.1 hb
    · have hc : u * g a = g a * u := Subtype.ext
        (hu.commute_of_disjoint (hg a) (Finset.disjoint_singleton.2 (Ne.symm ha)))
      rw [Function.update_of_ne ha, ← mul_assoc, hc, mul_assoc,
        mul_prod_map g hg u hu L hL.2 ((List.mem_cons.1 h).resolve_left (Ne.symm ha))]

/-- A product of unitary operators on single qubits is a transversal gate. -/
theorem exists_transversal (L : List (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
    (hL : ∀ u ∈ L, ∃ s, SupportedOn {s} (u : QubitSpace ι →L[ℂ] QubitSpace ι)) :
    ∃ g : ι → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∀ i, SupportedOn {i} (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
        L.prod = ((Finset.univ : Finset ι).toList.map g).prod := by
  induction L with
  | nil => exact ⟨fun _ => 1, fun i => supportedOn_one {i}, by simp⟩
  | cons u L ih =>
    obtain ⟨g, hg, hL'⟩ := ih fun v hv => hL v (List.mem_cons_of_mem _ hv)
    obtain ⟨s, hs⟩ := hL u List.mem_cons_self
    refine ⟨Function.update g s (u * g s), fun i => ?_, ?_⟩
    · by_cases hi : i = s
      · subst hi
        rw [Function.update_self]
        exact hs.mul_same (hg i)
      · rw [Function.update_of_ne hi]
        exact hg i
    · rw [List.prod_cons, hL', mul_prod_map g hg u hs _ (Finset.nodup_toList _) (by simp)]

/-- **Transversal gates**: a unitary operator on at least one qubit is a circuit of depth one and
range zero exactly when it is a product of unitary operators on the single qubits, one for each
qubit. -/
theorem isLocalCircuit_iff_transversal [Nonempty ι] {dist : ι → ι → ℕ}
    (hd : ∀ a b, dist a b = 0 ↔ a = b) (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsLocalCircuit dist 0 1 U ↔ ∃ g : ι → unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
      (∀ i, SupportedOn {i} (g i : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
        U = ((Finset.univ : Finset ι).toList.map g).prod := by
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨m, g, A, -, hg, hA, h⟩ := hV 0
    have e : (List.ofFn V).reverse.prod = (List.ofFn g).prod := by
      rw [← h]
      simp
    rw [e]
    refine exists_transversal _ fun u hu => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    rcases (A i).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · obtain ⟨s⟩ := ‹Nonempty ι›
      exact ⟨s, (hg i).mono (h0 ▸ Finset.empty_subset _)⟩
    · refine ⟨a, (hg i).mono fun b hb => Finset.mem_singleton.2 ?_⟩
      exact (hd b a).1 (Nat.le_zero.1 (hA i b hb a ha))
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun _ => ((Finset.univ : Finset ι).toList.map g).prod, fun _ => ?_, by simp⟩
    refine ⟨(Finset.univ : Finset ι).toList.length,
      fun i => g ((Finset.univ : Finset ι).toList.get i),
      fun i => {(Finset.univ : Finset ι).toList.get i}, fun i j hij => ?_, fun i => hg _, ?_, ?_⟩
    · exact Finset.disjoint_singleton.2 fun h => hij ((Finset.nodup_toList _).injective_get h)
    · intro i a ha b hb
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb, (hd _ _).2 rfl]
    · have h := List.map_ofFn (f := (Finset.univ : Finset ι).toList.get) (g := g)
      rw [List.ofFn_get] at h
      exact congrArg List.prod h

end Checks.TransversalGates

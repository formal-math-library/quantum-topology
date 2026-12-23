import Canon.Lemmas.Complexity.GateSetTransfer.Compile
import Canon.Lemmas.Complexity.GateSetTransfer.Main
import Canon.Lemmas.UnitaryApprox.Compile

/-!
# Transfer of BQP to a universal gate set

Let `G` be a universal gate set whose gates have efficiently computable entries.

* `Quantum.exists_polyTime_circuit`: every special unitary matrix `U` on `k` qubits whose
  entries are approximated in polynomial time is approximated, within `1 / m` in the Frobenius
  norm, by a circuit over `G` on `k` qubits whose description is computed in time polynomial in
  `m`. The words in the placed gates of `G` and their inverses approximate `U` by matrices of
  determinant one (`Quantum.exists_signed_word_det_eq_one_sum_normSq_lt`), so such words are
  computed in polynomial time (`UnitaryApprox.exists_polyTime_word_of_base`), and the inverse
  letters are removed by `Quantum.exists_polyTime_circuit_of_signed`.
* `Complexity.InBQP.SolvedWith.of_universal`: a problem solved with probability at least `θ'` by
  a uniform family of circuits over a finite family `H` of special unitary gates with entries
  approximated in polynomial time is solved with every probability `θ < θ'` by a uniform family
  of circuits over `G`.
-/

namespace Quantum

open Complexity Complexity.PCode UnitaryApprox

variable {K : ℕ} {G : Fin K → Gate} {k : ℕ}

/-- **Circuits over a universal gate set computed in polynomial time.** Let `G` be a universal
gate set whose gates have efficiently computable entries. Every special unitary matrix `U` on
`k` qubits whose entries are approximated in polynomial time is approximated, within `1 / m` in
the Frobenius norm, by a circuit over `G` on `k` qubits whose description is computed in time
polynomial in `m`. -/
theorem exists_polyTime_circuit (hG : IsUniversalGateSet G)
    (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    {U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin k → Bool) ℂ)
    (hUc : ∀ a b, IsApproxComputable (U a b)) :
    ∃ comp : ℕ → List (Fin K × ℕ),
      PolyTime (fun l : List Unit => (comp l.length).map fun s => (s.1, List.replicate s.2 ())) ∧
      ∀ m, 1 ≤ m →
        ∑ a, ∑ b, Complex.normSq ((circuitMatrix G k (comp m) - U) a b) ≤ 1 / (m : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- a matrix of size one of determinant one is the identity
    have hU1 : U = 1 := by
      ext a b
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.1 hU).2
      rw [Matrix.det_unique] at hdet
      rw [Subsingleton.elim a b, Matrix.one_apply_eq]
      convert hdet using 2
    refine ⟨fun _ => [], polyTime_const _, fun m hm => ?_⟩
    rw [hU1]
    simp only [circuitMatrix, sub_self, Matrix.zero_apply, map_zero, Finset.sum_const_zero]
    positivity
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨comp', hcomp', herr⟩ := exists_polyTime_word_of_base
      (M := signed (placedMatrix G k))
      (signed_mem_unitaryGroup (placedMatrix_mem_unitaryGroup G k)) (fun x => (x.1, !x.2))
      (signed_not _) (fun V hV ε hε => exists_signed_word_det_eq_one_sum_normSq_lt hG hV hε)
      (isApproxComputable_signed_placedMatrix hGc) hU hUc
    exact exists_polyTime_circuit_of_signed hGc comp' hcomp' herr

end Quantum

namespace Complexity

open Quantum

/-- **Transfer to a universal gate set.** Let `G` be a universal gate set whose gates have
efficiently computable entries, and let `H` be a finite family of gates that are special unitary
matrices with entries approximated in polynomial time. A search problem solved with probability
at least `θ'` by a polynomial-time uniform family of circuits over `H` is solved with
probability at least `θ`, for every `θ < θ'`, by a polynomial-time uniform family of circuits
over `G`. -/
theorem InBQP.SolvedWith.of_universal {K K' : ℕ} {G : Fin K → Gate}
    (hG : IsUniversalGateSet G) (hGc : ∀ j a b, IsEfficientlyComputable ((G j).2.1 a b))
    {H : Fin K' → Gate}
    (hH : ∀ i, (H i).2.1 ∈ Matrix.specialUnitaryGroup (Fin (H i).1 → Bool) ℂ)
    (hHc : ∀ i a b, UnitaryApprox.IsApproxComputable ((H i).2.1 a b)) {θ θ' : ℝ} (hθ : θ < θ')
    {R : List Bool → List Bool → Prop} (h : InBQP.SolvedWith H θ' R) :
    InBQP.SolvedWith G θ R :=
  InBQP.SolvedWith.of_compile G H
    (fun i => exists_polyTime_circuit hG hGc (hH i) (hHc i)) hθ h

end Complexity

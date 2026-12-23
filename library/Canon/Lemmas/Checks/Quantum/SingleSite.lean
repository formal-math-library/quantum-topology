import Canon.Lemmas.Checks.Quantum.PeriodOne

/-!
# Operators on a single site of the cubic code

Two qubits sit at each site of `ℤ³`, so an operator on a single site acts on two qubits.  If it
commutes with every generator of the cubic code, it is the identity up to a phase.

* `Checks.Quantum.eq_zero_of_site`: no logical operator on a single site.
-/

open Quantum Quantum.CubicCode

namespace Checks.Quantum

/-- **No logical operator on a single site.** A Pauli operator on the two qubits of a site that
commutes with every generator of the cubic code is the identity. -/
theorem eq_zero_of_site {p : Fin 3 → ℤ} {P : Qubit ℤ → ZMod 2 × ZMod 2}
    (hP : ∀ q : Qubit ℤ, q.1 ≠ p → P q = 0) (h : ∀ t, latticeForm t P = 0) : P = 0 := by
  have hval : ∀ (w : Fin 3 → ℤ) (j : Fin 2), P (p + w, j) = if w = 0 then P (p, j) else 0 :=
    fun w j => by
      split_ifs with hw
      · rw [hw, add_zero]
      · exact hP _ fun h => hw (left_eq_add.1 h.symm)
  have hx : ∀ w : Fin 3 → ℤ, ∑ j, ((xOffsets j).map fun o : Fin 3 → ℤ =>
      if w + o = 0 then (P (p, j)).2 else 0).sum = 0 := fun w => by
    refine Eq.trans ?_ ((latticeForm_inl (p + w) P).symm.trans (h _))
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [add_assoc, hval]
    split_ifs <;> rfl
  have hz : ∀ w : Fin 3 → ℤ, ∑ j, ((zOffsets j).map fun o : Fin 3 → ℤ =>
      if w + o = 0 then (P (p, j)).1 else 0).sum = 0 := fun w => by
    refine Eq.trans ?_ ((latticeForm_inr (p + w) P).symm.trans (h _))
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [add_assoc, hval]
    split_ifs <;> rfl
  have key : ∀ a b : Fin 2 → ZMod 2,
      (∀ w ∈ ([![-1, -1, 0], ![-1, 0, 0]] : List (Fin 3 → ℤ)), ∑ j, ((xOffsets j).map
        fun o : Fin 3 → ℤ => if w + o = 0 then a j else 0).sum = 0) →
      (∀ w ∈ ([![1, 1, 0], ![1, 0, 0]] : List (Fin 3 → ℤ)), ∑ j, ((zOffsets j).map
        fun o : Fin 3 → ℤ => if w + o = 0 then b j else 0).sum = 0) → a = 0 ∧ b = 0 := by
    decide +kernel
  obtain ⟨h2, h1⟩ := key (fun j => (P (p, j)).2) (fun j => (P (p, j)).1) (fun w _ => hx w)
    fun w _ => hz w
  funext ⟨q, j⟩
  by_cases hq : q = p
  · subst hq
    exact Prod.ext (congrFun h1 j) (congrFun h2 j)
  · exact hP _ hq

end Checks.Quantum

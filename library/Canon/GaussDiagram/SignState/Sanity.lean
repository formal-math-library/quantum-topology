import Canon.GaussDiagram.SignState
import Canon.GaussDiagram.States.Sanity

/-!
# Tests for the sign states of a Gauss diagram

The states are those of `GaussDiagramB.State`; a diagram with `k` arrows has `2 ^ k` of them,
among them the signs of the arrows; every choice of values is a state and a state is determined
by its values; the left trefoil has eight states, of which only the signs have weight `3`, and
the Hopf link diagram has four.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The states in this sense are the states of `GaussDiagramB.State`. -/
theorem signState_eq_state (G : GaussDiagramB n) : G.SignState = G.State := rfl

/-- A Gauss diagram with `k` arrows has exactly `2 ^ k` states. -/
theorem SignState.nonempty_equiv_fin (G : GaussDiagramB n) :
    Nonempty (G.SignState ≃ Fin (2 ^ G.arrows)) :=
  ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin])⟩

/-- A Gauss diagram has finitely many states. -/
theorem SignState.finite (G : GaussDiagramB n) : Finite G.SignState :=
  Finite.of_equiv _ (SignState.nonempty_equiv_fin G).some.symm

/-- A Gauss diagram without arrows has one state and no other. -/
theorem SignState.nonempty_unique (G : GaussDiagramB n) (h : G.arrows = 0) :
    Nonempty (Unique G.SignState) := by
  obtain ⟨e⟩ := SignState.nonempty_equiv_fin G
  rw [h] at e
  exact ⟨(e.trans (finCongr (pow_zero 2))).unique⟩

/-- The signs of the arrows form a state. -/
theorem SignState.exists_eq_sign (G : GaussDiagramB n) : ∃ s : G.SignState, ∀ a, s a = G.sign a :=
  ⟨G.sign, fun _ => rfl⟩

/-- No condition is imposed on a state: every choice of a value `1` or `-1` for each arrow is
the family of values of a state. -/
theorem SignState.exists_apply_eq (G : GaussDiagramB n) (f : Fin G.arrows → ℤˣ) :
    ∃ s : G.SignState, ∀ a, s a = f a :=
  ⟨f, fun _ => rfl⟩

/-- A state has the value `1` or the value `-1` on each arrow. -/
theorem SignState.apply_eq_one_or (G : GaussDiagramB n) (s : G.SignState) (a : Fin G.arrows) :
    (s a : ℤ) = 1 ∨ (s a : ℤ) = -1 :=
  Int.isUnit_iff.1 (s a).isUnit

/-- A state is determined by its values on the arrows. -/
theorem SignState.eq_of_forall_apply_eq (G : GaussDiagramB n) (s t : G.SignState)
    (h : ∀ a, s a = t a) : s = t :=
  funext h

/-- Two states of a diagram with at least one arrow can differ: the state of value `1` is not the
state of value `-1`. -/
theorem SignState.one_ne_neg_one (G : GaussDiagramB n) (a : Fin G.arrows) :
    ((fun _ => 1 : G.SignState)) ≠ (fun _ => -1 : G.SignState) := fun h =>
  absurd (congrFun h a) (by decide)

/-- The weight of `GaussDiagramB.stateWeight` singles out the signs among the states: the signs
are the only state whose weight is the number of arrows. -/
theorem SignState.eq_sign_of_stateWeight_eq (G : GaussDiagramB n) (s : G.SignState)
    (h : G.stateWeight s = G.arrows) : s = G.sign := by
  have hle : ∀ u v : ℤˣ, (u : ℤ) * (v : ℤ) ≤ 1 := by decide
  have heq : ∀ u v : ℤˣ, (u : ℤ) * (v : ℤ) = 1 → u = v := by decide
  have hsum : ∑ c, (s c : ℤ) * (G.sign c : ℤ) = ∑ _c : Fin G.arrows, (1 : ℤ) := by
    rw [← stateWeight, h]
    simp
  funext a
  exact heq _ _ ((Finset.sum_eq_sum_iff_of_le fun c _ => hle (s c) (G.sign c)).1 hsum a
    (Finset.mem_univ a))

/-- The Gauss diagram of the left trefoil, with three negative arrows, has eight states. -/
theorem SignState.nonempty_equiv_trefoilDiagram :
    Nonempty ((trefoilDiagram (-1)).SignState ≃ Fin 8) :=
  SignState.nonempty_equiv_fin (trefoilDiagram (-1))

/-- On the left trefoil the state given by the signs has the value `-1` on every arrow. -/
theorem SignState.sign_trefoilDiagram :
    ((trefoilDiagram (-1)).sign : (trefoilDiagram (-1)).SignState) = fun _ => -1 := rfl

/-- The left trefoil has states other than its signs: the state of value `1` on every arrow has
weight `-3`, while the signs have weight `3`. -/
theorem SignState.stateWeight_one_trefoilDiagram :
    (trefoilDiagram (-1)).stateWeight (fun _ => 1 : (trefoilDiagram (-1)).SignState) = -3 ∧
      (trefoilDiagram (-1)).stateWeight
        ((trefoilDiagram (-1)).sign : (trefoilDiagram (-1)).SignState) = 3 := by
  decide

/-- The diagram of the Hopf link, on two circles with two arrows, has four states. -/
theorem SignState.nonempty_equiv_hopfDiagram :
    Nonempty ((hopfDiagram 1).SignState ≃ Fin 4) :=
  SignState.nonempty_equiv_fin (hopfDiagram 1)

/-- The states of the left trefoil are not in bijection with its arrows, with its arrow ends or
with its circles: there are eight states, three arrows, six arrow ends and one circle. -/
theorem SignState.not_nonempty_equiv_trefoilDiagram :
    ¬ Nonempty ((trefoilDiagram (-1)).SignState ≃ Fin 3) ∧
      ¬ Nonempty ((trefoilDiagram (-1)).SignState ≃ Fin 3 × Bool) ∧
        ¬ Nonempty ((trefoilDiagram (-1)).SignState ≃ Fin 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨e⟩ <;> exact absurd (Fintype.card_congr e) (by decide)

end GaussDiagramB

import Canon.Algebra.CircuitAlgebra.WiringDiagram
import Canon.WFoam.Wiring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for directed wiring diagrams

A diagram exists exactly when as many arcs start as end; with no inputs and output of type
`(n, n)` it is a permutation of `n` letters with a number of circles; an input is read with the
reversed orientation. When the boundary is written as lists of directions, the diagrams are those
of `WFoamB.WiringDiagram`, with the same circles.
-/


namespace DirectedCircuitAlgebra.WiringSanity

/-- The pairing of `1` with `3` and of `2` with `4` on a circuit of type `(2, 2)`. -/
def straight : WiringDiagram Fin.elim0 (2, 2) where
  arc := (Equiv.refl (Fin 2)).sumCongr (Equiv.equivOfIsEmpty _ _)
  circles := 0

/-- The pairing of `1` with `4` and of `2` with `3` on a circuit of type `(2, 2)`. -/
def crossed : WiringDiagram Fin.elim0 (2, 2) where
  arc := Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.equivOfIsEmpty _ _)
  circles := 0

/-- The two pairings of type `(2, 2)` differ. -/
theorem straight_ne_crossed : straight ≠ crossed := fun h => by
  have h0 : straight.arc (Sum.inl 0) = crossed.arc (Sum.inl 0) := by rw [h]
  simp [straight, crossed] at h0

/-- A diagram exists exactly when the arcs can be matched: there are as many starting points as
end points. -/
theorem nonempty_iff {ι : Type} [Fintype ι] (ins : ι → ℕ × ℕ) (out : ℕ × ℕ) :
    Nonempty (WiringDiagram ins out) ↔
      out.1 + ∑ i, (ins i).2 = out.2 + ∑ i, (ins i).1 := by
  have h : Nonempty (WiringDiagram ins out) ↔
      Nonempty (Fin out.1 ⊕ (Σ i, Fin (ins i).2) ≃ Fin out.2 ⊕ (Σ i, Fin (ins i).1)) :=
    ⟨fun ⟨D⟩ => ⟨D.arc⟩, fun ⟨e⟩ => ⟨⟨e, 0⟩⟩⟩
  rw [h, ← Fintype.card_eq]
  simp

/-- With no inputs, the incoming and the outgoing points are equally many: two incoming points
cannot be joined, nor two outgoing ones. -/
theorem isEmpty_of_two_tails_or_two_heads :
    IsEmpty (WiringDiagram Fin.elim0 (2, 0)) ∧ IsEmpty (WiringDiagram Fin.elim0 (0, 2)) := by
  constructor <;> rw [← not_nonempty_iff, nonempty_iff] <;> simp

/-- An incoming point of the output may run on to the incoming point of an input of the same
type, which is how the identity diagram of type `(1, 0)` is wired. -/
theorem nonempty_pass_through :
    Nonempty (WiringDiagram (fun _ : Fin 1 => ((1, 0) : ℕ × ℕ)) (1, 0)) :=
  (nonempty_iff _ _).2 (by simp)

/-- An input of type `(1, 0)` cannot be wired to an output of type `(0, 1)`: both points would
be ends of the one arc. -/
theorem isEmpty_reversed_input :
    IsEmpty (WiringDiagram (fun _ : Fin 1 => ((1, 0) : ℕ × ℕ)) (0, 1)) := by
  rw [← not_nonempty_iff, nonempty_iff]
  simp

/-- The empty boundary carries any number of circles. -/
theorem infinite_closed : Infinite (WiringDiagram Fin.elim0 (0, 0)) :=
  Infinite.of_injective (fun n => ⟨Equiv.refl _ |>.sumCongr (Equiv.equivOfIsEmpty _ _), n⟩)
    fun _ _ h => by simpa using h

/-- With no inputs a diagram of type `(n, n)` is a permutation of `n` letters and a number of
circles. -/
theorem nonempty_equiv_perm (n : ℕ) :
    Nonempty (WiringDiagram Fin.elim0 (n, n) ≃ Equiv.Perm (Fin n) × ℕ) := by
  let a := Equiv.sumEmpty (Fin n) (Σ i : Fin 0, Fin (Fin.elim0 i : ℕ × ℕ).2)
  let b := Equiv.sumEmpty (Fin n) (Σ i : Fin 0, Fin (Fin.elim0 i : ℕ × ℕ).1)
  exact ⟨{
    toFun := fun D => ((a.symm.trans D.arc).trans b, D.circles)
    invFun := fun e => ⟨(a.trans e.1).trans b.symm, e.2⟩
    left_inv := fun D => by
      obtain ⟨f, c⟩ := D
      exact congrArg (WiringDiagram.mk · c) (Equiv.ext fun x => by simp)
    right_inv := fun e => by
      refine Prod.ext (Equiv.ext fun x => ?_) rfl
      simp }⟩

/-- A directed pairing of a list of directions is the same as a bijection from the positions
where wires start to the positions where they stop. -/
def pairingEquiv (w : List Bool) :
    {f : Fin w.length → Fin w.length // WFoamB.IsDirectedPairing w f} ≃
      ({p : Fin w.length // w[p] = false} ≃ {p : Fin w.length // w[p] = true}) where
  toFun f :=
    { toFun := fun p => ⟨f.1 p, (f.2 p).2.trans ((congrArg Bool.not p.2).trans rfl)⟩
      invFun := fun p => ⟨f.1 p, (f.2 p).2.trans ((congrArg Bool.not p.2).trans rfl)⟩
      left_inv := fun p => Subtype.ext (f.2 p).1
      right_inv := fun p => Subtype.ext (f.2 p).1 }
  invFun e :=
    ⟨fun p => if h : w[p] = false then (e ⟨p, h⟩).1
      else (e.symm ⟨p, eq_true_of_ne_false h⟩).1,
      fun p => by
        by_cases h : w[p] = false
        · have h' := (e ⟨p, h⟩).2
          simp only [dif_pos h]
          refine ⟨?_, h'.trans (congrArg Bool.not h).symm⟩
          simp only [dif_neg (ne_false_of_eq_true h')]
          simp
        · have h1 : w[p] = true := eq_true_of_ne_false h
          have h' := (e.symm ⟨p, h1⟩).2
          simp only [dif_neg h]
          refine ⟨?_, h'.trans (congrArg Bool.not h1).symm⟩
          simp only [dif_pos h']
          simp⟩
  left_inv f := Subtype.ext (funext fun p => by
    by_cases h : w[p] = false <;> simp)
  right_inv e := Equiv.ext fun p => Subtype.ext (dif_pos p.2)

/-- The number of positions of a list at which it has the value `b`. -/
theorem card_positions (l : List Bool) (b : Bool) :
    Fintype.card {p : Fin l.length // l[p] = b} = l.count b := by
  rw [Fintype.card_subtype, Finset.card_filter]
  induction l with
  | nil => simp
  | cons a t ih =>
    refine (Fin.sum_univ_succ _).trans ?_
    simp only [List.count_cons]
    rw [← ih]
    cases a <;> cases b <;> simp [add_comm]

/-- The type `(p, q)` of a list of directions: `p` incoming and `q` outgoing points. -/
def typeOf (l : List Bool) : ℕ × ℕ := (l.count false, l.count true)

/-- The directed wiring diagrams of `WFoamB`, whose boundary is given by lists of directions,
are the diagrams here on the types of those lists, with the same circles. -/
theorem exists_equiv_wFoam (ins : List (List Bool)) (out : List Bool) :
    ∃ e : WFoamB.WiringDiagram ins out ≃
        WiringDiagram (fun i : Fin ins.length => typeOf ins[i]) (typeOf out),
      ∀ D, (e D).circles = D.circles := by
  let w := WFoamB.wireStops ins out
  have hnot : ∀ (l : List Bool) (b : Bool), (l.map not).count b = l.count (!b) := by
    intro l b
    induction l with
    | nil => simp
    | cons a t ih => cases a <;> cases b <;> simp_all
  obtain ⟨a⟩ : Nonempty ({p : Fin w.length // w[p] = false} ≃
      Fin (typeOf out).1 ⊕ (Σ i : Fin ins.length, Fin (typeOf ins[i]).2)) := by
    rw [← Fintype.card_eq, card_positions]
    rw [show w = out ++ ins.flatten.map not from rfl, List.count_append, hnot]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp [typeOf, List.count_flatten]
  obtain ⟨b⟩ : Nonempty ({p : Fin w.length // w[p] = true} ≃
      Fin (typeOf out).2 ⊕ (Σ i : Fin ins.length, Fin (typeOf ins[i]).1)) := by
    rw [← Fintype.card_eq, card_positions]
    rw [show w = out ++ ins.flatten.map not from rfl, List.count_append, hnot]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    simp [typeOf, List.count_flatten]
  refine ⟨{
    toFun := fun D => ⟨Equiv.equivCongr a b (pairingEquiv w ⟨D.pair, D.isPairing⟩), D.circles⟩
    invFun := fun D =>
      ⟨((pairingEquiv w).symm ((Equiv.equivCongr a b).symm D.arc)).1,
        ((pairingEquiv w).symm ((Equiv.equivCongr a b).symm D.arc)).2, D.circles⟩
    left_inv := fun D => by
      obtain ⟨f, hf, c⟩ := D
      simp only [Equiv.symm_apply_apply]
    right_inv := fun D => by
      obtain ⟨f, c⟩ := D
      exact congrArg (WiringDiagram.mk · c) (((Equiv.equivCongr a b).congr_arg
        ((pairingEquiv w).apply_symm_apply _)).trans ((Equiv.equivCongr a b).apply_symm_apply f)) }, fun D => rfl⟩

end DirectedCircuitAlgebra.WiringSanity

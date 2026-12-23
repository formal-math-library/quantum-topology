/-
Alternating diagrams of rational tangles.
-/
import Canon.Lemmas.Diagram.Montesinos.Alternation

/-!
# Alternating diagrams of rational tangles

If the terms of a continued fraction have the same sign, the darts of the diagram of its rational
tangle have the checkerboard `Diagram.Montesinos.HasPattern`.  Hence the diagram is alternating,
and so are the diagrams of the two closures of the tangle.

## Main results

They lie in the namespace `Checks.AlternatingTangle`.

* `isOver_of_edge_rationalTangle`: every arc between two crossings of the tangle runs from an
  overpass to an underpass.
* `isAlternating_numerator`, `isAlternating_denominator`: the closures are alternating.
-/

open Diagram Diagram.Montesinos Sum

namespace Checks.AlternatingTangle

/-- The diagram of a continued fraction whose terms are zero or have the sign given by `p` has the
checkerboard. -/
theorem hasPattern_rationalAux {p : Bool} : ∀ (b : Bool) {l : List ℤ},
    (∀ a ∈ l, a = 0 ∨ decide (0 < a) = p) → HasPattern (rationalAux b l) checkEnds fun _ => !p
  | true, [], _ => hasPattern_inftyTangle _
  | false, [], _ => hasPattern_zeroTangle _
  | true, a :: l, hl => by
    have h := hasPattern_rationalAux false fun x hx => hl x (List.mem_cons_of_mem a hx)
    rcases hl a List.mem_cons_self with rfl | ha
    · exact h
    · rw [rationalAux, ha]
      exact Function.Iterate.rec (HasPattern · checkEnds fun _ => !p) h (fun _ h => h.twist.1) _
  | false, a :: l, hl => by
    have h := hasPattern_rationalAux true fun x hx => hl x (List.mem_cons_of_mem a hx)
    rcases hl a List.mem_cons_self with rfl | ha
    · exact h
    · rw [rationalAux, ha]
      exact Function.Iterate.rec (HasPattern · checkEnds fun _ => !p) h (fun _ h => h.twist.2.2.1) _

/-- The diagram of a continued fraction whose terms have the same sign has the checkerboard. -/
theorem exists_hasPattern {l : List ℤ} (hl : (∀ a ∈ l, 0 ≤ a) ∨ ∀ a ∈ l, a ≤ 0) :
    ∃ v, HasPattern (rationalTangle l) checkEnds fun _ => v := by
  rcases hl with hl | hl
  · exact ⟨_, hasPattern_rationalAux (p := true) true fun a ha =>
      (hl a ha).eq_or_lt.imp Eq.symm (by simp)⟩
  · exact ⟨_, hasPattern_rationalAux (p := false) true fun a ha => .inr (by simpa using hl a ha)⟩

/-- If the terms of a continued fraction have the same sign, every arc between two crossings of the
diagram of its rational tangle runs from an overpass to an underpass. -/
theorem isOver_of_edge_rationalTangle {l : List ℤ} (hl : (∀ a ∈ l, 0 ≤ a) ∨ ∀ a ∈ l, a ≤ 0)
    {d d' : (rationalTangle l).Crossing × ZMod 4} (h : (rationalTangle l).edge (inl d) = inl d') :
    (rationalTangle l).isOver d' = !(rationalTangle l).isOver d := by
  obtain ⟨v, F, hF, hc, -⟩ := exists_hasPattern hl
  have := hF (inl d)
  rw [h, hc, hc, ← Bool.not_xor] at this
  exact Bool.xor_left_inj.1 this

/-- If the darts of a tangle diagram have the checkerboard with no crossing, or every crossing,
reversed, joining ends of different colours gives an alternating link diagram. -/
theorem isAlternating_closeUp {T : TangleB.PD 2 2} {v : Bool}
    (h : HasPattern T checkEnds fun _ => v) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2} {hn hadj}
    (h₁ : checkEnds e₁ = !checkEnds e₁') (h₂ : checkEnds e₂ = !checkEnds e₂') :
    (closeUp T e₁ e₁' e₂ e₂' hn hadj).IsAlternating := by
  obtain ⟨F, hF, hc, hz⟩ := h
  refine fun (d : Fin T.numCrossings × ZMod 4) => Bool.xor_left_inj (z := v).1 ?_
  rw [Bool.not_xor]
  exact (hc _ _).symm.trans ((congrArg F (detach_detach_inl T hn d)).symm.trans
    ((not_apply_detach (not_apply_detach hF (by rw [hz, hz, h₁])) (by rw [hz, hz, h₂]) _).trans
      (congrArg (!·) (hc _ _))))

/-- If the terms of a continued fraction have the same sign, the numerator closure of its rational
tangle has an alternating diagram. -/
theorem isAlternating_numerator {l : List ℤ} (hl : (∀ a ∈ l, 0 ≤ a) ∨ ∀ a ∈ l, a ≤ 0) :
    (numerator (rationalTangle l)).IsAlternating := by
  obtain ⟨v, hv⟩ := exists_hasPattern hl
  exact isAlternating_closeUp hv rfl rfl

/-- If the terms of a continued fraction have the same sign, the denominator closure of its
rational tangle has an alternating diagram. -/
theorem isAlternating_denominator {l : List ℤ} (hl : (∀ a ∈ l, 0 ≤ a) ∨ ∀ a ∈ l, a ≤ 0) :
    (denominator (rationalTangle l)).IsAlternating := by
  obtain ⟨v, hv⟩ := exists_hasPattern hl
  exact isAlternating_closeUp hv rfl rfl

end Checks.AlternatingTangle

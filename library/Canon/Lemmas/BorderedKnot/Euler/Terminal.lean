/-
The signed gradings of the generators of the complex of a marked sliced diagram.
-/
import Canon.Lemmas.BorderedKnot.Euler.Partial
import Canon.Lemmas.BorderedKnot.StateSum.Boundary
import Canon.Lemmas.BorderedKnot.TerminalLaws

/-!
# The generators of the complex

The generator of the terminal module at an outer interval meets no generator of weight other
than zero, so the signed count of the generators of the complex is the value of the state sum.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.sum_signedMonomial_eq_value`: the count.

This file contains auxiliary lemmas only.
-/

namespace BorderedKnot

open Finset Diagram StateSum

/-- The signed count of the generators of a complex closed up by the terminal module. -/
theorem sum_signedMonomial_closeUp {S : Finset ℕ} (hS : S = {1} ∨ S = {2})
    (X : DAOperations 2 1 S 0 0 ∅) :
    (∑ g : (closeUp hS X).Gen,
      signedMonomial ((closeUp hS X).maslov g) ((closeUp hS X).alexander g)) =
      stateWeight X {1} + stateWeight X {if 2 ∈ S then 0 else 2} := by
  classical
  set T := terminalModule S hS with hT
  have hL : (∑ g : (closeUp hS X).Gen,
      signedMonomial ((closeUp hS X).maslov g) ((closeUp hS X).alexander g)) =
      ∑ t : T.Gen, signedMonomial (T.maslov t) (T.alexander t) * stateWeight X (T.state t).1 := by
    refine Eq.trans ?_ (sum_congr rfl fun t _ => (mul_sum _ _ _).symm)
    rw [← Fintype.sum_prod_type']
    refine Eq.symm ((Fintype.sum_of_injective (fun g : (closeUp hS X).Gen => g.1)
      Subtype.val_injective _ _ (fun p hp => ?_) fun g => ?_).symm)
    · rw [if_neg fun e => hp ⟨⟨p, Subtype.ext e.symm⟩, rfl⟩, mul_zero]
    · rw [if_pos (congrArg Subtype.val g.2).symm, ← signedMonomial_add]
  rw [hL]
  have h1 : ({1} : Finset ℕ) ∈ (range (2 + 1)).powersetCard 1 := by simp
  have h2 : ({if 2 ∈ S then 0 else 2} : Finset ℕ) ∈ (range (2 + 1)).powersetCard 1 := by
    split_ifs <;> simp
  let t₁ : T.Gen := (⟨⟨{1}, h1⟩, Or.inl rfl⟩ : {x : IdemState 2 1 // IsTerminalState S x})
  let t₂ : T.Gen := (⟨⟨_, h2⟩, Or.inr rfl⟩ : {x : IdemState 2 1 // IsTerminalState S x})
  have hne : ({if 2 ∈ S then 0 else 2} : Finset ℕ) ≠ {1} := by
    split_ifs <;> simp
  have ht : t₁ ≠ t₂ := fun e => hne (congrArg (fun t : T.Gen => (T.state t).1) e).symm
  have huniv : (univ : Finset T.Gen) = {t₁, t₂} := by
    refine (eq_univ_iff_forall.2 fun t => ?_).symm
    rcases t.2 with h | h
    · exact mem_insert.2 (Or.inl (Subtype.ext (Subtype.ext h)))
    · exact mem_insert_of_mem (mem_singleton.2 (Subtype.ext (Subtype.ext h)))
  rw [huniv, sum_pair ht]
  congr 1 <;> exact (congrArg (· * _) (signedMonomial_zero)).trans (one_mul _)

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- **The signed count of the generators of the complex is the value of the state sum.** -/
theorem sum_signedMonomial_eq_value :
    (∑ g : D.complex.Gen, signedMonomial (D.complex.maslov g) (D.complex.alexander g)) =
      value halfUnit D.word D.dir ∅ D.upperChoice := by
  have hne := D.isRowDiagram.ne_nil
  have hlast : D.word.length - 1 < D.word.length := by
    have := List.length_pos_iff.2 hne
    omega
  have hA := D.isPartialOf (D.word.length - 1) (by omega)
  have hS := D.upward_productUpTo_last
  rw [complex, vComplex, partialProduct_eq_productUpTo]
  -- the last row is a minimum of the only two strands
  obtain ⟨q, h⟩ := RowShape.exists D.closed.1 D.closed.2 D.oriented hlast
  have hbot : simpleEnds (Sliced.layer D.word (D.word.length - 1 + 1)) true = 0 := by
    simp [Sliced.layer, simpleEnds,
      List.getElem?_eq_none (show D.word.length ≤ D.word.length - 1 + 1 by omega)]
  have hm : simpleEnds (Sliced.layer D.word (D.word.length - 1)) true = 2 := by
    have h₁ := h.bottom
    have h₂ := h.top
    have h₃ := h.ne_id
    rw [hbot] at h₁
    generalize turnPiece (Sliced.layer D.word (D.word.length - 1)) = e at h₁ h₂ h₃
    cases e <;> simp [Elementary.ends] at h₁ h₂ h₃ ⊢
    all_goals omega
  have hzero := fun (x : Finset ℕ) => weights_eq_zero_of_outer D.closed.1 D.closed.2 D.oriented
    halfUnit D.upperChoice (D.word.length - 1) (by omega) (x := x)
  rw [hm] at hzero
  obtain ⟨hpts, hocc, -, hw⟩ := hA
  rw [hm] at hpts
  generalize D.productUpTo (D.word.length - 1) = A at hpts hocc hw hS
  obtain ⟨m, k, S, X, corners, dfd⟩ := A
  dsimp only at hpts hocc hw hS
  subst hpts
  obtain rfl : k = 1 := by omega
  rw [PartialProduct.close_eq hS]
  change (∑ g : (closeUp hS X).Gen,
    signedMonomial ((closeUp hS X).maslov g) ((closeUp hS X).alexander g)) = _
  rw [sum_signedMonomial_closeUp, hw _ (by simp), hw _ (by split_ifs <;> simp),
    hzero {if 2 ∈ S then 0 else 2} (by split_ifs <;> simp), add_zero, value]

end MarkedSlicedDiagram

end BorderedKnot

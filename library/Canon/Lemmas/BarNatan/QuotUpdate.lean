/-
Relations between families and results that descend to quotients.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation

/-!
# Operations on quotients given by relations

An operation with several arguments is sometimes known only as a relation between families of
arguments and results, the result being determined up to a relation.  This file shows that such
a relation defines an operation on the quotients as soon as it is compatible with the relations
one argument at a time.

## Main results

* `BarNatan.quot_mk_eq_of_update`: results of families with the same classes have the same
  class.
-/

namespace BarNatan

/-- A total relation `A` between families and results descends to quotients: if two results of
one family are related by `q`, and so are the results of two families that differ in one place
by a pair related by `r`, then results of families with the same classes have the same class. -/
theorem quot_mk_eq_of_update {d : ℕ} {α : Fin d → Type} {β : Type}
    {A : (∀ i, α i) → β → Prop} {r : ∀ i, α i → α i → Prop} {q : β → β → Prop}
    (hex : ∀ T, ∃ U, A T U) (hrefl : ∀ T U U', A T U → A T U' → q U U')
    (hstep : ∀ (G : ∀ j, α j) (i : Fin d) (V V' : α i) (U U' : β), r i V V' →
      A (Function.update G i V) U → A (Function.update G i V') U' → q U U')
    {T T' : ∀ i, α i} {U U' : β} (hU : A T U) (hU' : A T' U')
    (h : ∀ i, Quot.mk (r i) (T i) = Quot.mk (r i) (T' i)) :
    Quot.mk q U = Quot.mk q U' := by
  classical
  have upd : ∀ (G : ∀ j, α j) (i : Fin d) (V V' : α i), Relation.EqvGen (r i) V V' →
      ∀ U U', A (Function.update G i V) U → A (Function.update G i V') U' →
        Quot.mk q U = Quot.mk q U' := by
    intro G i V V' hVV'
    induction hVV' with
    | rel V V' hr => exact fun U U' hU hU' => Quot.sound (hstep G i V V' U U' hr hU hU')
    | refl V => exact fun U U' hU hU' => Quot.sound (hrefl _ U U' hU hU')
    | symm V V' _ ih => exact fun U U' hU hU' => (ih U' U hU' hU).symm
    | trans V W X _ _ ih ih' =>
      intro U U' hU hU'
      obtain ⟨U'', hU''⟩ := hex (Function.update G i W)
      exact (ih U U'' hU hU'').trans (ih' U'' U' hU'' hU')
  have key : ∀ (S : Finset (Fin d)) (W : β),
      A (fun j => if j ∈ S then T' j else T j) W → Quot.mk q W = Quot.mk q U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro W hW
      have h0 : (fun j => if j ∈ (∅ : Finset (Fin d)) then T' j else T j) = T :=
        funext fun j => by simp
      rw [h0] at hW
      exact Quot.sound (hrefl _ _ _ hW hU)
    | insert i S hi ih =>
      intro W hW
      have h1 : (fun j => if j ∈ insert i S then T' j else T j) =
          Function.update (fun j => if j ∈ S then T' j else T j) i (T' i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        · rw [Function.update_of_ne hj]
          simp [Finset.mem_insert, hj]
      have h2 : Function.update (fun j => if j ∈ S then T' j else T j) i (T i) =
          fun j => if j ∈ S then T' j else T j := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, if_neg hi]
        · rw [Function.update_of_ne hj]
      obtain ⟨W₀, hW₀⟩ := hex fun j => if j ∈ S then T' j else T j
      rw [h1] at hW
      have hW₀' := hW₀
      rw [← h2] at hW₀'
      exact (upd _ i _ _ (Quot.eqvGen_exact (h i).symm) _ _ hW hW₀').trans (ih W₀ hW₀)
  have h3 : (fun j => if j ∈ (Finset.univ : Finset (Fin d)) then T' j else T j) = T' :=
    funext fun j => if_pos (Finset.mem_univ j)
  have hU'' := hU'
  rw [← h3] at hU''
  exact (key Finset.univ U' hU'').symm

end BarNatan

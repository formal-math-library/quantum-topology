import Canon.Jacobi.TangleDiagram
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Function.Basic

/-!
# Reordering the legs at one site

The diagram obtained from a Jacobi diagram on a skeleton by listing the legs of one site in another
order.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The list `l` when it is a reordering of the legs of `D` at `s`, and the list of these legs
otherwise. -/
def reorder (D : TangleDiagram S) (s : S) (l : List D.L) : List D.L :=
  if l.Perm (D.legs s) then l else D.legs s

theorem reorder_perm (D : TangleDiagram S) (s : S) (l : List D.L) :
    (D.reorder s l).Perm (D.legs s) := by
  unfold reorder
  split_ifs with h
  · exact h
  · exact List.Perm.refl _

theorem reorder_of_perm (D : TangleDiagram S) {s : S} {l : List D.L} (h : l.Perm (D.legs s)) :
    D.reorder s l = l :=
  if_pos h

variable [DecidableEq S]

/-- The diagram in which the legs at the site `s` are listed in the order `l`, a reordering of the
list of the legs of `D` at `s`; the graph and the other sites are unchanged. A list that is no
reordering changes nothing. -/
def setLegs (D : TangleDiagram S) (s : S) (l : List D.L) : TangleDiagram S :=
  { D with
    legs := Function.update D.legs s (D.reorder s l)
    legs_nodup := fun t => by
      by_cases h : t = s
      · subst h
        rw [Function.update_self]
        exact (D.reorder_perm t l).nodup_iff.mpr (D.legs_nodup t)
      · rw [Function.update_of_ne h]
        exact D.legs_nodup t
    legs_disjoint := fun t u htu => by
      have key : ∀ r : S, ∀ x, x ∈ Function.update D.legs s (D.reorder s l) r ↔ x ∈ D.legs r := by
        intro r x
        by_cases h : r = s
        · subst h
          rw [Function.update_self]
          exact (D.reorder_perm r l).mem_iff
        · rw [Function.update_of_ne h]
      intro x hx hx'
      exact D.legs_disjoint t u htu ((key t x).mp hx) ((key u x).mp hx')
    legs_cover := fun x => by
      obtain ⟨t, ht⟩ := D.legs_cover x
      refine ⟨t, ?_⟩
      by_cases h : t = s
      · subst h
        rw [Function.update_self]
        exact (D.reorder_perm t l).mem_iff.mpr ht
      · rw [Function.update_of_ne h]
        exact ht }

end TangleDiagram

end Jacobi

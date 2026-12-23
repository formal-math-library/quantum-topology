/-
Two ends of a finite part of a forest.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Leaves of a finite part of a forest

A finite non-empty set of vertices of an acyclic graph in which each has a neighbour of the set
contains two vertices with only one: the ends of a longest path.

## Main results

* `SimpleGraph.IsAcyclic.exists_two_leaves`: two vertices with one neighbour in the set.
-/

namespace SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- **Two leaves.**  A finite non-empty set of vertices of an acyclic graph, each adjacent to one
of the set, has two members with only one neighbour in it. -/
theorem IsAcyclic.exists_two_leaves (hT : T.IsAcyclic) {s : Set V} (hs : s.Finite)
    (hne : s.Nonempty) (hadj : ∀ u ∈ s, ∃ w ∈ s, T.Adj u w) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ (∀ w ∈ s, ∀ w' ∈ s, T.Adj a w → T.Adj a w' → w = w') ∧
      ∀ w ∈ s, ∀ w' ∈ s, T.Adj b w → T.Adj b w' → w = w' := by
  classical
  have := hs.to_subtype
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hxy⟩ := hadj x hx
  have : Nonempty s := ⟨⟨x, hx⟩⟩
  set H := T.induce s
  have hH : H.IsAcyclic := hT.induce s
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have hadj' : H.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
  have hnil : ¬ p.Nil := fun hn => by
    have h := hmax _ _ hadj'.toWalk (Path.singleton hadj').2
    rw [show p.length = 0 from Walk.length_eq_zero_iff.2 hn] at h
    exact absurd h (by simp [Adj.toWalk])
  have hstart : ∀ w, H.Adj u w → w = p.snd := fun w hadj' => by
    apply hH.eq_snd_of_adj_start hp hadj'
    have : ¬ (p.cons hadj'.symm).IsPath := by grind [Walk.length_cons]
    grind [hp.cons]
  have hend : ∀ w, H.Adj v w → w = p.penultimate := fun w hadj' => by
    apply hH.eq_penultimate_of_adj_end hp hadj'
    have : ¬ (p.concat hadj').IsPath := by grind [Walk.length_concat]
    grind [hp.concat]
  refine ⟨u, u.2, v, v.2, fun h => hnil ?_, fun w hw w' hw' h h' => ?_, fun w hw w' hw' h h' => ?_⟩
  · exact hp.nil_iff_eq.2 (Subtype.ext h)
  · exact congrArg Subtype.val ((hstart ⟨w, hw⟩ h).trans (hstart ⟨w', hw'⟩ h').symm)
  · exact congrArg Subtype.val ((hend ⟨w, hw⟩ h).trans (hend ⟨w', hw'⟩ h').symm)

end SimpleGraph

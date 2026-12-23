/-
Extended arcs of two diagrams that agree outside a disc, matched by their first segments.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.OuterPoints

/-!
# Matched extended arcs

Two diagrams agree outside a disc, so before an arc of the first enters the disc it runs along a
segment of the second, after which an arc of the second enters.  This matches the extended arcs of
numberings of the arcs one to one.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_matchedArcs`.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.MovePlacement (EdgeChain IsArcIndex IsEntry nextEdge tail_nextEdge)

namespace FloerLinks.OnePigment.MoveWrithe

set_option maxSynthPendingDepth 3

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a : ℕ} {ε : ℝ}

/-- **The extended arcs match one to one by the ends of their first segments.** -/
theorem exists_matchedArcs (hA : AgreeOutside D D' U m) {L L' : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} {g' : Fin a → ℕ → Fin D'.numEdges}
    (hi : IsArcIndex D U L g) (hi' : IsArcIndex D' U L' g') {C : Fin a → EdgeChain D}
    {C' : Fin a → EdgeChain D'} (hC : ∀ i, IsExtendedArc D U ε (C i))
    (hC' : ∀ i, IsExtendedArc D' U ε (C' i)) (first : ∀ i, (C i).edge 1 = g i 0)
    (first' : ∀ i, (C' i).edge 1 = g' i 0) :
    ∃ σ : Fin a ≃ Fin a, ∀ i, D'.tail ((C' (σ i)).edge 0) = D.tail ((C i).edge 0) ∧
      D'.head ((C' (σ i)).edge 0) = D.head ((C i).edge 0) := by
  have hmatch : ∀ i, ∃ j, D'.tail ((C' j).edge 0) = D.tail ((C i).edge 0) ∧
      D'.head ((C' j).edge 0) = D.head ((C i).edge 0) := by
    intro i
    obtain ⟨e, he, ht, hh⟩ := exists_outer_eq hA (hC i).start_out
    have hnext := (C i).next 0 (by have := (hC i).three_le; omega)
    have hin : InDisc D' U (nextEdge D' e) := by
      by_contra hcon
      obtain ⟨f, hf, hft, -⟩ := exists_outer_eq hA.symm hcon
      rw [tail_nextEdge, hh, ← hnext] at hft
      exact hf (D.tail_injective hft ▸
        (hC i).inner 1 one_pos (by have := (hC i).three_le; omega))
    have hentry : IsEntry D' U (nextEdge D' e) := ⟨hin, fun e' he' => by
      rw [tail_nextEdge] at he'
      rwa [D'.head_injective he']⟩
    obtain ⟨j, l, hl, hgl⟩ := hi'.cover _ hin
    obtain rfl := hi'.eq_of_isEntry hl (hgl ▸ hentry)
    have hj : D'.head ((C' j).edge 0) = D'.head e := by
      rw [← (C' j).next 0 (by have := (hC' j).three_le; omega), first' j, hgl, tail_nextEdge]
    refine ⟨j, ?_, hj.trans hh⟩
    rw [D'.head_injective hj, ht]
  choose σ hσt hσh using hmatch
  have hσinj : Function.Injective σ := fun i j e => by
    have he : (C i).edge 0 = (C j).edge 0 :=
      D.head_injective (by rw [← hσh i, ← hσh j, e])
    have h3 := (hC i).three_le
    have h3' := (hC j).three_le
    have h₁ : (C i).edge 1 = (C j).edge 1 := D.tail_injective
      (by rw [(C i).next 0 (by omega), (C j).next 0 (by omega), he])
    rw [first, first] at h₁
    exact (hi.inj i j 0 (hi.length_pos i) 0 (hi.length_pos j) h₁).1
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσinj), fun i => ⟨hσt i, hσh i⟩⟩

end FloerLinks.OnePigment.MoveWrithe

end

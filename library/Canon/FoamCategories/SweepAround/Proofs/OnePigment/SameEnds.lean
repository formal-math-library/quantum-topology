/-
The arcs of a traced move begin and end alike on both sides.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.ArcTracks
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.MatchedArcs

/-!
# Arcs with the same ends

Along a move traced over a disc the arc that enters at a point leaves at one point on both sides:
the tracks of the extended arcs join the far ends.  So the arcs of both diagrams have numberings
in which they begin and end alike.

## Main results

* `FloerLinks.OnePigment.exists_alikeArcs`.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold
open FloerLinks.MovePlacement (IsArcIndex exists_isArcIndex)
open FloerLinks.OnePigment.MoveWrithe

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3

variable {U : Set (ℝ × ℝ)} {a : ℕ}

/-- **The arcs of a traced move have numberings that begin and end alike.** -/
theorem exists_alikeArcs {X Y : DrawnLink} {m k k' n : ℕ}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hA : AgreeOutside X.diagram Y.diagram U m) (hs : IsMoveShape X.diagram U m a k)
    (hs' : IsMoveShape Y.diagram U m a k') (hfam : IsDiscFamily X Y U Φ) :
    ∃ L g L' g', IsArcIndex (a := a) X.diagram U L g ∧ IsArcIndex (a := a) Y.diagram U L' g' ∧
      ∀ i, Y.diagram.tail (g' i 0) = X.diagram.tail (g i 0) ∧
        Y.diagram.head (g' i (L' i - 1)) = X.diagram.head (g i (L i - 1)) := by
  obtain ⟨ε, hcut, hcut'⟩ := exists_isCut X.diagram Y.diagram
  obtain ⟨γ, hg⟩ := exists_isSegmentLift X.draws
  obtain ⟨γ', hg'⟩ := exists_isSegmentLift Y.draws
  obtain ⟨L, g, hi⟩ := exists_isArcIndex hs
  obtain ⟨L', g', hi'⟩ := exists_isArcIndex hs'
  choose C hC hlen hedge using fun i => exists_extendedArc hi hcut i
  choose C' hC' hlen' hedge' using fun i => exists_extendedArc hi' hcut' i
  obtain ⟨σ, hσ⟩ := exists_matchedArcs hA hi hi' hC hC' (fun i => hedge i 0 (hi.length_pos i))
    (fun i => hedge' i 0 (hi'.length_pos i))
  refine ⟨L, g, fun i => L' (σ i), fun i => g' (σ i), hi, hi'.reindex σ,
    fun i => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [← hedge i 0 (hi.length_pos i), ← hedge' (σ i) 0 (hi'.length_pos _),
      (C' (σ i)).next 0 (by have := (hC' (σ i)).three_le; omega),
      (C i).next 0 (by have := (hC i).three_le; omega)]
    exact (hσ i).2
  · have hlast : ∀ {E : DrawnDiagram} {b : ℕ} {K : FloerLinks.MovePlacement.EdgeChain E}
        {h : ℕ → Fin E.numEdges}, K.length = b + 2 → (∀ j < b, K.edge (j + 1) = h j) → 0 < b →
        E.head (h (b - 1)) = E.tail (K.edge (K.length - 1)) := fun {E b K h} e he hb => by
      rw [← he (b - 1) (by omega), Nat.sub_add_cancel hb, ← K.next b (by omega), e]
      congr 2
    dsimp only
    rw [hlast (hlen i) (hedge i) (hi.length_pos i),
      hlast (hlen' (σ i)) (hedge' (σ i)) (hi'.length_pos _)]
    exact (hfam.exists_isArcTrack hA hg hg' hcut hcut' (hC i) (hC' (σ i)) (hσ i).1 (hσ i).2).2

end FloerLinks.OnePigment

end

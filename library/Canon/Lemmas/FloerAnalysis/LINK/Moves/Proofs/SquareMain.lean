/-
Every diagram placed at the frame of the torus reaches grid position.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.OffBend
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareNormalise

/-!
# Placed diagrams reach grid position

At a node on whose frontier the torus diagrams are placed, the first horizontal and the first
vertical grid circle are a bend; the axes of a placed diagram are first moved off it and then
brought to grid position in the square.

## Main results

* `FloerAnalysis.Link.exists_gridPosition_of_isPlacedFor`.
-/

open Set Function
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {N : SplittingNode M}
  {ι : AngleTorus → M.carrier} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}

/-- **Placed diagrams reach grid position.** -/
theorem exists_gridPosition_of_isPlacedFor (hι : IsTorusFrame N ι) {P : LinkPointed k}
    {e : P.D.Surface → M.carrier} (h : P.IsPlacedFor L comp N.middle.lowSide e) :
    ∃ (k' : ℕ) (Q : LinkPointed k') (comp' : Fin k' → Fin r)
      (L' : Knot.Link (𝓡 3) M.carrier r) (e' : Q.D.Surface → M.carrier)
      (π χ ρ : Equiv.Perm (Fin k')) (ξ η : Fin k' → ℂ → Q.D.Surface),
      LeadsTo ⟨k, P, comp⟩ ⟨k', Q, comp'⟩ ∧ L.IsotopicB L' ∧
      Q.IsPlacedFor L' comp' N.middle.lowSide e' ∧ IsGridPosition Q e' ι π χ ρ ξ η := by
  obtain ⟨-, -, -, -, hg⟩ := hι.exists_identification h.toIsPlaced
  obtain ⟨a, b, ha, hb, hanull, hbnull, -, hab, hmer⟩ := hι.exists_meridians h.toIsPlaced
  obtain ⟨himga, himgb, hca, hcb⟩ := hmer ⟨0, hg ▸ one_pos⟩
  obtain ⟨k₁, P₁, comp₁, L₁, e₁, π₁, ξ₁, η₁, hs₁, hL₁, hP₁, -, hξ₁, hη₁, hoffξ, hoffη⟩ :=
    h.exists_offBend ha hb hanull hbnull hab hca hcb
  rw [himga] at hoffξ
  rw [himgb] at hoffη
  obtain ⟨k', Q, comp', L', e', π, χ, ρ, ξ, η, hs, hL, hQ, hG⟩ :=
    exists_gridPosition hι hP₁ hξ₁ hη₁
      (by rw [image_union]; exact disjoint_union_left.2 ⟨hoffξ, hoffη⟩)
  exact ⟨k', Q, comp', L', e', π, χ, ρ, ξ, η, hs₁.trans hs, hL₁.trans hL, hQ, hG⟩

end FloerAnalysis.Link

end

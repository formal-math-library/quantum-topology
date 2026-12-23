/-
Saddle-related plane diagrams as closed braids that differ by one letter.
-/
import Canon.Lemmas.Diagram.SaddleBraid.ClosedBraids
import Canon.Lemmas.Diagram.SaddleBraid.Nondegenerate
import Canon.Lemmas.Diagram.SaddleBridge
import Canon.Lemmas.Grid.Concordance.MovieIncrements

/-!
# A saddle as one letter of a closed braid

The links of two plane diagrams that differ by a saddle are the closed braids of two words of
which one is the other with a further first letter, each component with its number: at every slot
the components of the two braids are curves with a common branch off the disc of the saddle.

## Main results

* `Diagram.PlaneDiagram.IsSaddleIn.exists_closedBraids`: the closed braids of a saddle.
-/

open scoped Manifold
open Metric

namespace Diagram

namespace PlaneDiagram

variable {m m' : ℕ} {D : PlaneDiagram m} {D' : PlaneDiagram m'} {x : EuclideanSpace ℝ (Fin 2)}
  {r : ℝ}

/-- **A saddle as one letter of a closed braid.**  The links of two plane diagrams that differ by
a saddle are the closed braids of two words of which one is the other with a further first
letter.  The slots are numbered by the components, the two numbers of every slot are curves with
a common branch off the disc, and one numbering factors through the other. -/
theorem IsSaddleIn.exists_closedBraids (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : D.IsDiagramOf L)
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (hL' : D'.IsDiagramOf L') :
    ∃ (s : ℕ) (w w' : List (Fin (s - 1) × Bool)) (i : Fin (s - 1)) (b : Bool)
      (f : Fin m → Fin s) (f' : Fin m' → Fin s)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m')
      (lab : Fin s → Fin m) (lab' : Fin s → Fin m'),
      (w' = (i, b) :: w ∨ w = (i, b) :: w') ∧
      Braid.IsClosedBraidFrom w f C ∧ C.IsotopicB L ∧
      Braid.IsClosedBraidFrom w' f' C' ∧ C'.IsotopicB L' ∧
      (∀ j, lab (f j) = j) ∧ (∀ k, lab (Braid.strandPerm w k) = lab k) ∧
      (∀ j, lab' (f' j) = j) ∧ (∀ k, lab' (Braid.strandPerm w' k) = lab' k) ∧
      (∀ k, D.SharesBranchOff D' x r (lab k) (lab' k)) ∧
      ((∃ π, lab' = π ∘ lab) ∨ ∃ π, lab = π ∘ lab') := by
  obtain ⟨Q, c, out, comp₀, par₀, comp₁, par₁, hm₀, ha₀, hm₁, ha₁, hsb, h1, h2⟩ :=
    exists_saddleCode_of_isSaddleIn h
  let n : Bool → ℕ := fun b => bif b then m' else m
  let Ds : ∀ b, PlaneDiagram (n b) := Bool.rec D D'
  let comp : ∀ b, Q.Dart → Fin (n b) := Bool.rec comp₀ comp₁
  let Ls : ∀ b, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n b) :=
    Bool.rec L L'
  have hQ : Q.IsSaddleCode c out comp Ls :=
    PD.IsSaddleMarking.isSaddleCode (D := Ds) (par := Bool.rec par₀ par₁)
      (Bool.rec hm₀ hm₁) (Bool.rec ha₀ ha₁) (Bool.rec hL hL')
  obtain ⟨Q', c', out', comp', hQ', hnd, hfwd, hbwd⟩ := hQ.exists_nondegenerate
  have hrange : ∀ b, Set.range (comp' b) = Set.range (comp b) := fun b => by
    ext y
    constructor <;> rintro ⟨d, rfl⟩
    · obtain ⟨d', hd'⟩ := hfwd d
      exact ⟨d', (hd' b).symm⟩
    · obtain ⟨d', hd'⟩ := hbwd d
      exact ⟨d', hd' b⟩
  obtain ⟨β, hβ⟩ := exists_equiv_sameBranch hm₀.free hm₁.free h1 h2
  obtain ⟨s, w, w', i, b, f, f', C, C', lab, lab', hw, hC, hiC, hC', hiC', hf, hp, hf', hp',
      hlab⟩ := hQ'.exists_closedBraids hnd
    ((Equiv.subtypeEquivRight fun j => by
      rw [hrange]; exact hm₀.notMem_range_comp_iff ha₀ j).trans
      (β.trans (Equiv.subtypeEquivRight fun j => by
        rw [hrange]; exact (hm₁.notMem_range_comp_iff ha₁ j).symm)))
  have hshare : ∀ k, D.SharesBranchOff D' x r (lab k) (lab' k) := fun k => by
    rcases hlab k with ⟨d', h₀, h₁⟩ | ⟨hx, he⟩
    · obtain ⟨d, hd⟩ := hfwd d'
      rw [← h₀, ← h₁, hd false, hd true]
      refine ⟨par₀ d, par₁ d, ?_, hsb d⟩
      by_cases hdc : d.1 = c
      · obtain ⟨c'', j⟩ := d
        obtain rfl : c'' = c := hdc
        intro hball
        exact (mem_ball.1 hball).ne (mem_sphere.1 (hm₀.mem_sphere j))
      · exact fun hball => hm₀.free _ (hm₀.mem_crossings hdc) (ball_subset_closedBall hball)
    · rw [hrange] at hx
      have hx' := (hm₀.notMem_range_comp_iff ha₀ (lab k)).1 hx
      obtain ⟨u, v, huv⟩ := hβ ⟨lab k, hx'⟩
      exact ⟨u, v, fun hball => hx'.2 u (ball_subset_closedBall hball), he ▸ huv⟩
  refine ⟨s, w, w', i, b, f, f', C, C', lab, lab', hw, hC, hiC, hC', hiC', hf, hp, hf', hp',
    hshare, ?_⟩
  rcases IsSaddleIn.sharesBranchOff_eq_or h with ⟨-, π, -, hπ⟩ | ⟨-, π, -, hπ⟩
  · exact Or.inl ⟨π, funext fun k => ((hπ _ _).1 (hshare k)).symm⟩
  · exact Or.inr ⟨π, funext fun k => ((hπ _ _).1 (hshare k)).symm⟩

end PlaneDiagram

end Diagram

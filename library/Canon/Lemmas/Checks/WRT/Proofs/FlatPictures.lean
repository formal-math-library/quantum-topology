/-
Flat pictures of diagrams are drawn along the matchings of the diagrams.
-/
import Canon.Lemmas.Checks.WRT.Proofs.NaturalPictures
import Canon.Lemmas.Checks.WRT.Proofs.StraightPictures

/-!
# Flat pictures of diagrams are drawn

A flat picture of a diagram in the square is the picture of bands along a drawing of the matching of
the diagram, for all levels of the strip that stay near the edges outside the middle part.

## Main results

* `WRT.IsFlatDiagram.exists_flatPicture`: the drawing.
-/

noncomputable section

open GilmerMasbaum FurtherTheorems.GraphLikeBasis Set Skein
open TemperleyLiebB (Diagram)

namespace WRT

variable {n : ℕ} {D : Diagram n n} {B : Set (ℝ × ℝ)}

/-- **Flat pictures are drawn.**  A flat picture of a diagram consists of the bands along a drawing
of the matching of the diagram, read at levels which stay near the edges outside the middle part. -/
theorem IsFlatDiagram.exists_flatPicture (hB : IsFlatDiagram D B) :
    ∃ η > 0, ∀ θ : ℝ → ℝ, IsPictureLevels θ 1 → (∀ v ∈ Icc (-24 : ℝ) (-2), 1 - η < θ v) →
      (∀ v ∈ Icc (9 : ℝ) 24, θ v < η) →
      ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ) (T : Set (ℝ × ℝ)),
        IsFlatPicture n n (stripLines n n T) b a ∧ IsDrawing (Diagram.toMatching D) 0 T ∧
        (fun p => ((p.1 - 3) / (3 / 2), θ p.2)) '' (bandSet b ∪ arcSet a) = B := by
  obtain ⟨m, a, δ, hδ, hp, hset, hend⟩ := hB.exists_straightEnds
  exact Checks.ColouredGraphs.exists_flatPicture_of_straight hB hδ hp hset hend

end WRT

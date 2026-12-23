/-
Statements: explicit upper bounds on the number of Reidemeister moves between diagrams of a link.
-/
import Canon.Diagram.MoveBound
import Canon.Diagram.PlaneConnected
import Canon.Diagram.PlaneIsotopy
import Canon.Diagram.PlaneMoves
import Canon.Diagram.Projection
import Canon.Knot.Standard

/-!
# Upper bounds on the number of Reidemeister moves

Two diagrams of the same link are joined by a sequence of Reidemeister moves.  The theorems stated
here bound the length of such a sequence by an explicit function of the numbers of crossings: a
tower of exponentials for arbitrary links, and a polynomial for diagrams of the unknot.

A sequence of moves is a finite family of diagrams `E 0, …, E m` in which each diagram is obtained
from the one before by `Diagram.PlaneDiagram.ReidemeisterStep`: one move, with an isotopy of the
plane before and after it.  Plane diagrams are parametrized, so their components are directed, and
the moves and the isotopies keep the directions.  The last diagram of the sequence is the second
given diagram up to `Diagram.PlaneDiagram.PlaneIsotopic` for oriented links, and up to
`Diagram.PlaneDiagram.UnorientedPlaneIsotopic`, which disregards the directions, for unoriented
links.
-/

open scoped Manifold

namespace Diagram

/-- **The upper bound of Coward and Lackenby on Reidemeister moves.**  Let `D₁` and `D₂` be
connected diagrams of the links `L₁` and `L₂` in `ℝ³`, let `n` be the sum of their numbers of
crossings, and suppose `n > 0`.

* If `L₁` and `L₂` are the same oriented link, then `D₂` is obtained from `D₁` by a sequence of at
  most `exp^(c ^ n) (n)` Reidemeister moves, where `c = 10 ^ 1000000` and `exp^(k)` is the `k`-fold
  iterate of `x ↦ 2 ^ x`: there are `m ≤ exp^(c ^ n) (n)` and diagrams `E 0 = D₁, E 1, …, E m`, each
  obtained from the one before by one Reidemeister move, such that `E m` is plane isotopic to
  `D₂`.  All the diagrams are directed and the moves and the plane isotopies keep the directions.
* If `L₁` and `L₂` are the same unoriented link, the same holds with `E m` plane isotopic to `D₂`
  as a diagram without directions.

Catalogue: qt-thm-coward-lackenby-upper-bound-on-reidemeister-moves
First proved or stated (we believe): Coward, Lackenby (2011), An upper bound on Reidemeister moves. -/
theorem reidemeisterMoves_le_iteratedExp {k : ℕ}
    (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D₁ D₂ : PlaneDiagram k) (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂)
    (hc₁ : D₁.IsConnected) (hc₂ : D₂.IsConnected) (n : ℕ)
    (hn : D₁.crossingNumber + D₂.crossingNumber = n) (hpos : 0 < n) :
    (L₁.Equivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic D₂) ∧
    (L₁.UnorientedEquivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).UnorientedPlaneIsotopic D₂) := sorry

/-- **Lackenby's polynomial upper bound on Reidemeister moves for the unknot.**  Let `D` be a
diagram of the unknot with `c` crossings.  Then there are `n ≤ (236 c) ^ 11` and diagrams
`D = E 0, E 1, …, E n`, each obtained from the one before by one Reidemeister move (with an isotopy
of the plane before and after the move), such that `E n` is a trivial diagram and none of the
diagrams has more than `(7 c) ^ 2` crossings.

Catalogue: qt-thm-lackenby-polynomial-bound-on-reidemeister-moves-for-the-unknot
First proved or stated (we believe): Lackenby (2015), A polynomial upper bound on Reidemeister moves. -/
theorem reidemeisterMoves_unknot_le (c : ℕ) (D : PlaneDiagram 1) (hD : D.IsDiagramOf Knot.unknot)
    (hc : D.crossingNumber = c) :
    ∃ n ≤ (236 * c) ^ 11, ∃ E : Fin (n + 1) → PlaneDiagram 1, E 0 = D ∧
      (∀ i : Fin n, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧ (E (Fin.last n)).IsTrivial ∧
      ∀ i, (E i).crossingNumber ≤ (7 * c) ^ 2 := sorry

end Diagram

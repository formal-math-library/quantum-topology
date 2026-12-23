/-
The values of tangle diagrams with one piece.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# Tangle diagrams with one piece

The value of a cap, a cup or a crossing between two more strands is the value of the piece at the
second place, composed with the unit.

## Main results

* `CautisKamnitzer.TangleDiagram.evaluate_piece`
-/

universe w

namespace CautisKamnitzer.TangleDiagram

open Diagram.Layered (Piece)

/-- **The values of a cap, a cup and a crossing between two more strands.** -/
theorem evaluate_piece {K : ℕ → ℕ → Sort w} (one : ∀ k, K k k)
    (conv : ∀ {a b c}, K b c → K a b → K a c) (cap : ∀ k, Fin (k + 1) → K k (k + 2))
    (cup : ∀ k, Fin (k + 1) → K (k + 2) k) (cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2))
    (a b x y o : Bool) :
    evaluate one conv cap cup cross (u := [a, !x, x, b]) (v := [a, b])
      ⟨[([a], Piece.cap x, [b])], rfl, rfl⟩ = conv (cap 2 1) (one 2) ∧
    evaluate one conv cap cup cross (u := [a, b]) (v := [a, x, !x, b])
      ⟨[([a], Piece.cup x, [b])], rfl, rfl⟩ = conv (cup 2 1) (one 4) ∧
    evaluate one conv cap cup cross (u := [a, x, y, b]) (v := [a, y, x, b])
      ⟨[([a], Piece.cross x y o, [b])], rfl, rfl⟩ =
        conv (cross (crossingType x y o) 2 1) (one 4) :=
  ⟨rfl, rfl, rfl⟩

end CautisKamnitzer.TangleDiagram

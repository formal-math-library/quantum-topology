/-
Knight-move decompositions of bigraded vector spaces.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi

/-!
# Knight-move decompositions

The Knight Move Conjecture of Bar-Natan, Garoufalidis and Khovanov says that the rational
Khovanov homology of a knot is built from one pawn move, two lines in the bidegrees `(0, s - 1)`
and `(0, s + 1)`, and finitely many knight moves, pairs of lines in bidegrees `(a, b)` and
`(a + 1, b + 4)`.  In the conjecture `s` is Rasmussen's invariant of the knot.  This file
defines the property of a bigraded vector space for a given `s`.

## Main definitions

* `KhovanovB.IsKnightMoveDecomposable F s V`: the family `V` has such a decomposition with
  the pawn move at `s`.
-/

namespace KhovanovB

/-- The bidegree of each line of the sum of a pawn move at `s` and the knight moves that start at
`a k`: the two lines of the pawn move are `(0, s - 1)` and `(0, s + 1)`, and those of the knight
move `k` are `a k` and `a k + (1, 4)`. -/
def knightMoveBidegree {n : ℕ} (s : ℤ) (a : Fin n → ℤ × ℤ) :
    Fin 2 ⊕ Fin n × Fin 2 → ℤ × ℤ :=
  Sum.elim ![(0, s - 1), (0, s + 1)] fun p => a p.1 + ![(0, 0), (1, 4)] p.2

/-- A bigraded vector space `V` over `F` is knight-move decomposable at the integer `s` when, for
some finite family of bidegrees `a k`, it is isomorphic as a bigraded space to the direct sum
of one pawn move `F(0, s - 1) ⊕ F(0, s + 1)` and the knight moves
`F(a k) ⊕ F(a k + (1, 4))`: in every bidegree it is the space with one coordinate for each of
these lines that sits there.  The Knight Move Conjecture says that the rational Khovanov homology
of a knot is decomposable at Rasmussen's invariant of the knot.

See more: manolescu-marengon-knight-move-conjecture p.3
Convention: the bidegree is (homological, quantum); the predicate is of any bigraded space at a given integer s, the conjecture being its case of Khovanov homology at s = s(K); the family may be empty and may repeat; any field of coefficients. -/
def IsKnightMoveDecomposable (F : Type*) [Field F] (s : ℤ) (V : ℤ → ℤ → Type*)
    [∀ h q, AddCommGroup (V h q)] [∀ h q, Module F (V h q)] : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℤ × ℤ), ∀ h q,
    Nonempty (V h q ≃ₗ[F] ({x // knightMoveBidegree s a x = (h, q)} → F))

end KhovanovB

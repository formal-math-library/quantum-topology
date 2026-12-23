/-
The third Reidemeister move keeps a code planar.
-/
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveComponents

/-!
# The third Reidemeister move and planarity

Moving a strand across a triangular face of a code does not change the number of faces nor the
number of connected pieces, so it carries planar codes to planar codes
(`Diagram.PD.FlipsTriangle.isPlanar_iff`).  The counting is done on the arcs alone in
`Canon.Lemmas.Diagram.TriangleFlipRaw`.
-/

namespace Diagram

namespace PD

open CombinatorialMapB

variable {D : PD} {a b c : D.Dart}

/-- Moving a strand across a triangle does not change the number of faces. -/
theorem numFaces_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c) (h3 : D.edge (D.rot c) = a) :
    (D.flipTriangle a b c).numFaces = D.numFaces := by
  unfold numFaces
  refine numCycles_eq_of_flip hab hbc hac h1 h2 h3 (D.rotPerm * D.edgePerm)
    ((D.flipTriangle a b c).rotPerm * (D.flipTriangle a b c).edgePerm) (fun d => rfl) fun d => ?_
  rw [Equiv.Perm.mul_apply, edgePerm_apply, rotPerm_apply, flipTriangle_edge hab hbc hac h1 h2 h3]
  rfl

/-- Moving a strand across a triangle does not change the number of connected pieces. -/
theorem numPieces_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c) (h3 : D.edge (D.rot c) = a) :
    (D.flipTriangle a b c).numPieces = D.numPieces := by
  rw [← numOrbits_rotPerm_edgePerm, ← numOrbits_rotPerm_edgePerm, numOrbits_pair, numOrbits_pair]
  have key := sameCycle_sup_eq_of_flip hab hbc hac h1 h2 h3 D.rotPerm D.edgePerm
    (D.flipTriangle a b c).rotPerm (D.flipTriangle a b c).edgePerm (fun d => rfl) (fun d => rfl)
    (fun d => rfl) (fun d => by rw [edgePerm_apply, flipTriangle_edge hab hbc hac h1 h2 h3])
  exact congrArg (fun S : Setoid D.Dart => Nat.card (Quotient S)) key

/-- Moving a strand across a triangle carries planar codes to planar codes, and back. -/
theorem isPlanar_flipTriangle_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c) (h3 : D.edge (D.rot c) = a) :
    (D.flipTriangle a b c).IsPlanar ↔ D.IsPlanar := by
  unfold IsPlanar
  rw [numFaces_flipTriangle hab hbc hac h1 h2 h3, numPieces_flipTriangle hab hbc hac h1 h2 h3]

/-- **The third Reidemeister move and planarity.**  If two codes differ by moving a strand across
a triangular face, one is planar exactly when the other is. -/
theorem FlipsTriangle.isPlanar_iff {D D' : PD} (h : D.FlipsTriangle D') :
    D.IsPlanar ↔ D'.IsPlanar := by
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, -, hiso⟩ := flipsTriangle_iff.1 h
  rw [← Iso.isPlanar_iff hiso, isPlanar_flipTriangle_iff hab hbc hac h1 h2 h3]

/-- The third Reidemeister move keeps planarity. -/
theorem IsOmega3.isPlanar_iff {D D' : PD} (h : D.IsOmega3 D') : D.IsPlanar ↔ D'.IsPlanar := by
  rcases h with h | h
  · exact h.isPlanar_iff
  · exact h.isPlanar_iff.symm

/-- An oriented third Reidemeister move keeps planarity. -/
theorem IsOrientedMove.isPlanar_iff_of_triangle {τ : Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : IsOrientedMove (.inr (.inr τ)) X Y) :
    X.1.IsPlanar ↔ Y.1.IsPlanar := by
  obtain ⟨tm, tb, mb⟩ := τ
  obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3, -, -, -, -, -, hiso⟩ := flipsOrientedTriangle_iff.1 h
  rw [← Iso.isPlanar_iff hiso.iso, isPlanar_flipTriangle_iff hab hbc hac h1 h2 h3]

end PD

end Diagram

/-
Glued pieces: type D structures whose handles match whole pieces of the corners.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Corners

/-!
# Glued pieces

The normal form reached before cutting into bands: finitely many handle pieces, each a block of
parallel strands through one of the two handles, every end of a piece joined inside the square to
exactly one end of a piece on another side by an invertible gluing matrix.

## Main definitions

* `BorderedFloer.CurveClassification.GluedPieces`: the combinatorial data with gluing matrices.
* `BorderedFloer.CurveClassification.GluedPieces.IsDefined`: a type D structure on the strands of
  the pieces has this data as its matrix on corners.
-/

namespace BorderedFloer.CurveClassification

/-- Handle pieces with their widths, a matching of their ends that changes sides and the gluing
matrices along it. -/
structure GluedPieces where
  /-- The pieces. -/
  Piece : Type
  [fintype : Fintype Piece]
  [decidableEq : DecidableEq Piece]
  /-- The handle of a piece: its idempotent. -/
  idem : Piece → ZMod 2
  /-- The number of strands. -/
  width : Piece → ℕ
  /-- No piece is empty. -/
  width_pos : ∀ h, 0 < width h
  /-- The matching of ends: `false` for the side below two, `true` for the opposite one. -/
  arc : Piece × Bool → Piece × Bool
  /-- The matching is an involution. -/
  arc_arc : ∀ e, arc (arc e) = e
  /-- The gluing from the strands of an end to those of its partner. -/
  glue : ∀ e : Piece × Bool, Matrix (Fin (width e.1)) (Fin (width (arc e).1)) (ZMod 2)
  /-- The gluing back is the inverse. -/
  glue_mul_glue : ∀ e i j, ∑ l, glue e i l *
      (glue (arc e) l (Fin.cast (by rw [arc_arc]) j)) = (1 : Matrix _ _ (ZMod 2)) i j

namespace GluedPieces

variable (P : GluedPieces)

instance : Fintype P.Piece := P.fintype

instance : DecidableEq P.Piece := P.decidableEq

/-- The side of an end of a piece. -/
def side (e : P.Piece × Bool) : Fin 4 :=
  if P.idem e.1 = 0 then (if e.2 then 2 else 0) else (if e.2 then 3 else 1)

/-- The side of an end has the parity of its handle. -/
theorem sideIdem_side (e : P.Piece × Bool) : sideIdem (P.side e) = P.idem e.1 := by
  obtain ⟨h, b⟩ := e
  have : ∀ z : ZMod 2,
      sideIdem (if z = 0 then (if b then 2 else 0) else (if b then 3 else 1)) = z := by
    cases b <;> decide
  exact this _

/-- The strands of all the pieces, the generators of the type D structure. -/
abbrev Strand : Type :=
  (h : P.Piece) × Fin (P.width h)

/-- The entry of the matrix on corners between two strands with chosen ends. -/
def entry (x : P.Strand) (b : Bool) (y : P.Strand) (b' : Bool) : ZMod 2 :=
  if h : P.arc (x.1, b) = (y.1, b') ∧ P.side (x.1, b) < P.side (y.1, b') then
    P.glue (x.1, b) x.2 (Fin.cast (by rw [h.1]) y.2)
  else 0

/-- The type D structure is the one of the glued pieces: its idempotents are those of the handles
and its entries between corners are the gluing matrices along the arcs, running upwards. -/
def IsDefined (N : TypeD P.Strand) : Prop :=
  (∀ x, N.idem x = P.idem x.1) ∧
    ∀ x b y b', (N.δ x y).1 (P.side (x.1, b)) (P.side (y.1, b')) = P.entry x b y b'

/-- Every arc joins two different sides. -/
def ChangesSides : Prop :=
  ∀ e, P.side (P.arc e) ≠ P.side e

end GluedPieces

end BorderedFloer.CurveClassification

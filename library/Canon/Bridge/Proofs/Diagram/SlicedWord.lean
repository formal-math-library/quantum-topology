import Canon.Bridge.Proofs.Diagram.SlicedDirections
import Canon.Other.Proofs.Knot.Tangle.StrandTrace

/-!
# The slices of a directed sliced word

A word of rows of elementary pieces, read from the bottom row up and in each row from the right,
gives a word of slices with one event each: vertical strands give no slice. The lines between
two pieces are lists of points of the lines between the rows.

## Main definitions

* `Diagram.Sliced.Piece`: a piece with its row and the pieces on its two sides.
* `Diagram.Sliced.wordPieces`: the pieces of a word in the order of reading.
* `Diagram.Sliced.toSlices`: the slices of a word for given directions at the points.

## Main results

* `Diagram.Sliced.isPieceChain_wordPieces`: the lines below and above consecutive pieces fit.
* `Diagram.Sliced.isPath_toSlices`: the slices of a consistently directed word compose.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle

/-- A piece of a word: its row, the pieces of the row on its left, its kind, and those on its
right. -/
structure Piece where
  /-- The number of the row. -/
  row : ℕ
  /-- The pieces on the left. -/
  left : List Elementary
  /-- The kind of the piece. -/
  kind : Elementary
  /-- The pieces on the right. -/
  right : List Elementary

namespace Piece

variable {κ : Type*} (P : Piece)

/-- The row and the place in the row, which identify the piece. -/
def key : ℕ × ℕ := (P.row, P.left.length)

/-- The point of a lower end, the point `(r, q)` lying on the line above the row `r`. -/
def lowerPoint (a : ℕ) : ℕ × ℕ := (P.row + 1, simpleEnds P.left false + a)

/-- The point of an upper end. -/
def upperPoint (a : ℕ) : ℕ × ℕ := (P.row, simpleEnds P.left true + a)

/-- The points left of the piece while it is read: below the pieces on its left. -/
def leftPoints : List (ℕ × ℕ) :=
  (List.range (simpleEnds P.left false)).map fun q => (P.row + 1, q)

/-- The points right of the piece while it is read: above the pieces on its right. -/
def rightPoints : List (ℕ × ℕ) :=
  (List.range (simpleEnds P.right true)).map fun q =>
    (P.row, simpleEnds (P.left ++ [P.kind]) true + q)

/-- The line before the piece is read. -/
def below : List (ℕ × ℕ) :=
  P.leftPoints ++ ((List.range (P.kind.ends false)).map P.lowerPoint ++ P.rightPoints)

/-- The line after the piece has been read. -/
def above : List (ℕ × ℕ) :=
  P.leftPoints ++ ((List.range (P.kind.ends true)).map P.upperPoint ++ P.rightPoints)

/-- Directions at the points fit the piece: they continue along vertical strands and crossings
and turn round at extrema. -/
def Oriented (dir : ℕ × ℕ → TangleEnd κ) : Prop :=
  match P.kind with
  | .id => dir (P.lowerPoint 0) = dir (P.upperPoint 0)
  | .crossPos => dir (P.lowerPoint 0) = dir (P.upperPoint 1) ∧
      dir (P.lowerPoint 1) = dir (P.upperPoint 0)
  | .crossNeg => dir (P.lowerPoint 0) = dir (P.upperPoint 1) ∧
      dir (P.lowerPoint 1) = dir (P.upperPoint 0)
  | .max => dir (P.lowerPoint 1) = (dir (P.lowerPoint 0)).flip
  | .min => dir (P.upperPoint 1) = (dir (P.upperPoint 0)).flip

/-- The event of a piece, when it has one. -/
def gen (dir : ℕ × ℕ → TangleEnd κ) : Option (Generator κ (NoCoupon κ)) :=
  match P.kind with
  | .id => none
  | .crossPos => some (.crossing (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) true)
  | .crossNeg => some (.crossing (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) false)
  | .max => some (.cap (dir (P.lowerPoint 0)))
  | .min => some (.cup (dir (P.upperPoint 0)))

/-- The slices of a piece: none for a vertical strand, one otherwise. -/
def slices (dir : ℕ × ℕ → TangleEnd κ) : List (Slice κ (NoCoupon κ)) :=
  (P.gen dir).toList.map fun g => ⟨P.leftPoints.map dir, g, P.rightPoints.map dir⟩

/-- The slices of a piece lead from the line below it to the line above it. -/
theorem isPath_slices {dir : ℕ × ℕ → TangleEnd κ} (h : P.Oriented dir) :
    IsPath (P.below.map dir) (P.slices dir) (P.above.map dir) := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;>
    simp only [Oriented, slices, gen, Option.toList_some, Option.toList_none, List.map_cons,
      List.map_nil, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, below, above,
      Elementary.ends, List.range_succ, List.range_zero, List.nil_append, List.map_append,
      List.cons_append, true_and] at h ⊢ <;>
    simp [h]

/-- A piece of the word `w`. -/
def Mem (w : List (List Elementary)) : Prop :=
  w[P.row]? = some (P.left ++ P.kind :: P.right)

end Piece

/-- Consecutive pieces are read on fitting lines. -/
def IsPieceChain : List (ℕ × ℕ) → List Piece → List (ℕ × ℕ) → Prop
  | L, [], L' => L = L'
  | L, P :: l, L' => P.below = L ∧ IsPieceChain P.above l L'

/-- Chains of pieces compose. -/
theorem IsPieceChain.append {L M N : List (ℕ × ℕ)} {l l' : List Piece}
    (h : IsPieceChain L l M) (h' : IsPieceChain M l' N) : IsPieceChain L (l ++ l') N := by
  induction l generalizing L with
  | nil => exact (show L = M from h) ▸ h'
  | cons P l ih => exact ⟨h.1, ih h.2⟩

/-- The pieces `s` of the row `j`, after the pieces `s₁`, from the right to the left. -/
def rowPieces (j : ℕ) : List Elementary → List Elementary → List Piece
  | _, [] => []
  | s₁, e :: s => rowPieces j (s₁ ++ [e]) s ++ [⟨j, s₁, e, s⟩]

/-- The pieces of the rows of a word, the first of them being the row number `j`, from the
bottom row up. -/
def wordPieces : ℕ → List (List Elementary) → List Piece
  | _, [] => []
  | j, s :: w => wordPieces (j + 1) w ++ rowPieces j [] s

/-- The `k` points of the line above the row `r`. -/
def linePoints (r k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun q => (r, q)

/-- The points of a longer initial part of a line split off the last ones. -/
theorem linePoints_add (r a b : ℕ) :
    linePoints r (a + b) = linePoints r a ++ (List.range b).map fun q => (r, a + q) := by
  simp [linePoints, List.range_add, List.map_map, Function.comp_def]

/-- The pieces of a row lead from the line below it to the line above it, beside the pieces
already passed. -/
theorem isPieceChain_rowPieces (j : ℕ) (s₁ s : List Elementary) :
    IsPieceChain (linePoints (j + 1) (simpleEnds (s₁ ++ s) false)) (rowPieces j s₁ s)
      (linePoints (j + 1) (simpleEnds s₁ false) ++
        (List.range (simpleEnds s true)).map fun q => (j, simpleEnds s₁ true + q)) := by
  induction s generalizing s₁ with
  | nil => simp [rowPieces, IsPieceChain, simpleEnds]
  | cons e s ih =>
    have h1 : s₁ ++ e :: s = (s₁ ++ [e]) ++ s := by simp
    rw [h1]
    refine (ih (s₁ ++ [e])).append (show IsPieceChain _ [_] _ from ⟨?_, ?_⟩)
    · rw [show simpleEnds (s₁ ++ [e]) false = simpleEnds s₁ false + e.ends false by
        simp [simpleEnds], linePoints_add]
      simp [Piece.below, Piece.leftPoints, Piece.lowerPoint, Piece.rightPoints, linePoints]
    · show _ = _
      rw [show simpleEnds (e :: s) true = e.ends true + simpleEnds s true by simp [simpleEnds],
        List.range_add]
      simp [Piece.above, Piece.leftPoints, Piece.upperPoint, Piece.rightPoints, linePoints,
        List.map_map, Function.comp_def, simpleEnds, Nat.add_assoc]

/-- The pieces of a sliced word lead from its bottom line to its top line. -/
theorem isPieceChain_wordPieces : ∀ (w : List (List Elementary)) (j b t : ℕ), IsSliced w b t →
    IsPieceChain (linePoints (j + w.length) b) (wordPieces j w) (linePoints j t)
  | [], j, b, t, h => by simp [wordPieces, IsPieceChain, show b = t from h]
  | s :: w, j, b, t, h => by
    have hlen : j + (s :: w).length = j + 1 + w.length := by simp; omega
    rw [hlen]
    refine (isPieceChain_wordPieces w (j + 1) b _ h.2).append ?_
    have := isPieceChain_rowPieces j [] s
    rw [show simpleEnds s true = t from h.1] at this
    simpa [linePoints, simpleEnds] using this

/-- A piece of a row comes from a splitting of the row. -/
theorem mem_rowPieces {j : ℕ} {s₁ s : List Elementary} {P : Piece} (h : P ∈ rowPieces j s₁ s) :
    P.row = j ∧ P.left ++ P.kind :: P.right = s₁ ++ s ∧ s₁.length ≤ P.left.length := by
  induction s generalizing s₁ with
  | nil => simp [rowPieces] at h
  | cons e s ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨h1, by simpa using h2, ?_⟩
      simp at h3
      omega
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨rfl, rfl, le_rfl⟩

/-- The pieces read are pieces of the word. -/
theorem mem_wordPieces {w : List (List Elementary)} {j : ℕ} {P : Piece}
    (h : P ∈ wordPieces j w) :
    j ≤ P.row ∧ w[P.row - j]? = some (P.left ++ P.kind :: P.right) := by
  induction w generalizing j with
  | nil => simp [wordPieces] at h
  | cons s w ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, ?_⟩
      rw [show P.row - j = (P.row - (j + 1)) + 1 by omega, List.getElem?_cons_succ, h2]
    · obtain ⟨rfl, h2, -⟩ := mem_rowPieces h
      simpa using h2.symm

/-- The pieces of a word are pieces of it. -/
theorem mem_of_mem_wordPieces {w : List (List Elementary)} {P : Piece}
    (h : P ∈ wordPieces 0 w) : P.Mem w := by
  simpa [Piece.Mem] using (mem_wordPieces h).2

/-- The pieces of a row are read in distinct places. -/
theorem nodup_key_rowPieces (j : ℕ) (s₁ s : List Elementary) :
    ((rowPieces j s₁ s).map Piece.key).Nodup := by
  induction s generalizing s₁ with
  | nil => simp [rowPieces]
  | cons e s ih =>
    rw [rowPieces, List.map_append, List.map_cons, List.map_nil]
    refine List.Nodup.append (ih _) (List.nodup_singleton _) fun x hx hx' => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, -, h3⟩ := mem_rowPieces hP
    simp [Piece.key] at hx' h3
    omega

/-- No piece is read twice. -/
theorem nodup_key_wordPieces (w : List (List Elementary)) (j : ℕ) :
    ((wordPieces j w).map Piece.key).Nodup := by
  induction w generalizing j with
  | nil => simp [wordPieces]
  | cons s w ih =>
    rw [wordPieces, List.map_append]
    refine List.Nodup.append (ih _) (nodup_key_rowPieces _ _ _) fun x hx hx' => ?_
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    obtain ⟨Q, hQ, hQP⟩ := List.mem_map.1 hx'
    have h1 := (mem_wordPieces hP).1
    have h2 := (mem_rowPieces hQ).1
    simp only [Piece.key, Prod.mk.injEq] at hQP
    omega

/-- Every piece of a row is read. -/
theorem mem_rowPieces_of_append (j : ℕ) (s₀ s₁ : List Elementary) (e : Elementary)
    (s₂ : List Elementary) :
    (⟨j, s₀ ++ s₁, e, s₂⟩ : Piece) ∈ rowPieces j s₀ (s₁ ++ e :: s₂) := by
  induction s₁ generalizing s₀ with
  | nil => simp [rowPieces]
  | cons d s₁ ih =>
    refine List.mem_append_left _ ?_
    simpa using ih (s₀ ++ [d])

/-- Every piece of a word is read. -/
theorem mem_wordPieces_of_getElem? {w : List (List Elementary)} {j i : ℕ}
    {s₁ s₂ : List Elementary} {e : Elementary} (h : w[i]? = some (s₁ ++ e :: s₂)) :
    (⟨j + i, s₁, e, s₂⟩ : Piece) ∈ wordPieces j w := by
  induction w generalizing j i with
  | nil => simp at h
  | cons s w ih =>
    cases i with
    | zero =>
      obtain rfl : s = s₁ ++ e :: s₂ := by simpa using h
      exact List.mem_append_right _ (by simpa using mem_rowPieces_of_append j [] s₁ e s₂)
    | succ i =>
      refine List.mem_append_left _ ?_
      have := ih (j := j + 1) (i := i) (by simpa using h)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-- The slices of a word for given directions at the points, from the bottom up. -/
def toSlices {κ : Type*} (dir : ℕ × ℕ → TangleEnd κ) (l : List Piece) :
    List (Slice κ (NoCoupon κ)) :=
  l.flatMap fun P => P.slices dir

/-- The slices of a chain of directed pieces compose. -/
theorem isPath_toSlices {κ : Type*} {dir : ℕ × ℕ → TangleEnd κ} : ∀ {L L' : List (ℕ × ℕ)} {l : List Piece},
    IsPieceChain L l L' → (∀ P ∈ l, P.Oriented dir) →
      IsPath (L.map dir) (toSlices dir l) (L'.map dir)
  | _, _, [], h, _ => congrArg (List.map dir) h
  | _, _, P :: l, h, ho => by
    refine IsPath.append ?_ (isPath_toSlices h.2 fun Q hQ => ho Q (List.mem_cons_of_mem _ hQ))
    rw [← h.1]
    exact P.isPath_slices (ho P List.mem_cons_self)

end Sliced

end Diagram

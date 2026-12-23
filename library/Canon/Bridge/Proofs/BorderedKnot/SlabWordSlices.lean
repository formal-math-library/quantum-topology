/-
The slices of a marked sliced diagram.
-/
import Canon.Bridge.Proofs.Diagram.SlicedSegments
import Canon.Bridge.Proofs.Diagram.SlicedWord
import Canon.Bridge.Proofs.Knot.MorseWord.TracedSlices
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Lemmas.BorderedKnot.StateSum.Reach

/-!
# The slices of a marked sliced diagram

The directions of the lines of a marked sliced diagram are directions at the points of its pieces,
and the slices of its pieces give the word of slabs of the diagram.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.oriented_piece`: the directions fit the pieces.
* `BorderedKnot.MarkedSlicedDiagram.map_slabOfSlice_slices`: the slices give the slabs.
-/

namespace BorderedKnot

open Diagram Diagram.Sliced Canon Canon.SlicedTangle

/-- Vertical strands give no slices. -/
theorem toSlices_rowPieces_replicate (dir : ℕ × ℕ → TangleEnd Unit) (j : ℕ) :
    ∀ (q : ℕ) (s₁ : List Elementary),
      toSlices dir (rowPieces j s₁ (List.replicate q Elementary.id)) = []
  | 0, _ => rfl
  | q + 1, s₁ => by
    rw [List.replicate_succ, rowPieces]
    simp only [toSlices, List.flatMap_append] at *
    rw [show (rowPieces j (s₁ ++ [Elementary.id]) (List.replicate q Elementary.id)).flatMap
        (fun P => P.slices dir) = [] from toSlices_rowPieces_replicate dir j q _]
    simp [Piece.slices, Piece.gen]

/-- A row with one piece other than a vertical strand gives the slices of that piece. -/
theorem toSlices_rowPieces (dir : ℕ × ℕ → TangleEnd Unit) (j : ℕ) (e : Elementary) (q : ℕ) :
    ∀ (p : ℕ) (s₁ : List Elementary),
      toSlices dir (rowPieces j s₁
          (List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id)) =
        (⟨j, s₁ ++ List.replicate p Elementary.id, e, List.replicate q Elementary.id⟩ :
          Sliced.Piece).slices dir
  | 0, s₁ => by
    simp only [List.replicate_zero, List.nil_append, List.append_nil, rowPieces, toSlices,
      List.flatMap_append]
    rw [show (rowPieces j (s₁ ++ [e]) (List.replicate q Elementary.id)).flatMap
        (fun P => P.slices dir) = [] from toSlices_rowPieces_replicate dir j q _]
    simp
  | p + 1, s₁ => by
    rw [List.replicate_succ, List.cons_append, rowPieces]
    simp only [toSlices, List.flatMap_append]
    rw [show (rowPieces j (s₁ ++ [Elementary.id]) (List.replicate p Elementary.id ++
        e :: List.replicate q Elementary.id)).flatMap (fun P => P.slices dir) = _ from
      toSlices_rowPieces dir j e q p _]
    simp [Piece.slices, Piece.gen, List.append_assoc, Piece.leftPoints, Piece.rightPoints,
      Piece.lowerPoint, Piece.upperPoint]

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The direction at a point of a line of a diagram. -/
def pointDir (x : ℕ × ℕ) : TangleEnd Unit := ((), StateSum.dir D.dir x.1 x.2)

/-- Whether the strand at the end of a piece enters it. -/
theorem along_endOf (P : Sliced.Piece) (side : Bool) (loc : ℕ) :
    along D.dir (P.endOf side loc) =
      if side then !(D.pointDir (P.upperPoint loc)).2 else (D.pointDir (P.lowerPoint loc)).2 := by
  cases side <;> rfl

/-- The directions of a diagram fit its pieces. -/
theorem oriented_piece {P : Sliced.Piece} (hP : P.Mem D.word) : P.Oriented D.pointDir := by
  have key : ∀ side loc, loc < P.kind.ends side →
      along D.dir (P.endOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2) =
        !along D.dir (P.endOf side loc) := fun side loc hl => by
    rw [← hP.exit_endOf hl, D.isRowDiagram.along_exit (hP.isEnd hl)]
  obtain ⟨j, l, e, r⟩ := P
  cases e
  case id =>
    have h₀ := key false 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa using h₀.symm)
  case max =>
    have h₀ := key false 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa [TangleEnd.flip] using h₀)
  case min =>
    have h₀ := key true 0 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀
    exact Prod.ext rfl (by simpa [TangleEnd.flip] using h₀)
  all_goals
    have h₀ := key false 0 (by simp [Elementary.ends])
    have h₁ := key false 1 (by simp [Elementary.ends])
    simp only [along_endOf, Elementary.through] at h₀ h₁
    exact ⟨Prod.ext rfl (by simpa using h₀.symm), Prod.ext rfl (by simpa using h₁.symm)⟩

/-- The slices of a diagram, from the bottom up. -/
def slices : List (Slice Unit (NoCoupon Unit)) := toSlices D.pointDir (wordPieces 0 D.word)

/-- The slices of a diagram compose to a closed word. -/
theorem isPath_slices : IsPath [] D.slices [] := by
  have := isPath_toSlices (dir := D.pointDir) (isPieceChain_wordPieces D.word 0 0 0 D.closed.1)
    fun P hP => D.oriented_piece (mem_of_mem_wordPieces hP)
  simpa [linePoints, slices] using this

/-- The sliced diagram of a marked sliced diagram. -/
def toSlicedTangle : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨D.slices, D.isPath_slices⟩

/-- The slices of a row give its slab. -/
theorem map_slabOfSlice_row {j : ℕ} (hj : j < D.word.length) :
    (toSlices D.pointDir (rowPieces j [] (layer D.word j))).map slabOfSlice =
      rowSlabs (layer D.word j) (D.dir.getD j []) (D.dir.getD (j + 1) []) := by
  obtain ⟨q, hs⟩ := D.isRowDiagram.shape hj
  have hlen : (D.dir.getD (j + 1) []).length =
      StateSum.turnAt (layer D.word j) + (StateSum.turnPiece (layer D.word j)).ends false + q := by
    rw [(length_of_orientedRow (StateSum.IsOrientation.orientedRow_layer D.oriented hj)).2]
    conv_lhs => rw [layer_eq_of_getElem? hs.row]
    simp [simpleEnds, Elementary.ends, Nat.add_assoc]
  revert hlen
  generalize hp : StateSum.turnAt (layer D.word j) = p at hs
  generalize he : StateSum.turnPiece (layer D.word j) = e at hs
  intro hlen
  rw [layer_eq_of_getElem? hs.row, toSlices_rowPieces, rowSlabs]
  have hk : pieceKind (List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id) =
      e := by simp [pieceKind, List.find?_append, hs.ne_id]
  have hi : pieceIndex (List.replicate p Elementary.id ++ e :: List.replicate q Elementary.id) - 1 =
      p := by
    rw [← layer_eq_of_getElem? hs.row, ← hp, pieceIndex]
    rfl
  simp only [hk, hi]
  obtain ⟨L, hL⟩ : ∃ L, D.dir.getD (j + 1) [] = L := ⟨_, rfl⟩
  rw [hL] at hlen ⊢
  have hdir : ∀ i, StateSum.dir D.dir (j + 1) i = L.getD i false := fun i => by
    rw [StateSum.dir, hL]
  have hleft : ((List.range p).map fun a => (j + 1, a)).map (fun x => !(D.pointDir x).2) =
      (L.take p).map not := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp at h₁
    simp [pointDir, hdir, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < L.length by omega)]
  have hright : ((List.range q).map fun a => (j, p + e.ends true + a)).map
      (fun x => !(D.pointDir x).2) =
      (L.drop (p + e.ends false)).map not := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    simp at h₁
    simp [List.getElem_map, pointDir, ← hs.right i, hdir, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show p + e.ends false + i < L.length by omega)]
  have hne := hs.ne_id
  subst hL
  cases e
  case id => exact absurd rfl hne
  all_goals
    simp only [Piece.slices, Piece.gen, slabGen, Option.toList_some, List.map_cons, List.map_nil,
      slabOfSlice, genOfGenerator, downs, List.nil_append]
    rw [← hleft, ← hright]
    simp [Piece.leftPoints, Piece.rightPoints, Piece.lowerPoint, Piece.upperPoint,
      simpleEnds, Elementary.ends, List.map_map, Function.comp_def, pointDir, StateSum.dir,
      Nat.add_assoc]

/-- The slices of the rows from `j` on give their slabs. -/
theorem map_slabOfSlice_rows : ∀ (w : List (List Elementary)) (o : List (List Bool)) (j : ℕ),
    D.word.drop j = w → D.dir.drop j = o →
      (toSlices D.pointDir (wordPieces j w)).map slabOfSlice = slabsOf w o
  | [], _, _, _, _ => by simp [wordPieces, toSlices, slabsOf]
  | s :: w, o, j, hw, ho => by
    have hj : j < D.word.length := by
      by_contra h
      simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt h)] at hw
    have hjo : j + 1 < D.dir.length := by
      rw [length_eq_of_isOrientation D.oriented]; omega
    rw [List.drop_eq_getElem_cons hj] at hw
    rw [List.drop_eq_getElem_cons (by omega : j < D.dir.length),
      List.drop_eq_getElem_cons hjo] at ho
    obtain ⟨rfl, htail⟩ := List.cons_eq_cons.1 hw
    subst ho
    rw [slabsOf, wordPieces]
    simp only [toSlices, List.flatMap_append, List.map_append]
    congr 1
    · exact map_slabOfSlice_rows w _ (j + 1) htail (List.drop_eq_getElem_cons hjo)
    · have := D.map_slabOfSlice_row hj
      simpa [toSlices, layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hjo, List.getElem?_eq_getElem (by omega : j < D.dir.length)]
        using this

/-- **The slices of a diagram give its slabs.** -/
theorem map_slabOfSlice_slices : D.slices.map slabOfSlice = D.slabWord :=
  D.map_slabOfSlice_rows D.word D.dir 0 rfl rfl

end MarkedSlicedDiagram

end BorderedKnot

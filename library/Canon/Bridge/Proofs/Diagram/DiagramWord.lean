import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Lemmas.Diagram.SlicedEnds
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceColours

/-!
# The sliced word of a bottom tangle diagram

Every slice, with vertical strands beside its event, is a row of elementary pieces, so every
diagram of a bottom tangle comes from a word. In this word the strand from a left end point
returns at the right end point beside it and these strands run through all pieces, because the
colours that are constant along the strands factor through the numbered pieces of strand of the
diagram. The directions of the diagram are therefore those of the components of the word.

## Main definitions

* `Diagram.Sliced.Piece.Constant`: colours at the points constant along the strands of a piece.
* `Diagram.Sliced.endPoint`: the point of a line at an end of a piece.

## Main results

* `Diagram.Sliced.exists_word_of_isPath`: a path of slices is the word of slices of some word.
* `Diagram.Sliced.isBottomTangle_of_slices`: the word of a bottom tangle diagram is one of a
  bottom tangle.
* `Canon.BottomTangleDiagram.exists_toDiagram_eq`: every bottom tangle diagram is that of a word.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle

namespace Piece

variable {α : Type*}

/-- The colours at the points are constant along the strands of the piece. -/
def Constant (P : Piece) (χ : ℕ × ℕ → α) : Prop :=
  match P.kind with
  | .id => χ (P.lowerPoint 0) = χ (P.upperPoint 0)
  | .crossPos => χ (P.lowerPoint 0) = χ (P.upperPoint 1) ∧
      χ (P.lowerPoint 1) = χ (P.upperPoint 0)
  | .crossNeg => χ (P.lowerPoint 0) = χ (P.upperPoint 1) ∧
      χ (P.lowerPoint 1) = χ (P.upperPoint 0)
  | .max => χ (P.lowerPoint 0) = χ (P.lowerPoint 1)
  | .min => χ (P.upperPoint 0) = χ (P.upperPoint 1)

/-- The point of an end of a piece is on one of the two lines at the piece. -/
theorem pointOf_mem (P : Piece) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    P.pointOf side loc ∈ P.below ++ P.above := by
  cases side
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hl))))
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hl))))

/-- The points at a piece lie above or below its row. -/
theorem fst_le_of_mem (P : Piece) {x : ℕ × ℕ} (hx : x ∈ P.below ++ P.above) :
    x.1 ≤ P.row + 1 := by
  simp only [below, above, leftPoints, rightPoints, lowerPoint, upperPoint, List.mem_append,
    List.mem_map] at hx
  aesop

/-- The slices of a piece depend only on the directions at the points on its two lines. -/
theorem slices_congr (P : Piece) {dir dir' : ℕ × ℕ → TangleEnd Unit}
    (h : ∀ x ∈ P.below ++ P.above, dir x = dir' x) : P.slices dir = P.slices dir' := by
  have hl : P.leftPoints.map dir = P.leftPoints.map dir' :=
    List.map_congr_left fun x hx => h x (by simp [below, hx])
  have hr : P.rightPoints.map dir = P.rightPoints.map dir' :=
    List.map_congr_left fun x hx => h x (by simp [below, hx])
  have hg : P.gen dir = P.gen dir' := by
    have hlo : ∀ a < P.kind.ends false, dir (P.lowerPoint a) = dir' (P.lowerPoint a) :=
      fun a ha => h _ (P.pointOf_mem (side := false) ha)
    have hup : ∀ a < P.kind.ends true, dir (P.upperPoint a) = dir' (P.upperPoint a) :=
      fun a ha => h _ (P.pointOf_mem (side := true) ha)
    obtain ⟨j, l, e, r⟩ := P
    cases e <;> simp_all [gen, Elementary.ends]
  simp [slices, hg, hl, hr]

/-- Whether directions fit a piece depends only on them at the points on its two lines. -/
theorem Oriented.congr {P : Piece} {dir dir' : ℕ × ℕ → TangleEnd Unit}
    (h : ∀ x ∈ P.below ++ P.above, dir x = dir' x) (ho : P.Oriented dir) : P.Oriented dir' := by
  obtain ⟨j, l, e, r⟩ := P
  have hl : ∀ a < e.ends false, dir ((⟨j, l, e, r⟩ : Piece).lowerPoint a) =
      dir' ((⟨j, l, e, r⟩ : Piece).lowerPoint a) :=
    fun a ha => h _ (pointOf_mem _ (side := false) ha)
  have hu : ∀ a < e.ends true, dir ((⟨j, l, e, r⟩ : Piece).upperPoint a) =
      dir' ((⟨j, l, e, r⟩ : Piece).upperPoint a) :=
    fun a ha => h _ (pointOf_mem _ (side := true) ha)
  cases e <;> simp_all [Oriented, Elementary.ends]

/-- Whether two choices of fitting directions agree is constant along the strands. -/
theorem Oriented.constant_decide_eq {P : Piece} {dir dir' : ℕ × ℕ → TangleEnd Unit}
    (h : P.Oriented dir) (h' : P.Oriented dir') :
    P.Constant fun x => decide (dir x = dir' x) := by
  have hflip : ∀ a b : TangleEnd Unit, a.flip = b.flip ↔ a = b := by
    rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    cases a <;> cases b <;> simp [TangleEnd.flip]
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp only [Oriented, Constant] at h h' ⊢ <;> simp only [h, h', hflip, and_self]

end Piece

/-- The point of a line at an end of a piece. -/
def endPoint (z : ℕ × Bool × ℕ) : ℕ × ℕ := (if z.2.1 then z.1 else z.1 + 1, z.2.2)

/-- The point of an end of a piece in the two notations. -/
theorem endPoint_endOf (P : Piece) (side : Bool) (loc : ℕ) :
    endPoint (P.endOf side loc) = P.pointOf side loc := by
  cases side <;> rfl

/-- Colours that do not change from one end of a strand to the other are constant on each piece. -/
theorem Piece.Mem.constant {α : Type*} {w : List (List Elementary)} {P : Piece} (hP : P.Mem w)
    {χ : ℕ × ℕ → α}
    (h : ∀ z, IsEnd w z → χ (endPoint (exit w z)) = χ (endPoint z)) : P.Constant χ := by
  have key : ∀ (side : Bool) (loc : ℕ), loc < P.kind.ends side →
      χ (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2) =
        χ (P.pointOf side loc) := fun side loc hl => by
    simpa [hP.exit_endOf hl, endPoint_endOf] using h _ (hP.isEnd hl)
  obtain ⟨j, l, e, r⟩ := P
  cases e
  case id => simpa [Piece.Constant, Piece.pointOf, Elementary.through] using
    (key false 0 (by simp [Elementary.ends])).symm
  case max => simpa [Piece.Constant, Piece.pointOf, Elementary.through] using
    (key false 0 (by simp [Elementary.ends])).symm
  case min => simpa [Piece.Constant, Piece.pointOf, Elementary.through] using
    (key true 0 (by simp [Elementary.ends])).symm
  all_goals
    simp only [Piece.Constant]
    exact ⟨by simpa [Piece.pointOf, Elementary.through] using
        (key false 0 (by simp [Elementary.ends])).symm,
      by simpa [Piece.pointOf, Elementary.through] using
        (key false 1 (by simp [Elementary.ends])).symm⟩

/-- Colours constant along the strands of a chain of pieces give a trace of colours through its
slices, and the colour at every point is one of the lowest line or one given at a minimum. -/
theorem exists_traces_toSlices {κ α : Type*} (dir : ℕ × ℕ → TangleEnd κ) (χ : ℕ × ℕ → α) :
    ∀ {l : List Piece} {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' →
      (∀ P ∈ l, P.Constant χ) → ∃ C, Traces (toSlices dir l) (L.map χ) (L'.map χ) C ∧
        ∀ P ∈ l, ∀ x ∈ P.below ++ P.above, χ x ∈ L.map χ ++ C
  | [], L, L', h, _ => by
    cases h
    exact ⟨[], ⟨rfl, rfl⟩, by simp⟩
  | P :: l, L, L', ⟨hb, hl⟩, hc => by
    subst hb
    obtain ⟨C, hC, hmem⟩ := exists_traces_toSlices dir χ hl
      fun Q hQ => hc Q (List.mem_cons_of_mem _ hQ)
    have hP := hc P List.mem_cons_self
    obtain ⟨C', hC', habove, hsub⟩ : ∃ C',
        Traces (toSlices dir (P :: l)) (P.below.map χ) (L'.map χ) C' ∧
          (∀ x ∈ P.above, χ x ∈ P.below.map χ ++ C') ∧ C ⊆ C' := by
      obtain ⟨j, s₁, e, s₂⟩ := P
      simp only [Piece.below, Piece.above, Piece.Constant] at hC hP ⊢
      cases e <;>
        simp [toSlices, Piece.slices, Piece.gen, Traces, Elementary.ends, List.range_succ,
          List.drop_append, List.drop_of_length_le] at hC hP ⊢
      case id => exact ⟨C, by rw [hP]; exact hC, by aesop, List.Subset.refl _⟩
      case max => exact ⟨C, ⟨by omega, hP.symm, hC⟩, by aesop, List.Subset.refl _⟩
      case min => exact ⟨_, C, by rw [hP] at hC; exact hC, by aesop, List.subset_cons_self _ _⟩
      all_goals exact ⟨C, ⟨by omega, by rw [hP.1, hP.2]; exact hC⟩, by aesop, List.Subset.refl _⟩
    refine ⟨C', hC', fun Q hQ x hx => ?_⟩
    rcases List.mem_cons.1 hQ with rfl | hQ
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (List.mem_map_of_mem hx)
      · exact habove x hx
    · rcases List.mem_append.1 (hmem Q hQ x hx) with hx | hx
      · obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hx
        exact hxy ▸ habove y hy
      · exact List.mem_append_right _ (hsub hx)

/-- The pieces of a word with a row added at the bottom. -/
theorem wordPieces_append_singleton (w : List (List Elementary)) (j : ℕ) (s : List Elementary) :
    wordPieces j (w ++ [s]) = rowPieces (j + w.length) [] s ++ wordPieces j w := by
  induction w generalizing j with
  | nil => simp [wordPieces]
  | cons a w ih =>
    rw [List.cons_append, wordPieces, wordPieces, ih, List.append_assoc, List.length_cons,
      show j + 1 + w.length = j + (w.length + 1) by omega]

/-- Vertical strands at equally directed points fit and give no slices. -/
theorem oriented_rowPieces_replicate (dir : ℕ × ℕ → TangleEnd Unit) (j : ℕ) :
    ∀ (b : ℕ) (s₁ : List Elementary), (∀ q < b,
      dir (j + 1, simpleEnds s₁ false + q) = dir (j, simpleEnds s₁ true + q)) →
      (∀ P ∈ rowPieces j s₁ (List.replicate b Elementary.id), P.Oriented dir) ∧
        toSlices dir (rowPieces j s₁ (List.replicate b Elementary.id)) = []
  | 0, s₁, _ => by simp [rowPieces, toSlices]
  | b + 1, s₁, h => by
    obtain ⟨ho, hs⟩ := oriented_rowPieces_replicate dir j b (s₁ ++ [Elementary.id]) fun q hq => by
      simpa [simpleEnds, Elementary.ends, Nat.add_assoc, Nat.add_comm 1 q] using
        h (q + 1) (by omega)
    simp only [List.replicate_succ, rowPieces, List.mem_append, List.mem_singleton]
    refine ⟨fun P hP => hP.elim (ho P) ?_, ?_⟩
    · rintro rfl
      exact h 0 (by omega)
    · simp [toSlices, Piece.slices, Piece.gen] at hs ⊢
      exact hs

/-- The piece after some vertical strands gives the slices of a row. -/
theorem oriented_rowPieces_append (dir : ℕ × ℕ → TangleEnd Unit) (j b : ℕ) (e : Elementary) :
    ∀ (a : ℕ) (s₁ : List Elementary), (∀ q < a,
      dir (j + 1, simpleEnds s₁ false + q) = dir (j, simpleEnds s₁ true + q)) →
      Piece.Oriented
          ⟨j, s₁ ++ List.replicate a Elementary.id, e, List.replicate b Elementary.id⟩ dir →
      (∀ q < b,
        dir (j + 1, simpleEnds (s₁ ++ List.replicate a Elementary.id ++ [e]) false + q) =
          dir (j, simpleEnds (s₁ ++ List.replicate a Elementary.id ++ [e]) true + q)) →
      (∀ P ∈ rowPieces j s₁
          (List.replicate a Elementary.id ++ e :: List.replicate b Elementary.id),
        P.Oriented dir) ∧
        toSlices dir (rowPieces j s₁
          (List.replicate a Elementary.id ++ e :: List.replicate b Elementary.id)) =
          (⟨j, s₁ ++ List.replicate a Elementary.id, e, List.replicate b Elementary.id⟩ :
            Piece).slices dir
  | 0, s₁, _, he, hb => by
    simp only [List.replicate_zero, List.append_nil, List.nil_append] at he hb ⊢
    obtain ⟨ho, hs⟩ := oriented_rowPieces_replicate dir j b (s₁ ++ [e]) hb
    simp only [rowPieces, List.mem_append, List.mem_singleton]
    refine ⟨fun P hP => hP.elim (ho P) fun h => h ▸ he, ?_⟩
    simp [toSlices] at hs ⊢
    exact hs
  | a + 1, s₁, ha, he, hb => by
    have hs₁ : s₁ ++ List.replicate (a + 1) Elementary.id =
        (s₁ ++ [Elementary.id]) ++ List.replicate a Elementary.id := by
      simp [List.replicate_succ]
    rw [hs₁] at he hb ⊢
    obtain ⟨ho, hs⟩ := oriented_rowPieces_append dir j b e a (s₁ ++ [Elementary.id])
      (fun q hq => by
        simpa [simpleEnds, Elementary.ends, Nat.add_assoc, Nat.add_comm 1 q] using
          ha (q + 1) (by omega)) he hb
    simp only [List.replicate_succ, List.cons_append, rowPieces, List.mem_append,
      List.mem_singleton]
    refine ⟨fun P hP => hP.elim (ho P) ?_, ?_⟩
    · rintro rfl
      exact ha 0 (by omega)
    · simp [toSlices, Piece.slices, Piece.gen] at hs ⊢
      exact hs

/-- A path of slices to the empty line is the word of slices of a word of rows, directed as the
path, with the points of the lowest line directed as the start of the path. -/
theorem exists_word_of_isPath : ∀ {t : List (TangleEnd Unit)}
    {xs : List (Slice Unit (NoCoupon Unit))}, IsPath t xs [] →
    ∃ (w : List (List Elementary)) (dir : ℕ × ℕ → TangleEnd Unit),
      IsSliced w t.length 0 ∧ (∀ P ∈ wordPieces 0 w, P.Oriented dir) ∧
        (linePoints w.length t.length).map dir = t ∧ toSlices dir (wordPieces 0 w) = xs
  | t, [], h => by
    obtain rfl : t = [] := h
    exact ⟨[], fun _ => ((), false), rfl, by simp [wordPieces], rfl, rfl⟩
  | t, ⟨l, g, r⟩ :: xs, ⟨hsrc, hp⟩ => by
    obtain ⟨w, dir', hsl, hor, hline, hxs⟩ := exists_word_of_isPath hp
    obtain ⟨dir, hdir⟩ : ∃ dir : ℕ × ℕ → TangleEnd Unit, dir = fun p =>
        if p.1 = w.length + 1 then t.getD p.2 ((), false) else dir' p := ⟨_, rfl⟩
    have hold : ∀ P ∈ wordPieces 0 w, ∀ x ∈ P.below ++ P.above, dir' x = dir x := by
      intro P hP x hx
      have := (mem_of_mem_wordPieces hP).row_lt
      have := P.fst_le_of_mem hx
      rw [hdir]
      exact (if_neg (by omega)).symm
    have htop : ∀ q (hq : q < (⟨l, g, r⟩ : Slice Unit (NoCoupon Unit)).tgt.length),
        dir (w.length, q) = (⟨l, g, r⟩ : Slice Unit (NoCoupon Unit)).tgt[q] := by
      intro q hq
      have := List.getElem_of_eq hline (i := q) (by simpa [linePoints] using hq)
      rw [hdir]
      simpa [linePoints] using this
    have hbot : ∀ q (hq : q < t.length), dir (w.length + 1, q) = t[q] := fun q hq => by
      rw [hdir]
      simp [hq]
    obtain ⟨e, hef, het, he⟩ : ∃ e : Elementary, e.ends false = g.src.length ∧
        e.ends true = g.tgt.length ∧ ∀ P : Piece, P.kind = e →
          ((List.range (e.ends false)).map P.lowerPoint).map dir = g.src →
          ((List.range (e.ends true)).map P.upperPoint).map dir = g.tgt →
          P.Oriented dir ∧ P.gen dir = some g := by
      cases g with
      | coupon box => exact nomatch box
      | crossing a b o =>
        cases o
        · refine ⟨.crossNeg, rfl, rfl, ?_⟩
          rintro ⟨j, s₁, _, s₂⟩ rfl h₁ h₂
          simp [Generator.src, Generator.tgt, Elementary.ends, List.range_succ] at h₁ h₂
          simp [Piece.Oriented, Piece.gen, h₁, h₂]
        · refine ⟨.crossPos, rfl, rfl, ?_⟩
          rintro ⟨j, s₁, _, s₂⟩ rfl h₁ h₂
          simp [Generator.src, Generator.tgt, Elementary.ends, List.range_succ] at h₁ h₂
          simp [Piece.Oriented, Piece.gen, h₁, h₂]
      | cup a =>
        refine ⟨.min, rfl, rfl, ?_⟩
        rintro ⟨j, s₁, _, s₂⟩ rfl h₁ h₂
        simp [Generator.tgt, Elementary.ends, List.range_succ] at h₂
        simp [Piece.Oriented, Piece.gen, h₂]
      | cap a =>
        refine ⟨.max, rfl, rfl, ?_⟩
        rintro ⟨j, s₁, _, s₂⟩ rfl h₁ h₂
        simp [Generator.src, Elementary.ends, List.range_succ] at h₁
        simp [Piece.Oriented, Piece.gen, h₁]
    subst hsrc
    simp only [Slice.src, Slice.tgt, List.length_append] at htop hbot
    have hends : ∀ (k : ℕ) (b : Bool), simpleEnds (List.replicate k Elementary.id) b = k :=
      fun k b => by cases b <;> simp [simpleEnds, Elementary.ends]
    have hends' : ∀ (k : ℕ) (b : Bool),
        simpleEnds (List.replicate k Elementary.id ++ [e]) b = k + e.ends b := fun k b => by
      cases b <;> simp [simpleEnds, Elementary.ends]
    let P : Piece :=
      ⟨w.length, List.replicate l.length .id, e, List.replicate r.length .id⟩
    obtain ⟨hPo, hPg⟩ := he P rfl
      (List.ext_getElem (by simp [hef]) fun i h₁ h₂ => by
        simp [P, Piece.lowerPoint, hends, hbot (l.length + i) (by omega), h₂])
      (List.ext_getElem (by simp [het]) fun i h₁ h₂ => by
        simp [P, Piece.upperPoint, hends, htop (l.length + i) (by omega), h₂])
    have hbotR : ∀ q (hq : q < r.length),
        dir (w.length + 1, l.length + g.src.length + q) = r[q] := fun q hq => by
      rw [hbot _ (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)]
      simp [Nat.sub_sub]
    have htopR : ∀ q (hq : q < r.length),
        dir (w.length, l.length + g.tgt.length + q) = r[q] := fun q hq => by
      rw [htop _ (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)]
      simp [Nat.sub_sub]
    obtain ⟨hrow, hrows⟩ := oriented_rowPieces_append dir w.length r.length e l.length []
      (fun q hq => by
        simp [simpleEnds, hbot q (by omega), htop q (by omega), hq])
      hPo (fun q hq => by
        simpa [hends', hef, het, Nat.add_assoc] using (hbotR q hq).trans (htopR q hq).symm)
    have hPs : P.slices dir = [⟨l, g, r⟩] := by
      simp only [Piece.slices, hPg, Option.toList_some, List.map_cons, List.map_nil,
        List.cons.injEq, Slice.mk.injEq, true_and, and_true]
      refine ⟨List.ext_getElem (by simp [P, Piece.leftPoints, hends]) fun i h₁ h₂ => ?_,
        List.ext_getElem (by simp [P, Piece.rightPoints, hends]) fun i h₁ h₂ => ?_⟩
      · simp [P, Piece.leftPoints, hbot i (by omega), h₂]
      · simpa [P, Piece.rightPoints, hends', het, Nat.add_assoc] using htopR i h₂
    refine ⟨w ++ [List.replicate l.length Elementary.id ++ e ::
      List.replicate r.length Elementary.id], dir, ?_, ?_, ?_, ?_⟩
    · refine isSliced_append_singleton hsl ?_ _ ?_ <;>
        simp [simpleEnds_append_cons, hends, hef, het, Slice.src, Slice.tgt, Nat.add_assoc]
    · rw [wordPieces_append_singleton, Nat.zero_add]
      intro Q hQ
      rcases List.mem_append.1 hQ with hQ | hQ
      · exact hrow Q hQ
      · exact (hor Q hQ).congr (hold Q hQ)
    · refine List.ext_getElem (by simp [linePoints]) fun q _ hq => ?_
      simp only [Slice.src, List.length_append] at hq
      simp [linePoints, hbot q (by omega), Slice.src]
    · rw [wordPieces_append_singleton, Nat.zero_add, toSlices, List.flatMap_append,
        ← toSlices, hrows]
      simp only [List.nil_append]
      rw [← toSlices, show toSlices dir (wordPieces 0 w) = xs by
        rw [← hxs]
        simp only [toSlices, List.flatMap_def]
        exact congrArg List.flatten (List.map_congr_left fun Q hQ =>
          (Q.slices_congr (hold Q hQ)).symm)]
      exact congrArg (· ++ xs) hPs

section BottomTangle

variable {n : ℕ} {T : BottomTangleDiagram n} {w : List (List Elementary)}
  {dir : ℕ × ℕ → TangleEnd Unit}

/-- Colours constant along the strands of the word of a bottom tangle diagram agree at the two
end points of each component, and a colour at all end points is that at all points. -/
theorem colour_of_slices {α : Type*} (hsl : IsSliced w (2 * n) 0)
    (hT : toSlices dir (wordPieces 0 w) = T.diagram.slices) {χ : ℕ × ℕ → α}
    (hc : ∀ P ∈ wordPieces 0 w, P.Constant χ) :
    (∀ i < n, χ (w.length, 2 * i) = χ (w.length, 2 * i + 1)) ∧
      ∀ a, (∀ q < 2 * n, χ (w.length, q) = a) →
        ∀ P ∈ wordPieces 0 w, ∀ x ∈ P.below ++ P.above, χ x = a := by
  have hlen : ((List.replicate n [((), false), ((), true)]).flatten).length = 2 * n := by
    simp [Nat.mul_comm]
  obtain ⟨C, hC, hmem⟩ := exists_traces_toSlices dir χ
    (isPieceChain_wordPieces w 0 (2 * n) 0 hsl) hc
  rw [Nat.zero_add] at hC hmem
  rw [hT] at hC
  obtain ⟨g', -, hb, -, hCg⟩ := Traces.exists_pieceColours T.diagram.isPath
    (StrandTrace.initial _) (fun j => χ (w.length, j.1)) (T := (linePoints 0 0).map χ) (C := C) (by
      convert hC using 1
      exact List.ext_getElem (by simp [linePoints, hlen]) fun i _ _ => by
        simp [linePoints, StrandTrace.initial, StrandTrace.top])
  have hb' : ∀ (q : ℕ) (hq : q < ((List.replicate n [((), false), ((), true)]).flatten).length),
      g' (T.diagram.strandTrace.bottom ⟨q, hq⟩) = χ (w.length, q) := fun q hq => hb ⟨q, hq⟩
  refine ⟨fun i hi => ?_, fun a ha P hP x hx => ?_⟩
  · rw [← hb' (2 * i) (by omega), ← hb' (2 * i + 1) (by omega)]
    exact congrArg g' (T.component_pair ⟨i, hi⟩)
  · rcases List.mem_append.1 (hmem P hP x hx) with h | h
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.1 h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact hxy ▸ ha q (List.mem_range.1 hq)
    · obtain ⟨z, hz⟩ := hCg _ h
      obtain ⟨i, rfl⟩ := T.bijective_component.2 z
      rw [← hz]
      exact (hb' _ _).trans (ha _ (by have := i.2; omega))

/-- Two ends at one point are equal or are seen from the two rows beside the line. -/
theorem eq_or_eq_cross_of_endPoint {y z : ℕ × Bool × ℕ} (h : endPoint z = endPoint y) :
    z = y ∨ z = cross y ∨ y = cross z := by
  obtain ⟨r, s, q⟩ := z
  obtain ⟨r', s', q'⟩ := y
  cases s <;> cases s' <;> simp [endPoint, cross] at h ⊢ <;> omega

/-- An end at a point of an arc is an entrance along the arc or leaves the piece at one. -/
theorem PathOK.closed {b : ℕ} (hsl : IsSliced w b 0) {p q : ℕ} {F : List Event}
    (h : PathOK w w.length 0 0 p q F) {z : ℕ × Bool × ℕ} (hz : IsEnd w z)
    (hF : ∃ x ∈ F.map Prod.fst, endPoint z = endPoint x ∨ endPoint z = endPoint (exit w x)) :
    z ∈ F.map Prod.fst ∨ exit w z ∈ F.map Prod.fst := by
  obtain ⟨⟨ev₀, hhead, hev₀⟩, ⟨ev₁, hlast, hev₁⟩, hchain, hat⟩ := h
  rw [upEnt_zero] at hev₀
  rw [downEnt_zero] at hev₁
  have hE : ∀ ev ∈ F, IsEnd w ev.1 := fun ev hev => (hat ev hev).lt_simpleEnds
  have hcross : ∀ {y : ℕ × Bool × ℕ}, IsEnd w y → ∀ z', IsEnd w z' → y = cross z' →
      z' = cross y := by
    rintro y hy ⟨r, side, a⟩ hz' rfl
    cases side
    · simp [cross]
    · have := hz'.one_le_of_top hsl
      simp [cross]
      omega
  obtain ⟨x, hx, hxz⟩ := hF
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hx
  have hexit : ∀ z', IsEnd w z' → z' = exit w ev.1 → z' ∈ F.map Prod.fst ∨
      exit w z' ∈ F.map Prod.fst := by
    rintro z' - rfl
    rw [(hE ev hev).exit_exit]
    exact Or.inr hx
  -- crossing over at an entrance
  have hback : z = cross ev.1 → z ∈ F.map Prod.fst ∨ exit w z ∈ F.map Prod.fst := by
    intro hzc
    obtain ⟨rest, rfl⟩ : ∃ rest, F = ev₀ :: rest := by
      cases F with
      | nil => simp at hhead
      | cons a F => exact ⟨F, by simp at hhead; rw [hhead]⟩
    rcases List.mem_cons.1 hev with rfl | hev'
    · exfalso
      have h1 := lt_length_of_lt_simpleEnds hz
      rw [hzc, hev₀] at h1
      simp [cross] at h1
      have := lt_length_of_lt_simpleEnds (hE _ List.mem_cons_self)
      rw [hev₀] at this
      simp at this
      omega
    · obtain ⟨ev', hev'mem, hnext⟩ := exists_rel_of_mem_tail hchain (by simpa using hev')
      have hz' : z = exit w ev'.1 := by
        rw [hzc]
        exact (hcross (hE ev hev) _ (hE ev' hev'mem).exit hnext.symm).symm
      exact Or.inr (by rw [hz', (hE ev' hev'mem).exit_exit]; exact List.mem_map_of_mem hev'mem)
  -- crossing over at an exit
  have hforth : z = cross (exit w ev.1) → z ∈ F.map Prod.fst ∨ exit w z ∈ F.map Prod.fst := by
    intro hzc
    by_cases hd : ev ∈ F.dropLast
    · obtain ⟨ev', hev', hnext⟩ := exists_rel_of_mem_dropLast hchain hd
      exact Or.inl (hzc ▸ (show cross (exit w ev.1) = ev'.1 from hnext) ▸
        List.mem_map_of_mem hev')
    · exfalso
      have hne : F ≠ [] := List.ne_nil_of_mem hev
      rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
      have hevl : ev = ev₁ := by
        have := List.dropLast_append_getLast hne
        rw [← this, List.mem_append, List.mem_singleton, hlast] at hev
        exact hev.resolve_left hd
      have h1 := lt_length_of_lt_simpleEnds hz
      rw [hzc, hevl, show cross (exit w ev₁.1) = _ from hev₁] at h1
      simp at h1
  rcases hxz with hxz | hxz
  · rcases eq_or_eq_cross_of_endPoint hxz with h | h | h
    · exact Or.inl (h ▸ hx)
    · exact hback h
    · exact hback (hcross (hE ev hev) z hz h)
  · rcases eq_or_eq_cross_of_endPoint hxz with h | h | h
    · exact hexit z hz h
    · exact hforth h
    · exact hforth (hcross (hE ev hev).exit z hz h)

/-- The only points of an arc on the lowest line are its two end points. -/
theorem PathOK.eq_of_bottom {b : ℕ} (hsl : IsSliced w b 0) {p q : ℕ} {F : List Event}
    (h : PathOK w w.length 0 0 p q F) {c : ℕ}
    (hF : ∃ x ∈ F.map Prod.fst,
      (w.length, c) = endPoint x ∨ (w.length, c) = endPoint (exit w x)) :
    c = p ∨ c = q := by
  obtain ⟨⟨ev₀, hhead, hev₀⟩, ⟨ev₁, hlast, hev₁⟩, hchain, hat⟩ := h
  rw [upEnt_zero] at hev₀
  rw [downEnt_zero] at hev₁
  obtain ⟨x, hx, hc⟩ := hF
  obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 hx
  have hrow : ∀ z : ℕ × Bool × ℕ, z.1 < w.length → (w.length, c) = endPoint z →
      z = (w.length - 1, false, c) := by
    rintro ⟨r, side, a⟩ hr heq
    cases side <;> simp [endPoint] at heq hr ⊢ <;> omega
  rcases hc with hc | hc
  · have hev1 := hrow _ (hat ev hev).row_lt hc
    obtain ⟨rest, rfl⟩ : ∃ rest, F = ev₀ :: rest := by
      cases F with
      | nil => simp at hhead
      | cons a F => exact ⟨F, by simp at hhead; rw [hhead]⟩
    rcases List.mem_cons.1 hev with rfl | hev'
    · rw [hev₀] at hev1
      simp at hev1
      exact Or.inl hev1.symm
    · exfalso
      obtain ⟨ev', hev'mem, hnext⟩ := exists_rel_of_mem_tail hchain (by simpa using hev')
      have hrow' := (hat ev' hev'mem).row_lt
      exact ((hat ev' hev'mem).mid hsl (by rw [hnext]; exact (hat ev hev).row_lt)).2
        (w.length - 1) c (by omega) (hnext.trans hev1)
  · have hev1 := hrow _ (by exact (hat ev hev).row_lt) hc
    by_cases hd : ev ∈ F.dropLast
    · exfalso
      obtain ⟨ev', hev', hnext⟩ := exists_rel_of_mem_dropLast hchain hd
      have h1 := (hat ev' hev').row_lt
      rw [← hnext, Sliced.next, hev1] at h1
      simp [cross] at h1
      omega
    · have hne : F ≠ [] := List.ne_nil_of_mem hev
      rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.some.injEq] at hlast
      have hevl : ev = ev₁ := by
        have := List.dropLast_append_getLast hne
        rw [← this, List.mem_append, List.mem_singleton, hlast] at hev
        exact hev.resolve_left hd
      rw [Sliced.next, ← hevl, hev1] at hev₁
      simp [cross] at hev₁
      exact Or.inr hev₁.2

/-- The list of the ends of a word is as long as the number of them. -/
theorem length_allEnds_eq_numEnds (w : List (List Elementary)) :
    (allEnds w).length = numEnds w := by
  rw [allEnds, length_flatMap_range w [] (fun s => simpleEnds s true + simpleEnds s false) _
    w.length le_rfl (fun j _ => ?_), List.take_length]
  · rfl
  rw [length_flatMap_range (layer w j) Elementary.id (fun e => e.ends true + e.ends false) _ _
    le_rfl (fun k _ => ?_), List.take_length]
  · rw [List.sum_map_add]
    rfl
  simp [pieceEnds, Nat.add_comm]

/-- The word of the slices of a bottom tangle diagram is the word of a bottom tangle. -/
theorem isBottomTangle_of_slices (hsl : IsSliced w (2 * n) 0)
    (hT : toSlices dir (wordPieces 0 w) = T.diagram.slices) : IsBottomTangle w n := by
  classical
  obtain ⟨hok, hinv⟩ := chainInv_scan w (2 * n) hsl
  obtain ⟨hnd, hmem, -, -⟩ := hok
  have hpath : ∀ i : Fin n, ∃ (q : ℕ) (F : List Event) (c : Arc), c ∈ (scan w).1 ∧
      (c.1 = 2 * i.1 ∨ c.2.1 = 2 * i.1) ∧ q < 2 * n ∧ PathOK w w.length 0 0 (2 * i.1) q F ∧
      F.length = c.2.2.1.length := fun i => by
    obtain ⟨c, hc, hci⟩ := mem_arcEnds.1 ((hmem (2 * i.1)).2 (by omega))
    have h1 : c.1 < 2 * n := (hmem c.1).1 (mem_arcEnds.2 ⟨c, hc, Or.inl rfl⟩)
    have h2 : c.2.1 < 2 * n := (hmem c.2.1).1 (mem_arcEnds.2 ⟨c, hc, Or.inr rfl⟩)
    obtain ⟨hf, hb⟩ := hinv.arcOK hc
    rcases hci with hci | hci
    · exact ⟨_, _, c, hc, Or.inl hci, h2, hci ▸ hf, rfl⟩
    · exact ⟨_, _, c, hc, Or.inr hci, h1, hci ▸ hb, (hinv.2.2.1 c hc).symm⟩
  choose q F c hc hci hq hF hlen using hpath
  have hlen' : ∀ i, (F i).length ≤ numEnds w := fun i =>
    (hlen i).trans_le (hinv.length_le (hc i)).1
  have horb : ∀ i : Fin n, bottomPath w i.1 = (F i).map Prod.fst ∧
      (bottomPath w i.1).getLast?.map (exit w) = some (w.length - 1, false, q i) := fun i => by
    obtain ⟨h1, h2⟩ := (hF i).orbit_eq hsl (hlen' i)
    exact ⟨h1, (congrArg (fun l : List (ℕ × Bool × ℕ) => l.getLast?.map (exit w)) h1).trans h2⟩
  -- whether a point lies on one of some arcs
  obtain ⟨on, hon⟩ : ∃ on : (Fin n → Prop) → ℕ × ℕ → Prop, on = fun S x => ∃ i, S i ∧
      ∃ y ∈ (F i).map Prod.fst, x = endPoint y ∨ x = endPoint (exit w y) := ⟨_, rfl⟩
  have hon' : ∀ S, ∀ z, IsEnd w z → on S (endPoint z) →
      ∃ i, S i ∧ (z ∈ (F i).map Prod.fst ∨ exit w z ∈ (F i).map Prod.fst) := fun S z hz h => by
    rw [hon] at h
    obtain ⟨i, hi, hy⟩ := h
    exact ⟨i, hi, (hF i).closed hsl hz hy⟩
  have hconst : ∀ S, ∀ P ∈ wordPieces 0 w, P.Constant fun x => decide (on S x) := by
    intro S P hP
    have key : ∀ z, IsEnd w z → on S (endPoint z) → on S (endPoint (exit w z)) := fun z hz h => by
      obtain ⟨i, hi, h⟩ := hon' S z hz h
      rw [hon]
      rcases h with h | h
      · exact ⟨i, hi, _, h, Or.inr rfl⟩
      · exact ⟨i, hi, _, h, Or.inl rfl⟩
    refine (mem_of_mem_wordPieces hP).constant fun z hz => decide_eq_decide.2
      ⟨fun h => ?_, key z hz⟩
    simpa [hz.exit_exit] using key _ hz.exit h
  have hbase : ∀ i : Fin n, ∀ S : Fin n → Prop, S i → on S (w.length, 2 * i.1) ∧
      on S (w.length, q i) := fun i S hi => by
    obtain ⟨⟨e₀, hh, he₀⟩, ⟨e₁, hl, he₁⟩, -, hat⟩ := hF i
    rw [upEnt_zero] at he₀
    rw [downEnt_zero] at he₁
    have h₀ := (hat e₀ (List.mem_of_mem_head? hh)).row_lt
    obtain ⟨hx, hlt⟩ := eq_of_cross_eq_true he₁
    rw [hon]
    refine ⟨⟨i, hi, _, List.mem_map_of_mem (List.mem_of_mem_head? hh), Or.inl ?_⟩,
      ⟨i, hi, _, List.mem_map_of_mem (List.mem_of_getLast? hl), Or.inr ?_⟩⟩
    · rw [he₀] at h₀ ⊢
      simp [endPoint] at h₀ ⊢
      omega
    · rw [hx] at hlt ⊢
      simp [endPoint] at hlt ⊢
      omega
  -- the arc of a left end point ends beside it
  have hq' : ∀ i : Fin n, q i = 2 * i.1 + 1 := fun i => by
    have hcol := (colour_of_slices hsl hT (hconst (· = i))).1 i.1 i.2
    have h := (decide_eq_decide.1 hcol).1 (hbase i (· = i) rfl).1
    rw [hon] at h
    obtain ⟨i', rfl, hy⟩ := h
    rcases (hF i').eq_of_bottom hsl hy with h | h
    · omega
    · exact h.symm
  -- every end is on an arc
  have hall : ∀ z, IsEnd w z →
      ∃ i, z ∈ (F i).map Prod.fst ∨ exit w z ∈ (F i).map Prod.fst := by
    intro z hz
    obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
    have hPw : P ∈ wordPieces 0 w := by
      simpa using mem_wordPieces_of_getElem? (j := 0) hP
    have hcol := (colour_of_slices hsl hT (hconst fun _ => True)).2 true (fun x hx => by
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · have := (hbase ⟨x / 2, by omega⟩ (fun _ => True) trivial).1
        simpa [show 2 * (x / 2) = x by omega] using this
      · have := (hbase ⟨x / 2, by omega⟩ (fun _ => True) trivial).2
        simpa [hq', show 2 * (x / 2) + 1 = x by omega] using this) P hPw _ (P.pointOf_mem hl)
    obtain ⟨i, -, h⟩ := hon' _ _ hz (by simpa [endPoint_endOf] using hcol)
    exact ⟨i, h⟩
  -- counting
  have hle : numEnds w ≤ 2 * ∑ i, (F i).length := by
    rw [← length_allEnds_eq_numEnds, ← List.toFinset_card_of_nodup (allEnds_nodup w)]
    refine (Finset.card_le_card (t := Finset.univ.biUnion fun i =>
      ((F i).map Prod.fst ++ ((F i).map Prod.fst).map (exit w)).toFinset) fun z hz => ?_).trans ?_
    · have hzE := mem_allEnds_iff_isEnd.1 (List.mem_toFinset.1 hz)
      obtain ⟨i, h | h⟩ := hall z hzE
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_append]
        exact ⟨i, Or.inl h⟩
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_append]
        exact ⟨i, Or.inr (List.mem_map.2 ⟨_, h, hzE.exit_exit⟩)⟩
    · refine Finset.card_biUnion_le.trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (List.toFinset_card_le _).trans (by simp [two_mul])
  have hinj : Function.Injective c := fun i j hij => by
    rcases hci i with hi | hi <;> rcases hci j with hj | hj <;> rw [hij] at hi
    · exact Fin.ext (by omega)
    · exfalso
      have hd := hq' j
      obtain ⟨hf, -⟩ := hinv.arcOK (hc j)
      have h1 := (hF i).orbit_eq hsl (hlen' i)
      have h2 := (hinv.orbit_arc hsl (hc j)).1
      rw [hi] at h2
      rw [h1.1] at h2
      rw [← h2.1] at h2
      have h3 := h1.2.symm.trans h2.2
      simp [hj, hq'] at h3
      omega
    · exfalso
      have h1 := (hF i).orbit_eq hsl (hlen' i)
      have h2 := (hinv.orbit_arc hsl (hc j)).2
      rw [hi] at h2
      rw [h1.1] at h2
      rw [← h2.1] at h2
      have h3 := h1.2.symm.trans h2.2
      simp [hj, hq'] at h3
      omega
    · exact Fin.ext (by omega)
  have hge : ∑ i, (F i).length ≤ numStrands w := by
    have hsub : ∑ i, (F i).length ≤ ((scan w).1.map fun c => c.2.2.1.length).sum := by
      rw [← List.sum_toFinset _ (nodup_of_nodup_arcEnds hnd)]
      calc ∑ i, (F i).length = ∑ i, (c i).2.2.1.length := by simp [hlen]
        _ = ∑ x ∈ Finset.univ.image c, x.2.2.1.length :=
          (Finset.sum_image (f := fun x : Arc => x.2.2.1.length) fun a _ b _ h => hinj h).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset fun x hx => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
          exact List.mem_toFinset.2 (hc i)
    have h5 := hinv.2.2.2.2
    rw [List.take_length] at h5
    unfold scanCount at h5
    simp at h5
    omega
  refine ⟨hsl, fun i hi => ?_, ?_⟩
  · simpa [hq'] using (horb ⟨i, hi⟩).2
  · rw [numEnds_eq_two_mul_numStrands] at hle
    rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [Function.comp_apply, (horb _).1, List.length_map]
    omega

/-- The directions of the word of a bottom tangle diagram are those of its components. -/
theorem toSlices_pointDir (hW : IsBottomTangle w n)
    (ho : ∀ P ∈ wordPieces 0 w, P.Oriented dir)
    (hb : (linePoints w.length (2 * n)).map dir =
      (List.replicate n [((), false), ((), true)]).flatten)
    (hT : toSlices dir (wordPieces 0 w) = T.diagram.slices) :
    toSlices (pointDir w n) (wordPieces 0 w) = T.diagram.slices := by
  have h := (colour_of_slices hW.1 hT (χ := fun x => decide (dir x = pointDir w n x))
    fun P hP => (ho P hP).constant_decide_eq (hW.oriented (mem_of_mem_wordPieces hP))).2 true
    fun q hq => by
      have := List.getElem_of_eq (hb.trans hW.pointDir_bottom.symm) (i := q)
        (by simpa [linePoints] using hq)
      simpa [linePoints] using this
  rw [← hT]
  simp only [toSlices, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun P hP =>
    (P.slices_congr fun x hx => of_decide_eq_true (h P hP x hx)).symm)

end BottomTangle

end Sliced

end Diagram

open Diagram Diagram.Sliced in
/-- Every diagram of a bottom tangle is the diagram of a sliced word. -/
theorem Canon.BottomTangleDiagram.exists_toDiagram_eq {n : ℕ} (T : Canon.BottomTangleDiagram n) :
    ∃ (w : List (List Elementary)) (hw : IsBottomTangle w n), hw.toDiagram = T := by
  obtain ⟨w, dir, hsl, ho, hb, hT⟩ := exists_word_of_isPath T.diagram.isPath
  rw [show ((List.replicate n [((), false), ((), true)]).flatten).length = 2 * n by
    simp [Nat.mul_comm]] at hsl hb
  have hw := isBottomTangle_of_slices hsl hT
  refine ⟨w, hw, ?_⟩
  obtain ⟨⟨xs, hxs⟩, hbij, hpair⟩ := T
  have h := toSlices_pointDir hw ho hb hT
  subst h
  rfl

/-
The invariant of the scan of a sliced word, row by row.
-/
import Canon.Lemmas.Diagram.SlicedScanOK
import Canon.Lemmas.Diagram.SlicedChainStep

/-!
# The invariant of the scan, row by row

Reading one piece keeps the state of the scan of a sliced word well formed
(`Diagram.Sliced.scanOK_pieceStep`) and keeps the invariant of the scan
(`Diagram.Sliced.chainInv_pieceStep`).  This file carries the two facts through a row, from one
row to the next, and through the whole word.

## Main results

* `Diagram.Sliced.chainInv_rowScan`: reading the rest of a row.
* `Diagram.Sliced.chainInv_succ`: a row that has been read completely, seen from the next row.
* `Diagram.Sliced.chainInv_scanFrom`: reading the rows of a word from a given row on.
* `Diagram.Sliced.chainInv_scan`: the scan of a sliced word without upper ends ends in a well
  formed state that satisfies the invariant for the whole word.
-/

namespace Diagram

namespace Sliced

/-- Reading the rest of the row `i`, after its pieces `s₁`, keeps the state of the scan well
formed and keeps the invariant of the scan. -/
theorem chainInv_rowScan (w : List (List Elementary)) (i : ℕ) (s₁ rest : List Elementary)
    (hrow : w[i]? = some (s₁ ++ rest)) (st : ScanState) (r : ℕ)
    (hst : ScanOK st (simpleEnds s₁ false + simpleEnds rest true + r))
    (h : ChainInv w i s₁ st) :
    ScanOK (rowScan i rest (simpleEnds s₁ true) (simpleEnds s₁ false) st)
        (simpleEnds (s₁ ++ rest) false + r) ∧
      ChainInv w i (s₁ ++ rest)
        (rowScan i rest (simpleEnds s₁ true) (simpleEnds s₁ false) st) := by
  induction rest generalizing s₁ st with
  | nil =>
    rw [List.append_nil]
    refine ⟨?_, h⟩
    have h0 : simpleEnds [] true = 0 := rfl
    rw [h0, Nat.add_zero] at hst
    exact hst
  | cons e rest ih =>
    have hrow' : w[i]? = some ((s₁ ++ [e]) ++ rest) := by
      rw [List.append_assoc]
      exact hrow
    have hst' : ScanOK st (simpleEnds s₁ false + e.ends true + (simpleEnds rest true + r)) := by
      have hN : simpleEnds s₁ false + simpleEnds (e :: rest) true + r =
          simpleEnds s₁ false + e.ends true + (simpleEnds rest true + r) := by
        rw [simpleEnds_cons]
        omega
      rw [← hN]
      exact hst
    have h1 := scanOK_pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st _ hst'
    have h2 := chainInv_pieceStep w i s₁ rest e hrow st _ hst' (Nat.le_add_right _ _) h
    have h3 := ih (s₁ ++ [e]) hrow'
      (pieceStep i (simpleEnds s₁ true) (simpleEnds s₁ false) e st)
      (by
        rw [simpleEnds_append_singleton, Nat.add_assoc]
        exact h1) h2
    rw [simpleEnds_append_singleton, simpleEnds_append_singleton, List.append_assoc] at h3
    exact h3

/-- Once the row `i` has been read completely, a strand that goes up from a place of the boundary
enters the same piece whether the boundary is seen from the row `i` or from the row below. -/
private theorem upEnt_succ (i : ℕ) (row : List Elementary) {x : ℕ} (hx : x < simpleEnds row false) :
    upEnt (i + 1) (simpleEnds [] true) (simpleEnds [] false) x =
      upEnt i (simpleEnds row true) (simpleEnds row false) x := by
  have h0 : ∀ b, simpleEnds [] b = 0 := fun _ => rfl
  rw [upEnt, upEnt, if_pos hx, h0, h0, if_neg (Nat.not_lt_zero x)]
  simp

/-- Once the row `i` has been read completely, a strand that goes down from a place of the
boundary enters the same piece whether the boundary is seen from the row `i` or from the row
below. -/
private theorem downEnt_succ (i : ℕ) (row : List Elementary) {x : ℕ}
    (hx : x < simpleEnds row false) :
    downEnt (i + 1) (simpleEnds [] true) (simpleEnds [] false) x =
      downEnt i (simpleEnds row true) (simpleEnds row false) x := by
  have h0 : ∀ b, simpleEnds [] b = 0 := fun _ => rfl
  rw [downEnt, downEnt, if_pos hx, h0, h0, if_neg (Nat.not_lt_zero x)]
  simp

/-- A path of events between two places of the boundary of a row that has been read completely
is a path between the same places seen from the row below. -/
private theorem PathOK.succ {w : List (List Elementary)} {i : ℕ} {row : List Elementary} {p q : ℕ}
    {F : List Event} (hp : p < simpleEnds row false) (hq : q < simpleEnds row false)
    (h : PathOK w i (simpleEnds row true) (simpleEnds row false) p q F) :
    PathOK w (i + 1) (simpleEnds [] true) (simpleEnds [] false) p q F := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, h3, h4⟩
  · rw [upEnt_succ i row hp]
    exact h1
  · rw [downEnt_succ i row hq]
    exact h2

/-- A row that has been read completely, seen from the next row: the invariant of the scan
after the row `i` is the invariant before the row `i + 1`. -/
theorem chainInv_succ (w : List (List Elementary)) (i : ℕ) (row : List Elementary)
    (hrow : w[i]? = some row) (st : ScanState) (hst : ScanOK st (simpleEnds row false))
    (h : ChainInv w i row st) : ChainInv w (i + 1) [] st := by
  obtain ⟨hcnt, harc, hlen, hne, hsum⟩ := h
  have htake : w.take (i + 1) = w.take i ++ [row] := by
    rw [List.take_add_one, hrow]
    rfl
  refine ⟨?_, fun c hc => ?_, hlen, hne, ?_⟩
  · rw [hcnt, crossingsBefore, crossingsBefore, htake]
    simp
  · have hc1 : c.1 < simpleEnds row false :=
      (hst.2.1 _).1 (mem_arcEnds.2 ⟨c, hc, Or.inl rfl⟩)
    have hc2 : c.2.1 < simpleEnds row false :=
      (hst.2.1 _).1 (mem_arcEnds.2 ⟨c, hc, Or.inr rfl⟩)
    exact ⟨(harc c hc).1.succ hc1 hc2, (harc c hc).2.succ hc2 hc1⟩
  · rw [hsum, htake, numStrands, numStrands]
    simp

/-- Reading the rows `i`, `i + 1`, … of a word whose rows from the row `i` on fit together keeps
the state of the scan well formed and leads to the invariant of the scan at the end of the
word. -/
theorem chainInv_scanFrom (w : List (List Elementary)) (i : ℕ) (hi : i ≤ w.length) (bot N : ℕ)
    (hsl : IsSliced (w.drop i) bot N) (st : ScanState) (hst : ScanOK st N)
    (h : ChainInv w i [] st) :
    ScanOK (scanFrom i (w.drop i) st) bot ∧
      ChainInv w w.length [] (scanFrom i (w.drop i) st) := by
  induction hn : w.length - i generalizing i N st with
  | zero =>
    have hi' : i = w.length := by omega
    subst hi'
    rw [List.drop_length] at hsl ⊢
    have hb : bot = N := hsl
    subst hb
    exact ⟨hst, h⟩
  | succ n ih =>
    have hi' : i < w.length := by omega
    have hrow : w[i]? = some ([] ++ w[i]) := by
      rw [List.nil_append]
      exact List.getElem?_eq_getElem hi'
    rw [List.drop_eq_getElem_cons hi'] at hsl ⊢
    obtain ⟨hN, hsl'⟩ := hsl
    have h0 : ∀ b, simpleEnds [] b = 0 := fun _ => rfl
    have h1 := chainInv_rowScan w i [] w[i] hrow st 0 (by
      rw [h0, Nat.zero_add, Nat.add_zero, hN]
      exact hst) h
    rw [List.nil_append, Nat.add_zero, h0, h0] at h1
    have h2 := chainInv_succ w i w[i] (List.getElem?_eq_getElem hi') _ h1.1 h1.2
    exact ih (i + 1) hi' _ hsl' _ h1.1 h2 (by omega)

/-- **The invariant of the scan.**  The scan of a sliced word without upper ends ends in a well
formed state that satisfies the invariant of the scan for the whole word. -/
theorem chainInv_scan (w : List (List Elementary)) (bot : ℕ) (hsl : IsSliced w bot 0) :
    ScanOK (scan w) bot ∧ ChainInv w w.length [] (scan w) := by
  refine chainInv_scanFrom w 0 (Nat.zero_le _) bot 0 hsl ([], [], 0) scanOK_nil ?_
  refine ⟨?_, fun c hc => ?_, fun c hc => ?_, fun L hL => ?_, ?_⟩
  · simp [crossingsBefore]
  · simp at hc
  · simp at hc
  · simp at hL
  · simp [scanCount, numStrands]

end Sliced

end Diagram

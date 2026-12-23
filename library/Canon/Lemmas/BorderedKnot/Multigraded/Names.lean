/-
The strands through the points of the lines above and below a row.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.FurtherNotions.UpperDiagram

/-!
# The strands through the points of two neighbouring lines

A row of a diagram joins the points of the lines above and below it.  At a crossing two neighbouring
points change places, the two ends of a maximum or of a minimum lie on one strand, and the other
points go on to the next line.

## Main results

* `ComparisonTheorems.Strands.strandAt_crossing`, `ComparisonTheorems.Strands.strandAt_maximum`,
  `ComparisonTheorems.Strands.strandAt_minimum`: the strands on the two sides of a row.
-/

namespace ComparisonTheorems.Strands

open BorderedKnot Diagram IteratedProduct

variable {D : MarkedSlicedDiagram} {i j : ℕ}

/-- The two ends of an arc of a row lie on one strand. -/
theorem strandAt_through (hj : j < i) {x y : Bool × ℕ}
    (h : simpleThrough (Sliced.layer D.word j) x = y) :
    strandAt D i (if x.1 then j else j + 1) (x.2 + 1) =
      strandAt D i (if y.1 then j else j + 1) (y.2 + 1) :=
  Quot.sound ⟨j, hj, x, by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- A row with a piece between `q` and `r` vertical strands. -/
theorem simpleThrough_row {e : Elementary} {q r a : ℕ} (side : Bool)
    (ha : a < q + e.ends side + r) :
    simpleThrough (List.replicate q .id ++ e :: List.replicate r .id) (side, a) =
      if a < q then (!side, a)
      else if a < q + e.ends side then
        ((e.through (side, a - q)).1, q + (e.through (side, a - q)).2)
      else (!side, a - e.ends side + e.ends (!side)) := by
  split_ifs with h1 h2
  · exact simpleThrough_replicate_left _ _ _ _ h1
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    rw [simpleThrough_replicate_right, simpleThrough, if_pos (by simpa using h2)]
    simp
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
    rw [add_assoc, simpleThrough_replicate_right, simpleThrough_cons_replicate _ _ _ _ (by omega)]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The form of a row of a diagram and the numbers of points on its two sides. -/
theorem exists_layer_eq (hj : j < D.word.length) :
    ∃ q r, let s := Sliced.layer D.word j
      s = List.replicate q .id ++ pieceKind s :: List.replicate r .id ∧ pieceIndex s = q + 1 ∧
        (D.dir.getD j []).length = q + (pieceKind s).ends true + r ∧
          (D.dir.getD (j + 1) []).length = q + (pieceKind s).ends false + r := by
  have hs : (Sliced.layer D.word j).countP (fun e => e ≠ Elementary.id) = 1 := D.closed.2 _ (by
    rw [Sliced.layer, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)
  obtain ⟨h1, h2⟩ := length_of_orientedRow (StateSum.IsOrientation.orientedRow_layer D.oriented hj)
  obtain ⟨r, -, h⟩ := StateSum.exists_eq_replicate hs
  rw [← pieceKind_eq_turnPiece] at h
  have hends : ∀ side, simpleEnds (Sliced.layer D.word j) side =
      StateSum.turnAt (Sliced.layer D.word j) + (pieceKind (Sliced.layer D.word j)).ends side + r :=
    fun side => by
      conv_lhs => rw [h]
      rw [simpleEnds_replicate_append, simpleEnds_cons, Diagram.simpleEnds_replicate, add_assoc]
  exact ⟨_, r, h, rfl, h1.trans (hends true), h2.trans (hends false)⟩

/-- **At a crossing the strands change places.** -/
theorem strandAt_crossing (hj : j < i) (hjw : j < D.word.length)
    (h : pieceKind (Sliced.layer D.word j) = .crossPos ∨
      pieceKind (Sliced.layer D.word j) = .crossNeg) {t : ℕ}
    (ht : t ∈ Finset.Icc 1 (D.dir.getD j []).length) :
    strandAt D i j t = strandAt D i (j + 1) (Equiv.swap (pieceIndex (Sliced.layer D.word j))
      (pieceIndex (Sliced.layer D.word j) + 1) t) := by
  obtain ⟨q, r, h1, h2, h3, -⟩ := exists_layer_eq hjw
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hs := simpleThrough_row (e := pieceKind (Sliced.layer D.word j)) (q := q) (r := r) (a := a)
    true (by omega)
  rw [← h1] at hs
  have key := strandAt_through hj hs
  rw [h2]
  refine key.trans ?_
  rcases h with h | h <;> simp only [h, Elementary.ends, Elementary.through, Equiv.swap_apply_def]
  · grind
  · grind

/-- **The two ends of a maximum lie on one strand**, and the other strands go on. -/
theorem strandAt_maximum (hj : j < i) (hjw : j < D.word.length)
    (h : pieceKind (Sliced.layer D.word j) = .max) :
    let c := pieceIndex (Sliced.layer D.word j)
    strandAt D i (j + 1) c = strandAt D i (j + 1) (c + 1) ∧
      ∀ t ∈ Finset.Icc 1 (D.dir.getD j []).length,
        strandAt D i j t = strandAt D i (j + 1) (shiftUp c t) := by
  obtain ⟨q, r, h1, h2, h3, -⟩ := exists_layer_eq hjw
  rw [h] at h1 h3
  refine ⟨?_, fun t ht => ?_⟩
  · have hs := simpleThrough_row (e := .max) (q := q) (r := r) (a := q) false
      (by simp [Elementary.ends]; omega)
    rw [← h1] at hs
    rw [h2]
    refine (strandAt_through hj hs).trans ?_
    simp [Elementary.ends, Elementary.through]
  · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    have hs := simpleThrough_row (e := .max) (q := q) (r := r) (a := a) true (by omega)
    rw [← h1] at hs
    rw [h2]
    refine (strandAt_through hj hs).trans ?_
    simp only [Elementary.ends, Elementary.through, shiftUp]
    grind

/-- **The two ends of a minimum lie on one strand**, and the other strands go on. -/
theorem strandAt_minimum (hj : j < i) (hjw : j < D.word.length)
    (h : pieceKind (Sliced.layer D.word j) = .min) :
    let c := pieceIndex (Sliced.layer D.word j)
    strandAt D i j c = strandAt D i j (c + 1) ∧
      ∀ t ∈ Finset.Icc 1 (D.dir.getD (j + 1) []).length,
        strandAt D i (j + 1) t = strandAt D i j (shiftUp c t) := by
  obtain ⟨q, r, h1, h2, -, h3⟩ := exists_layer_eq hjw
  rw [h] at h1 h3
  refine ⟨?_, fun t ht => ?_⟩
  · have hs := simpleThrough_row (e := .min) (q := q) (r := r) (a := q) true
      (by simp [Elementary.ends]; omega)
    rw [← h1] at hs
    rw [h2]
    refine (strandAt_through hj hs).trans ?_
    simp [Elementary.ends, Elementary.through]
  · obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    have hs := simpleThrough_row (e := .min) (q := q) (r := r) (a := a) false (by omega)
    rw [← h1] at hs
    rw [h2]
    refine (strandAt_through hj hs).trans ?_
    simp only [Elementary.ends, Elementary.through, shiftUp]
    grind

end ComparisonTheorems.Strands

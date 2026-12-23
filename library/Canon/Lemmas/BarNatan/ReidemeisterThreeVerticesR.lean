import Canon.Lemmas.BarNatan.CurveTable
import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# The smoothings of the triangle after the third Reidemeister move

The arcs and the number of loops of the eight smoothings of the triangle after the move, its
odd strands being over: they are those of the models `BarNatan.triModelR`.  The curves of each
smoothing are described by two tables (`BarNatan.IsCurveTable`), in the numbering of the marked
points in which the triangle is given.
-/

namespace BarNatan

open TangleDiagram

/-- The marked points of the triangle after the move at the other ends of its arcs. -/
def triDartsR : List ℕ := [6, 7, 11, 12, 16, 17, 0, 1, 10, 14, 8, 2, 3, 15, 9, 13, 4, 5]

/-- The arcs of the triangle after the move, in numbers. -/
theorem val_triArcs'_pair (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    (pointEquiv 6 3 (triArcs'.pair x) : ℕ) = tableEntry triDartsR (pointEquiv 6 3 x) := by
  revert x
  decide +kernel

/-- The curves of the smoothing `000` of the triangle after the move. -/
theorem triTableR_000 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![false, false, false]
      (triModelR ![false, false, false]).pair
      (tableEntry [0, 0, 2, 2, 4, 4, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 3, 4, 2, 1, 1, 2, 4, 3, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `000` of the triangle after the
move. -/
theorem triVertexR_000 :
    (∀ q, (triArcs'.smoothing (triO ![false, false, false])).pair q = ![1, 0, 3, 2, 5, 4] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![false, false, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_000.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_000.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `001` of the triangle after the move. -/
theorem triTableR_001 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![false, false, true]
      (triModelR ![false, false, true]).pair
      (tableEntry [0, 0, 2, 3, 3, 2, 0, 0, 2, 2, 2, 2, 3, 3, 2, 3, 3, 2])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 2, 1, 1, 2, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `001` of the triangle after the
move. -/
theorem triVertexR_001 :
    (∀ q, (triArcs'.smoothing (triO ![false, false, true])).pair q = ![1, 0, 5, 4, 3, 2] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![false, false, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_001.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_001.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `010` of the triangle after the move. -/
theorem triTableR_010 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![false, true, false]
      (triModelR ![false, true, false]).pair
      (tableEntry [0, 0, 2, 2, 4, 4, 0, 0, 6, 6, 6, 2, 2, 6, 6, 6, 4, 4])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 2, 2, 3, 1, 1]) 8 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `010` of the triangle after the
move. -/
theorem triVertexR_010 :
    (∀ q, (triArcs'.smoothing (triO ![false, true, false])).pair q = ![1, 0, 3, 2, 5, 4] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![false, true, false])).Loop = Fintype.card (Fin 1) :=
  ⟨triTableR_010.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_010.card_loop_eq_one val_triArcs'_pair (c := 0) (p := 2) (by decide +kernel) rfl⟩

/-- The curves of the smoothing `011` of the triangle after the move. -/
theorem triTableR_011 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![false, true, true]
      (triModelR ![false, true, true]).pair
      (tableEntry [0, 0, 2, 2, 4, 4, 0, 0, 4, 4, 4, 2, 2, 4, 4, 4, 4, 4])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 4, 3, 4, 1, 1, 3, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `011` of the triangle after the
move. -/
theorem triVertexR_011 :
    (∀ q, (triArcs'.smoothing (triO ![false, true, true])).pair q = ![1, 0, 3, 2, 5, 4] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![false, true, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_011.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_011.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `100` of the triangle after the move. -/
theorem triTableR_100 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![true, false, false]
      (triModelR ![true, false, false]).pair
      (tableEntry [0, 1, 1, 0, 4, 4, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 2, 3, 3, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `100` of the triangle after the
move. -/
theorem triVertexR_100 :
    (∀ q, (triArcs'.smoothing (triO ![true, false, false])).pair q = ![3, 2, 1, 0, 5, 4] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![true, false, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_100.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_100.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `101` of the triangle after the move. -/
theorem triTableR_101 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![true, false, true]
      (triModelR ![true, false, true]).pair
      (tableEntry [0, 1, 1, 3, 3, 0, 0, 1, 1, 0, 1, 1, 3, 3, 0, 3, 3, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `101` of the triangle after the
move. -/
theorem triVertexR_101 :
    (∀ q, (triArcs'.smoothing (triO ![true, false, true])).pair q = ![5, 2, 1, 4, 3, 0] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![true, false, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_101.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_101.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `110` of the triangle after the move. -/
theorem triTableR_110 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![true, true, false]
      (triModelR ![true, true, false]).pair
      (tableEntry [0, 0, 2, 2, 4, 4, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 4, 4])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 1, 1, 4, 3, 4, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `110` of the triangle after the
move. -/
theorem triVertexR_110 :
    (∀ q, (triArcs'.smoothing (triO ![true, true, false])).pair q = ![1, 0, 3, 2, 5, 4] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![true, true, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_110.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_110.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

/-- The curves of the smoothing `111` of the triangle after the move. -/
theorem triTableR_111 :
    IsCurveTable (tableEntry triDartsR) (fun _ => true) ![true, true, true]
      (triModelR ![true, true, true]).pair
      (tableEntry [0, 1, 2, 2, 1, 0, 0, 1, 1, 0, 1, 2, 2, 1, 0, 1, 1, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 1, 1, 3, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `111` of the triangle after the
move. -/
theorem triVertexR_111 :
    (∀ q, (triArcs'.smoothing (triO ![true, true, true])).pair q = ![5, 4, 3, 2, 1, 0] q) ∧
      Fintype.card (triArcs'.smoothing (triO ![true, true, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableR_111.smoothing_pair val_triArcs'_pair triArcs'_isDrawable,
    triTableR_111.card_loop_eq_zero val_triArcs'_pair rfl (by decide)⟩

end BarNatan

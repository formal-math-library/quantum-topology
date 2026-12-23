import Canon.Lemmas.BarNatan.CurveTable
import Canon.Lemmas.BarNatan.ReidemeisterThreeDefs

/-!
# The smoothings of the triangle before the third Reidemeister move

The arcs and the number of loops of the eight smoothings of the triangle before the move, its
odd strands being over: they are those of the models `BarNatan.triModelL`.  The curves of each
smoothing are described by two tables (`BarNatan.IsCurveTable`), in the numbering of the marked
points in which the triangle is given.
-/

namespace BarNatan

open TangleDiagram

/-- The marked points of the triangle before the move at the other ends of its arcs. -/
def triDartsL : List ℕ := [10, 14, 15, 8, 9, 13, 12, 16, 3, 4, 0, 17, 6, 5, 1, 2, 7, 11]

/-- The arcs of the triangle before the move, in numbers. -/
theorem val_triArcs_pair (x : ArcEnd (Fin 3) (fun _ => 4) 6) :
    (pointEquiv 6 3 (triArcs.pair x) : ℕ) = tableEntry triDartsL (pointEquiv 6 3 x) := by
  revert x
  decide +kernel

/-- The curves of the smoothing `000` of the triangle before the move. -/
theorem triTableL_000 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![false, false, false]
      (triModelL ![false, false, false]).pair
      (tableEntry [0, 1, 1, 3, 3, 0, 0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 3, 4, 1, 1, 1, 2, 2, 1, 1, 1, 4, 3]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `000` of the triangle before the
move. -/
theorem triVertexL_000 :
    (∀ q, (triArcs.smoothing (triO ![false, false, false])).pair q = ![5, 2, 1, 4, 3, 0] q) ∧
      Fintype.card (triArcs.smoothing (triO ![false, false, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_000.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_000.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `001` of the triangle before the move. -/
theorem triTableL_001 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![false, false, true]
      (triModelL ![false, false, true]).pair
      (tableEntry [0, 0, 2, 3, 3, 2, 2, 2, 3, 3, 0, 0, 2, 2, 0, 2, 2, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 3, 3, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `001` of the triangle before the
move. -/
theorem triVertexL_001 :
    (∀ q, (triArcs.smoothing (triO ![false, false, true])).pair q = ![1, 0, 5, 4, 3, 2] q) ∧
      Fintype.card (triArcs.smoothing (triO ![false, false, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_001.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_001.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `010` of the triangle before the move. -/
theorem triTableL_010 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![false, true, false]
      (triModelL ![false, true, false]).pair
      (tableEntry [0, 1, 1, 3, 3, 0, 6, 6, 3, 3, 0, 6, 6, 0, 1, 1, 6, 6])
      (tableEntry [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 3]) 6 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `010` of the triangle before the
move. -/
theorem triVertexL_010 :
    (∀ q, (triArcs.smoothing (triO ![false, true, false])).pair q = ![5, 2, 1, 4, 3, 0] q) ∧
      Fintype.card (triArcs.smoothing (triO ![false, true, false])).Loop = Fintype.card (Fin 1) :=
  ⟨triTableL_010.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_010.card_loop_eq_one val_triArcs_pair (c := 0) (p := 0) (by decide +kernel) rfl⟩

/-- The curves of the smoothing `011` of the triangle before the move. -/
theorem triTableL_011 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![false, true, true]
      (triModelL ![false, true, true]).pair
      (tableEntry [0, 1, 1, 3, 3, 0, 1, 1, 3, 3, 0, 1, 1, 0, 1, 1, 1, 1])
      (tableEntry [0, 0, 0, 0, 0, 0, 4, 3, 1, 1, 1, 3, 4, 1, 1, 1, 2, 2]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `011` of the triangle before the
move. -/
theorem triVertexL_011 :
    (∀ q, (triArcs.smoothing (triO ![false, true, true])).pair q = ![5, 2, 1, 4, 3, 0] q) ∧
      Fintype.card (triArcs.smoothing (triO ![false, true, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_011.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_011.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `100` of the triangle before the move. -/
theorem triTableL_100 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![true, false, false]
      (triModelL ![true, false, false]).pair
      (tableEntry [0, 1, 1, 0, 4, 4, 4, 0, 0, 4, 0, 0, 4, 4, 1, 1, 0, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 3, 3]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `100` of the triangle before the
move. -/
theorem triVertexL_100 :
    (∀ q, (triArcs.smoothing (triO ![true, false, false])).pair q = ![3, 2, 1, 0, 5, 4] q) ∧
      Fintype.card (triArcs.smoothing (triO ![true, false, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_100.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_100.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `101` of the triangle before the move. -/
theorem triTableL_101 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![true, false, true]
      (triModelL ![true, false, true]).pair
      (tableEntry [0, 0, 2, 2, 4, 4, 4, 2, 2, 4, 0, 0, 4, 4, 0, 2, 2, 0])
      (tableEntry [0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `101` of the triangle before the
move. -/
theorem triVertexL_101 :
    (∀ q, (triArcs.smoothing (triO ![true, false, true])).pair q = ![1, 0, 3, 2, 5, 4] q) ∧
      Fintype.card (triArcs.smoothing (triO ![true, false, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_101.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_101.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `110` of the triangle before the move. -/
theorem triTableL_110 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![true, true, false]
      (triModelL ![true, true, false]).pair
      (tableEntry [0, 1, 1, 3, 3, 0, 3, 3, 3, 3, 0, 3, 3, 0, 1, 1, 3, 3])
      (tableEntry [0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 4, 3, 1, 1, 1, 3, 4]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `110` of the triangle before the
move. -/
theorem triVertexL_110 :
    (∀ q, (triArcs.smoothing (triO ![true, true, false])).pair q = ![5, 2, 1, 4, 3, 0] q) ∧
      Fintype.card (triArcs.smoothing (triO ![true, true, false])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_110.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_110.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

/-- The curves of the smoothing `111` of the triangle before the move. -/
theorem triTableL_111 :
    IsCurveTable (tableEntry triDartsL) (fun _ => true) ![true, true, true]
      (triModelL ![true, true, true]).pair
      (tableEntry [0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 1, 1, 0, 1, 2, 2, 1])
      (tableEntry [0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 1, 2, 2]) 0 := by
  constructor <;> decide +kernel

/-- The arcs and the number of loops of the smoothing `111` of the triangle before the
move. -/
theorem triVertexL_111 :
    (∀ q, (triArcs.smoothing (triO ![true, true, true])).pair q = ![5, 4, 3, 2, 1, 0] q) ∧
      Fintype.card (triArcs.smoothing (triO ![true, true, true])).Loop = Fintype.card (Fin 0) :=
  ⟨triTableL_111.smoothing_pair val_triArcs_pair triArcs_isDrawable,
    triTableL_111.card_loop_eq_zero val_triArcs_pair rfl (by decide)⟩

end BarNatan

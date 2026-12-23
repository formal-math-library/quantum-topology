/-
A plaquette on the dumbbell graph of the sphere.
-/
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Canon.CombinatorialMap.Branching

/-!
# A plaquette that passes one of two vertices

* `CombinatorialMapB.Dumbbell.dumbbell`: two loops joined by an edge, drawn in the sphere.
* `CombinatorialMapB.Dumbbell.loopSystem`: one plaquette on the top sheet along the first loop.
  It passes the first vertex alone, and runs along the first edge alone.
-/

namespace CombinatorialMapB

namespace Dumbbell

/-- Two loops at two vertices joined by an edge, drawn in the sphere. -/
def dumbbell : CombinatorialMapB (Fin 6) (Fin 2) (Fin 3) (Fin 3) :=
  ofTables ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
    ⟨![1, 0, 3, 2, 5, 4], ![1, 0, 3, 2, 5, 4], by decide, by decide⟩
    ![0, 0, 0, 1, 1, 1] ![0, 0, 1, 1, 2, 2] ![0, 1, 1, 1, 2, 1] 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Both loops leave by their first dart and the edge between them leaves the first vertex. -/
abbrev dumbbellBranching : {dir : Fin 3 → Fin 6 // dumbbell.IsBranching dir} :=
  ⟨![0, 2, 4], by decide⟩

/-- One point on the top sheet on each side of the first loop. -/
abbrev loopMid (e : Fin 3) (top : Bool) : ℕ := bif top && decide (e = 0) then 1 else 0

/-- The chord joins the two ends of the first loop. -/
def loopTable (d : Fin 6) (c top : Bool) : Fin 6 × Bool :=
  if c = false ∧ top = true ∧ (d = 0 ∨ d = 1) then (if d = 0 then 1 else 0, false) else (d, c)

set_option synthInstance.maxSize 2000 in
/-- The plaquette along the first loop. -/
def loopSystem : dumbbell.PlaquetteSystem (Fin 1) where
  trivalent := by decide
  mid := loopMid
  corner := fun _ => 0
  chord := ⟨pairingOfTable loopTable (by decide), pairingOfTable loopTable (by decide),
    by decide, by decide⟩
  start _ := ⟨0, false, true, ⟨0, by decide⟩⟩
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 1 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 1 (by decide) (by decide) (by decide)

end Dumbbell

end CombinatorialMapB

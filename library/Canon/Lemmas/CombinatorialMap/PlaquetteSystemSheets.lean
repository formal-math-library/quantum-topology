/-
Plaquette systems with several points on both sheets of an edge and on a corner.
-/
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples

/-!
# Plaquette systems with several points on a side

Three loops along two edges of the theta graph, one above them and two below, and two parallel
loops that lie over one edge and under the other.

* `ThetaSphere.sheetsSystem`: both sheets of an edge carry points, a different number each.
* `ThetaSphere.doubleLinkedSystem`: two corners carry two points each.
-/

namespace CombinatorialMapB

namespace ThetaSphere

/-- The points of three loops along the edges `0` and `1`: one on the top sheet and two on the
bottom sheet. -/
abbrev sheetsMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![1, 1, 0] e else ![2, 2, 0] e

set_option synthInstance.maxSize 2000 in
/-- Three loops along the edges `0` and `1`, one over them and two under them. -/
def sheetsSystem : thetaSphere.PlaquetteSystem (Fin 3) where
  trivalent := by decide
  mid := sheetsMid
  corner := fun _ => 0
  chord := ⟨pairingOfTable (fun d c _ => (bif c then d else ![1, 0, 2, 4, 3, 5] d, c)) (by decide),
    pairingOfTable (fun d c _ => (bif c then d else ![1, 0, 2, 4, 3, 5] d, c)) (by decide), by decide,
    by decide⟩
  start := ![⟨0, false, true, ⟨0, Nat.one_pos⟩⟩, ⟨0, false, false, ⟨0, Nat.two_pos⟩⟩,
    ⟨0, false, false, ⟨1, Nat.one_lt_two⟩⟩]
  chord_chord := by decide
  chord_ne := by decide
  chord_vert := by decide
  chord_sheet := by decide
  noncrossing := by decide
  start_mid := by decide
  once := once_of_periodic _ _ 2 (by decide) (by decide) (by decide)
  cover := cover_of_periodic _ _ 2 (by decide) (by decide) (by decide)

/-- The points of two loops that lie over the edge `0` and under the edge `1`. -/
abbrev doubleLinkedMid (e : Fin 3) (top : Bool) : ℕ := bif top then ![2, 0, 0] e else ![0, 2, 0] e

set_option synthInstance.maxSize 2000 in
/-- Two parallel loops that lie over the edge `0` and under the edge `1`: they pass the same two
corners. -/
def doubleLinkedSystem : thetaSphere.PlaquetteSystem (Fin 2) where
  trivalent := by decide
  mid := doubleLinkedMid
  corner := ![2, 0, 0, 2, 0, 0]
  chord := ⟨pairingOfTable linkedTable (by decide), pairingOfTable linkedTable (by decide),
    by decide +kernel, by decide +kernel⟩
  start p := ⟨0, false, true, p⟩
  chord_chord := by decide +kernel
  chord_ne := by decide +kernel
  chord_vert := by decide +kernel
  chord_sheet := by decide +kernel
  noncrossing := by decide +kernel
  start_mid := by decide
  once := once_of_periodic _ _ 4 (by decide) (by decide +kernel) (by decide +kernel)
  cover := cover_of_periodic _ _ 4 (by decide) (by decide +kernel) (by decide +kernel)

end ThetaSphere

end CombinatorialMapB

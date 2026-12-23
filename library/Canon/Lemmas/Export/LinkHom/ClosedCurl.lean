/-
The diagram of the unknot with one crossing, and its alternately coloured resolution.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.OrientedTangle
import Canon.Diagram.Resolve
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.WireAct

/-!
# The unknot with one crossing

A strand with a curl, closed up, with the colouring of the two circles of its oriented resolution.

## Main results

* `Export.ClosedCurl.diagram`, `Export.ClosedCurl.colour`.
* `Export.ClosedCurl.sameNames`: every diagram is renumbered to itself by the identity.
* `Export.ClosedCurl.rotation`: the darts of the curl renumbered by a half turn.
-/

open BarNatan Sum

namespace Export.ClosedCurl

/-- The curl with its two ends joined: the dart `0` to the dart `3` outside, the dart `2` to the
dart `1` by the curl. -/
def diagram (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram :=
    TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => b) 3 ![1, 0, 2, 0] 1
  start := OrientedTangleDiagram.tableStart 0 1 ![false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The inner circle of the oriented resolution, through the darts `1` and `2`, has the colour
`true`, the outer one the colour `false`. -/
def colour (b : Bool) :
    (diagram b).toCode.1.Dart ⊕ Fin (diagram b).toCode.1.loops → Bool :=
  Sum.elim (fun d => decide (d.2 = 1 ∨ d.2 = 2)) fun _ => false

/-- The colour is constant on both circles and differs at the crossing. -/
theorem colour_spec (b : Bool) :
    (∀ d, colour b (inl ((diagram b).toCode.1.edge d)) = colour b (inl d)) ∧
      (∀ d, colour b (inl ((diagram b).toCode.1.smooth
        ((diagram b).toCode.1.orientedState (diagram b).toCode.2) d)) = colour b (inl d)) ∧
      ∀ d, colour b (inl ((diagram b).toCode.1.opp d)) ≠ colour b (inl d) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro d
    obtain ⟨c, i⟩ := d
    revert c i b
    decide

/-- Keeping every name is a renumbering. -/
theorem sameNames (X : OrientedTangleDiagram []) :
    X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _) :=
  have e := fun x => TangleDiagram.relabel_refl_zero (k := 0) (n := X.numCrossings) x
  ⟨fun x => by rw [e, e], fun _ => (Bool.xor_false _).symm, fun x => by rw [e], Equiv.refl _,
    fun x => by rw [e]; rfl, rfl, fun l => (congrFun Sym2.map_id' (X.sides l)).symm, fun _ => rfl⟩

/-- The same diagram with the darts at its crossing counted from the opposite one. -/
def rotated (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram :=
    TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => b) 3 ![2, 0, 1, 0] 1
  start := OrientedTangleDiagram.tableStart 0 1 ![true, true, false, false]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := fun q => q.elim0
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- It is the closed curl renumbered by a half turn. -/
theorem rotation (b : Bool) :
    (diagram b).IsRelabelling (rotated b) (Equiv.refl _) (fun _ => 2) (Equiv.refl _) := by
  refine ⟨?_, fun c => ?_, ?_, Equiv.refl _, ?_, rfl, fun l => l.elim0, fun l => l.elim0⟩
  · rintro (q | ⟨c, i⟩)
    · exact q.elim0
    · revert c i b
      decide
  · cases b <;> rfl
  all_goals
    rintro (q | ⟨c, i⟩)
    · exact q.elim0
    · revert c i b
      decide

end Export.ClosedCurl

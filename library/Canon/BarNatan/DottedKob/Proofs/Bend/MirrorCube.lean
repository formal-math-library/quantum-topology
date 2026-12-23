/-
The cube of an oriented tangle diagram seen in a mirror.
-/
import Canon.Lemmas.BarNatan.Bend.MirrorDiagram
import Canon.Models.FurtherTheory.CobordismDual.Planar

/-!
# The cube of an oriented tangle diagram seen in a mirror

The smoothings of the mirror image of an oriented tangle diagram, and the cobordisms between them,
are those of the diagram seen in the mirror, upside down.
-/

namespace BarNatan

open FurtherTheory.CobordismDual

/-- A smoothing of a crossing seen in a mirror is the other smoothing of the crossing there. -/
def crossingMirror (oddOver b : Bool) :
    (crossingSmoothing oddOver b).Renumbering Fin.revPerm (crossingSmoothing (!oddOver) !b) where
  pair_eq := by revert oddOver b; decide
  loop := Equiv.refl _

/-- The cobordism between two smoothings of a crossing, upside down and seen in a mirror. -/
theorem isRenumbered_crossingCob (oddOver b b' : Bool) :
    Cobordism.IsRenumbered (crossingMirror oddOver b') (crossingMirror oddOver b)
      (reflect (crossingCob oddOver b b')) (crossingCob (!oddOver) (!b') !b) where
  rel_iff := by revert oddOver b b'; decide
  genus_eq _ := rfl
  closed_eq := rfl

namespace OrientedTangleDiagram

variable {s : List Bool} (X : OrientedTangleDiagram s)

/-- The state of a diagram seen in a mirror in which every crossing has the other smoothing. -/
def mirrorState (u : X.State) : X.mirrored.State := fun c => !u c

/-- **The smoothings of a diagram seen in a mirror** are those of the diagram seen in the mirror,
every crossing having the other smoothing. -/
noncomputable def smoothingMirror (u : X.State) :
    (X.smoothing u).Renumbering (mirrorEnd s) (X.mirrored.smoothing (X.mirrorState u)) :=
  ArcDiagram.smoothingRenumbering (X.arcs.renumber_pair (mirrorEnd s) fun _ => Fin.revPerm)
    X.planar X.isDrawable_mirrorArcs (Equiv.refl _) fun c => crossingMirror (X.oddOver c) (u c)

/-- **The cobordisms of the cube of a diagram seen in a mirror** are those of the cube of the
diagram, upside down and seen in the mirror. -/
theorem isRenumbered_cubeCob (u u' : X.State) :
    Cobordism.IsRenumbered (X.smoothingMirror u') (X.smoothingMirror u) (reflect (X.cubeCob u u'))
      (X.mirrored.cubeCob (X.mirrorState u') (X.mirrorState u)) := by
  have h := ArcDiagram.isRenumbered_map (X.arcs.renumber_pair (mirrorEnd s) fun _ => Fin.revPerm)
    X.planar X.isDrawable_mirrorArcs (Equiv.refl _) (fun c => crossingMirror (X.oddOver c) (u' c))
    (fun c => crossingMirror (X.oddOver c) (u c))
    fun c => isRenumbered_crossingCob (X.oddOver c) (u c) (u' c)
  rw [map_reflect] at h
  exact h

end OrientedTangleDiagram

end BarNatan

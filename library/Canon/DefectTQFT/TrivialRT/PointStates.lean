import Canon.DefectTQFT.TrivialRT.Ribbonisation
import Canon.Lemmas.FurtherTheory.RTDefect.IsoAlong

/-!
# Point defects of the trivial Reshetikhin–Turaev theory

A point defect is a state on the decorated sphere around it, an element of the space that the theory
without points assigns to this sphere, which does not change when the sphere shrinks.

## Main definitions

* `DefectTQFT.IsShell W`: the bordism `W` lies between two spheres around one point.
* `DefectTQFT.PointDefect k`: classes of decorated spheres with such states.
-/

universe u

open CategoryTheory

noncomputable section

namespace DefectTQFT

open StratifiedComplex Ribbonisation

/-- The bordism `W` is what remains of the ball on the sphere `S` when the image of an embedding of
the ball on `S'` is removed: a cylinder on `S` whose inner end an isomorphism identifies with `S'`.
-/
def IsShell {n : ℕ} {D : DefectData.{u} n} {S' S : DefectObj D} (W : DefectBordism S' S) : Prop :=
  ∃ e : Iso S'.complex S.complex, FurtherTheory.RTDefect.IsoAlong W.toPrebordism
    (Prebordism.cylinder S) e.toHomeomorph id

variable (k : Type u) [Field k]

/-- A point defect of the trivial Reshetikhin–Turaev theory: a class of decorated spheres with an
invariant state.  For every sphere of the class it has the coordinates of a vector in the space that
the theory without points assigns to this sphere: the values of shells take the coordinates on one
sphere to those on the other, and since a cylinder is a shell, its idempotent keeps them.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.26
Convention: instead of choosing a sphere in every class, the states on all spheres of the class are recorded, each of which determines the others; the theory is that with Euler weights. -/
structure PointDefect where
  /-- The class of the sphere around the point. -/
  sphere : Class (eulerRTData k).Label 1
  exists_isDefectSphere : ∃ S, .mk S = sphere ∧ IsDefectSphere (eulerRTData k).adjacency (i := 0) S
  /-- The coordinates of the state on a sphere. -/
  state (S : DefectObj (eulerRTData k)) : .mk S.complex = sphere → EndFraming S.complex →
    EndColouring S.complex → k
  value_state {S' S : DefectObj (eulerRTData k)} (hS' hS) {μ ν} (W : DefectBordism S' S)
    (d : Framing W.complex W.inMap W.outMap μ ν) :
      IsShell W → value d (state S' hS' μ) = state S hS ν

end DefectTQFT

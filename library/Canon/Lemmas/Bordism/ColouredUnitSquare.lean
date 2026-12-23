import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Bordism.UnitSquareOrientation

/-!
# The coloured unit square

The unit square `[0, 1]²` as an open-closed cobordism: black boundary `{t = 0} ∪ {t = 1}`,
coloured boundary `{s = 0} ∪ {s = 1}`, the standard orientation, and one colour on each of the
two coloured edges.

* `ColouredUnitSquare.square`: the square with colours `a` (left) and `b` (right).
* `ColouredUnitSquare.colouring_left`, `ColouredUnitSquare.colouring_right`: its colours.
* `ColouredUnitSquare.component_left_ne_right`: the two coloured edges are different components.
-/

noncomputable section

namespace ColouredUnitSquare

open Set Topology Manifold SquareTwoBordism Filter
open scoped ContDiff

/-- The unit square `[0, 1]²` as an `S`-coloured open-closed cobordism: the `⟨2⟩`-manifold of
`Canon.Lemmas.Bordism.UnitSquare` with black boundary `∂₀ = {t = 0} ∪ {t = 1}` and coloured
boundary `∂₁ = {s = 0} ∪ {s = 1}`, the standard orientation, and the colouring `γ` that gives
the component `{s = 0}` the colour `a` and the component `{s = 1}` the colour `b`.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
def square {S : Type} (a b : S) : OpenClosedCobordism.{0} S where
  carrier := Sq
  secondCountableTopology := inferInstanceAs (SecondCountableTopology (unitInterval × unitInterval))
  faces := janichStructure
  compactSpace := inferInstanceAs (CompactSpace (unitInterval × unitInterval))
  orientation := orientation
  colouring c := if continuous_side.connectedComponentsLift c then a else b

/-- The closed example: the unit square coloured `true` on its left edge and `false` on its
right edge.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
def boolSquare : OpenClosedCobordism.{0} Bool := square true false

/-- The point `(0, t)` of the left edge, a point of the coloured boundary.

Catalogue: qt-def-open-closed-cobordism. -/
def leftPt (t : unitInterval) : janichStructure.face 1 := ⟨pt 0 t, Or.inl rfl⟩

/-- The point `(1, t)` of the right edge, a point of the coloured boundary.

Catalogue: qt-def-open-closed-cobordism. -/
def rightPt (t : unitInterval) : janichStructure.face 1 := ⟨pt 1 t, Or.inr rfl⟩

/-- `γ` gives the left edge `{s = 0}` the colour `a`.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
theorem colouring_left {S : Type} (a b : S) (t : unitInterval) :
    (square a b).colouring (.mk (leftPt t)) = a := by
  show (if continuous_side.connectedComponentsLift (.mk (leftPt t)) then a else b) = a
  rw [show (ConnectedComponents.mk (leftPt t)) = ((leftPt t : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  simp [side, leftPt, sc, pt]

/-- `γ` gives the right edge `{s = 1}` the colour `b`.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
theorem colouring_right {S : Type} (a b : S) (t : unitInterval) :
    (square a b).colouring (.mk (rightPt t)) = b := by
  show (if continuous_side.connectedComponentsLift (.mk (rightPt t)) then a else b) = b
  rw [show (ConnectedComponents.mk (rightPt t)) = ((rightPt t : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  norm_num [side, rightPt, sc, pt]

/-- In the closed example the two coloured edges carry different colours.
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
theorem boolSquare_colouring_ne (t t' : unitInterval) :
    boolSquare.colouring (.mk (leftPt t)) ≠ boolSquare.colouring (.mk (rightPt t')) := by
  intro h
  have h' : true = false :=
    (colouring_left true false t).symm.trans (h.trans (colouring_right true false t'))
  exact Bool.noConfusion h'

/-- The left and right edges are different connected components of the coloured boundary
(their colours in `boolSquare` differ).
See more: Lauda–Pfeiffer, Open-closed strings, Definition 3.2, pdf p. 14.
Catalogue: qt-def-open-closed-cobordism. -/
theorem component_left_ne_right (t t' : unitInterval) :
    (ConnectedComponents.mk (leftPt t) : ConnectedComponents (janichStructure.face 1)) ≠
      .mk (rightPt t') := fun h => boolSquare_colouring_ne t t' (congrArg _ h)

end ColouredUnitSquare

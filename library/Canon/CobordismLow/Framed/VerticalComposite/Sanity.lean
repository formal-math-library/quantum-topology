import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.VerticalComp
import Canon.Lemmas.CobordismLow.CircleTwistComposite

/-!
# Tests of cylinders and vertical composites

On the framed circle, cells that turn the frame compose by adding their turns, and a cylinder is
not a composite of a cell that turns with a cylinder, in either order.
-/

noncomputable section

open Set

namespace CobordismLow.VerticalCompositeSanity

open TwistedCylinder FramedSurface

variable {X Y : FramedPoints}

/-- Moving the cylinder up or down gives the cylinder again. -/
theorem id_translate (M : FramedBordism X Y) (a : ℝ) :
    (FramedTwoBordism.id M).toSurface.translate a 0 = (FramedTwoBordism.id M).toSurface :=
  M.isHeightInvariant a

/-- The cylinder on a bordism has over each height the curve of the bordism. -/
theorem id_carrier (M : FramedBordism X Y) (q : SurfaceSpace) :
    q ∈ (FramedTwoBordism.id M).toSurface.carrier ↔
      ((0, q.2) : SurfaceSpace) ∈ M.toSurface.carrier :=
  M.mem_carrier_iff_zero q

/-- One turn followed by two turns is a composite that turns three times. -/
theorem isVertComp_twists : ∃ U, (fullTwist 1).IsVertComp (fullTwist 2) U ∧
    U.IsEquivalent (fullTwist 3) := by
  simpa using exists_isVertComp_fullTwist 1 2

/-- The cylinder is no composite of a turn and the cylinder: the lower factor is kept. -/
theorem not_isVertComp_twist_id :
    ¬ (fullTwist 1).IsVertComp (FramedTwoBordism.id circle) (FramedTwoBordism.id circle) :=
  fun h ↦ not_isEquivalent_fullTwist one_ne_zero
    ((FramedTwoBordism.isVertComp_id _ (FramedTwoBordism.id circle) rfl).isEquivalent_of_same h)

/-- The cylinder is no composite of the cylinder and a turn: the upper factor is kept. -/
theorem not_isVertComp_id_twist :
    ¬ (FramedTwoBordism.id circle).IsVertComp (fullTwist 1) (FramedTwoBordism.id circle) :=
  fun h ↦ not_isEquivalent_fullTwist one_ne_zero
    ((FramedTwoBordism.id_isVertComp (FramedTwoBordism.id circle) rfl _).isEquivalent_of_same h)

/-- A composite of two cylinders does not turn: nothing is inserted between the factors. -/
theorem not_isVertComp_id_id :
    ¬ (FramedTwoBordism.id circle).IsVertComp (FramedTwoBordism.id circle) (fullTwist 1) :=
  fun h ↦ not_isEquivalent_fullTwist one_ne_zero
    (h.isEquivalent_of_same (FramedTwoBordism.isVertComp_id _ (FramedTwoBordism.id circle) rfl))

/-- Every composable pair has a composite, and any two are isomorphic-isotopic. -/
theorem existsUnique_upTo {M N P : FramedBordism X Y} (S : FramedTwoBordism M N)
    (T : FramedTwoBordism N P) :
    (∃ U, S.IsVertComp T U) ∧
      ∀ U U', S.IsVertComp T U → S.IsVertComp T U' → U.IsEquivalent U' :=
  ⟨FramedTwoBordism.exists_isVertComp S T, fun _ _ h h' ↦ h.isEquivalent_of_same h'⟩

/-- The cylinder is a unit on both sides. -/
theorem isVertComp_units {M N : FramedBordism X Y} (S : FramedTwoBordism M N) :
    (FramedTwoBordism.id M).IsVertComp S S ∧ S.IsVertComp (FramedTwoBordism.id N) S :=
  ⟨FramedTwoBordism.id_isVertComp _ rfl S, FramedTwoBordism.isVertComp_id S _ rfl⟩

end CobordismLow.VerticalCompositeSanity

end

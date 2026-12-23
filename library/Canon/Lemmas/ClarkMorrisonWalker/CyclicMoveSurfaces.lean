/-
The surfaces of a map of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicClosure
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels

/-!
# The surfaces of a map of the cyclic closed third move

In the cyclic third move closed by three nested arcs the small circle of the first side lies at the
state `circ₀`, between `low₀` and `high₀`, and has no marks.  Named here are these states, the
minimal surfaces of the move, the cap of the small circle, the turns of products at intervals, and
turns glued on saddles.

## Main definitions

* `ClarkMorrisonWalker.CyclicClosure.inclusion`, `slideP`, `slideU`, `slideV`, `slideT`, `slideS`,
  `slideCircle`: the minimal surfaces of the move.
* `ClarkMorrisonWalker.CyclicClosure.capCircle`, `birthEdge`: the surfaces at the small circle.
-/

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram TableLabels

/-- The state of the first diagram with the given smoothings of the three crossings. -/
abbrev state₀ (x y z : Bool) : frame₀.toCode.1.State := fun k => ![x, y, z] (Fin.ofNat 3 k.val)

/-- The state of the second diagram with the given smoothings of the three crossings. -/
abbrev state₁ (x y z : Bool) : frame₁.toCode.1.State := fun k => ![x, y, z] (Fin.ofNat 3 k.val)

/-- The state before the small circle. -/
abbrev low₀ : frame₀.toCode.1.State := state₀ false false false

/-- The state with the small circle. -/
abbrev circ₀ : frame₀.toCode.1.State := state₀ false true false

/-- The state after the small circle. -/
abbrev high₀ : frame₀.toCode.1.State := state₀ true true false

/-- The state that is straight. -/
abbrev straight₀ : frame₀.toCode.1.State := state₀ true false false

/-- The state that opens the isotopy layer. -/
abbrev iso₀ : frame₀.toCode.1.State := state₀ false false true

/-- The state of the layer next to the circle. -/
abbrev isoU₀ : frame₀.toCode.1.State := state₀ false true true

/-- The state of the layer next to the straight state. -/
abbrev isoV₀ : frame₀.toCode.1.State := state₀ true false true

/-- The state that closes the isotopy layer. -/
abbrev isoT₀ : frame₀.toCode.1.State := state₀ true true true

/-- The state before the small circle on the second side. -/
abbrev low₁ : frame₁.toCode.1.State := state₁ false false false

/-- The state with the small circle on the second side. -/
abbrev circ₁ : frame₁.toCode.1.State := state₁ false true false

/-- The state after the small circle on the second side. -/
abbrev high₁ : frame₁.toCode.1.State := state₁ true true false

/-- The state that is straight on the second side. -/
abbrev straight₁ : frame₁.toCode.1.State := state₁ true false false

/-- The state that opens the isotopy layer on the second side. -/
abbrev iso₁ : frame₁.toCode.1.State := state₁ false false true

/-- The state of the layer next to the circle on the second side. -/
abbrev isoU₁ : frame₁.toCode.1.State := state₁ false true true

/-- The state of the layer next to the straight state on the second side. -/
abbrev isoV₁ : frame₁.toCode.1.State := state₁ true false true

/-- The state that closes the isotopy layer on the second side. -/
abbrev isoT₁ : frame₁.toCode.1.State := state₁ true true true

/-- The nested arc through a dart of the first diagram, `3` on the triangle. -/
def outerArc₀ (d : frame₀.toCode.1.Dart) : Fin 4 :=
  (![3, 3, 2, 1, 0, 3, 3, 0, 1, 2, 3, 3] : Fin 12 → Fin 4) (dartNo d)

/-- The nested arc through a dart of the second diagram, `3` on the triangle. -/
def outerArc₁ (d : frame₁.toCode.1.Dart) : Fin 4 :=
  (![0, 1, 3, 3, 3, 2, 2, 3, 3, 3, 1, 0] : Fin 12 → Fin 4) (dartNo d)

/-- Every dart is joined with itself except on the small circle. -/
def awayFromCircle (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 1, 5, 6, 10, 11] : List (Fin 12)).contains (dartNo u)

/-- Darts on one nested arc are joined. -/
def sameArc₀₀ (u v : frame₀.toCode.1.Dart) : Bool :=
  outerArc₀ u == outerArc₀ v && outerArc₀ u != 3

/-- Darts on one nested arc before and after the slide are joined. -/
def sameArc₀₁ (u : frame₀.toCode.1.Dart) (v : frame₁.toCode.1.Dart) : Bool :=
  outerArc₀ u == outerArc₁ v && outerArc₀ u != 3

/-- Every dart is joined with itself except on the interval of `turn1`. -/
def offTurn1 (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 1, 5, 6, 10, 11] : List (Fin 12)).contains (dartNo u)

/-- Every dart is joined with itself except on the interval of `turn2`. -/
def offTurn2 (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 1, 5, 6, 10, 11] : List (Fin 12)).contains (dartNo u)

/-- Every dart is joined with itself except on the interval of `turn3`. -/
def offTurn3 (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 1, 6, 10] : List (Fin 12)).contains (dartNo u)

/-- Every dart is joined with itself except on the interval of `turn4`. -/
def offTurn4 (u v : frame₁.toCode.1.Dart) : Bool :=
  u == v && !([2, 4] : List (Fin 12)).contains (dartNo u)

/-- Darts on one region of `squarePULeft` are joined. -/
def joinSquarePULeft (u : frame₀.toCode.1.Dart) (v : frame₀.toCode.1.Dart) : Bool :=
  (![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2] : Fin 12 → ℕ) (dartNo u) == (![2, 2, 1, 1, 1, 2, 2, 1, 1,
      1, 2, 2] : Fin 12 → ℕ) (dartNo v)

/-- Darts on one region of `squarePURight` are joined. -/
def joinSquarePURight (u : frame₁.toCode.1.Dart) (v : frame₁.toCode.1.Dart) : Bool :=
  (![0, 0, 1, 1, 1, 0, 0, 2, 1, 2, 0, 0] : Fin 12 → ℕ) (dartNo u) == (![0, 0, 3, 1, 3, 0, 0, 2, 1,
      2, 0, 0] : Fin 12 → ℕ) (dartNo v)

/-- Every dart is joined with itself except on the interval of `turn5`. -/
def offTurn5 (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 6] : List (Fin 12)).contains (dartNo u)

/-- Every dart is joined with itself except on the interval of `turn6`. -/
def offTurn6 (u v : frame₁.toCode.1.Dart) : Bool :=
  u == v && !([2, 4, 7, 9] : List (Fin 12)).contains (dartNo u)

/-- Darts on one region of `squareVTLeft` are joined. -/
def joinSquareVTLeft (u : frame₀.toCode.1.Dart) (v : frame₀.toCode.1.Dart) : Bool :=
  (![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4] : Fin 12 → ℕ) (dartNo u) == (![4, 1, 2, 3, 3, 4, 4, 3, 3,
      2, 1, 4] : Fin 12 → ℕ) (dartNo v)

/-- Darts on one region of `squareVTRight` are joined. -/
def joinSquareVTRight (u : frame₁.toCode.1.Dart) (v : frame₁.toCode.1.Dart) : Bool :=
  (![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0] : Fin 12 → ℕ) (dartNo u) == (![0, 0, 3, 1, 3, 2, 2, 3, 1,
      3, 0, 0] : Fin 12 → ℕ) (dartNo v)

/-- Every dart is joined with itself except on the interval of `turn7`. -/
def offTurn7 (u v : frame₀.toCode.1.Dart) : Bool :=
  u == v && !([0, 6] : List (Fin 12)).contains (dartNo u)

/-- Every dart is joined with itself except on the interval of `turn8`. -/
def offTurn8 (u v : frame₁.toCode.1.Dart) : Bool :=
  u == v && !([3, 8] : List (Fin 12)).contains (dartNo u)

/-- Darts on one region of `straightULeft` are joined. -/
def joinStraightULeft (u : frame₀.toCode.1.Dart) (v : frame₀.toCode.1.Dart) : Bool :=
  (![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1] : Fin 12 → ℕ) (dartNo u) == (![1, 1, 2, 2, 2, 1, 1, 2, 2,
      2, 1, 1] : Fin 12 → ℕ) (dartNo v)

/-- Darts on one region of `straightURight` are joined. -/
def joinStraightURight (u : frame₁.toCode.1.Dart) (v : frame₁.toCode.1.Dart) : Bool :=
  (![0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0] : Fin 12 → ℕ) (dartNo u) == (![0, 0, 1, 4, 1, 3, 3, 2, 4,
      2, 0, 0] : Fin 12 → ℕ) (dartNo v)

/-- Seams between two states, given by seams in the hole. -/
abbrev seams₀₀ (mate : HoleMark L₀ L₀ → HoleMark L₀ L₀) (a : frame₀.toCode.1.State)
    (b : frame₀.toCode.1.State) :
    RecordMark frame₀ a ⊕ RecordMark frame₀ b → RecordMark frame₀ a ⊕ RecordMark frame₀ b :=
  actMate code others region₀ seam₀ isRegionGluing₀ region₀ seam₀ isRegionGluing₀ mate

/-- Seams between two states, given by seams in the hole. -/
abbrev seams₀₁ (mate : HoleMark L₀ L₁ → HoleMark L₀ L₁) (a : frame₀.toCode.1.State)
    (b : frame₁.toCode.1.State) :
    RecordMark frame₀ a ⊕ RecordMark frame₁ b → RecordMark frame₀ a ⊕ RecordMark frame₁ b :=
  actMate code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁ mate

/-- Seams between two states, given by seams in the hole. -/
abbrev seams₁₁ (mate : HoleMark L₁ L₁ → HoleMark L₁ L₁) (a : frame₁.toCode.1.State)
    (b : frame₁.toCode.1.State) :
    RecordMark frame₁ a ⊕ RecordMark frame₁ b → RecordMark frame₁ a ⊕ RecordMark frame₁ b :=
  actMate code others region₁ seam₁ isRegionGluing₁ region₁ seam₁ isRegionGluing₁ mate

/-- The seams of `inclusion`. -/
def inclusionMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inl ((1 : Fin 3), false))]

/-- The seams of `inclusion` pair the marks. -/
theorem isSeamPairing_inclusion :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ inclusionMate straight₀ circ₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The minimal surface from the straight state to the state with the circle. -/
noncomputable def inclusion : DisorientedSurface (S₀ straight₀) (S₀ circ₀) :=
  Diagram.PD.stateSurface isSeamPairing_inclusion (dartJoin sameArc₀₀)

/-- The seams of `capCircle`. -/
def capCircleMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inr ((1 : Fin 3), false), inr ((1 : Fin 3), true))]

/-- The seams of `capCircle` pair the marks. -/
theorem isSeamPairing_capCircle :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ capCircleMate circ₀ low₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The cap of the small circle, a product away from it. -/
noncomputable def capCircle : DisorientedSurface (S₀ circ₀) (S₀ low₀) :=
  Diagram.PD.stateSurface isSeamPairing_capCircle (dartJoin awayFromCircle)

/-- The seams of `slideP`. -/
def slidePMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((1 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inr ((1 : Fin 3), true))]

/-- The seams of `slideP` pair the marks. -/
theorem isSeamPairing_slideP :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slidePMate iso₀ iso₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The slide of the first isotopy state. -/
noncomputable def slideP : DisorientedSurface (S₀ iso₀) (S₁ iso₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideP (dartJoin sameArc₀₁)

/-- The seams of `slideU`. -/
def slideUMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((2 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `slideU` pair the marks. -/
theorem isSeamPairing_slideU :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slideUMate isoU₀ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The slide of the second isotopy state. -/
noncomputable def slideU : DisorientedSurface (S₀ isoU₀) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideU (dartJoin sameArc₀₁)

/-- The seams of `slideV`. -/
def slideVMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inr ((2 : Fin 3), true))]

/-- The seams of `slideV` pair the marks. -/
theorem isSeamPairing_slideV :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slideVMate isoV₀ isoU₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The slide of the third isotopy state. -/
noncomputable def slideV : DisorientedSurface (S₀ isoV₀) (S₁ isoU₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideV (dartJoin sameArc₀₁)

/-- The seams of `slideT`. -/
def slideTMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `slideT` pair the marks. -/
theorem isSeamPairing_slideT :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slideTMate isoT₀ isoT₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The slide of the last isotopy state. -/
noncomputable def slideT : DisorientedSurface (S₀ isoT₀) (S₁ isoT₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideT (dartJoin sameArc₀₁)

/-- The seams of `slideS`. -/
def slideSMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `slideS` pair the marks. -/
theorem isSeamPairing_slideS :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slideSMate straight₀ straight₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The slide of the straight state. -/
noncomputable def slideS : DisorientedSurface (S₀ straight₀) (S₁ straight₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideS (dartJoin sameArc₀₁)

/-- The seams of `slideCircle`. -/
def slideCircleMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inl ((0 : Fin 3), false))]

/-- The seams of `slideCircle` pair the marks. -/
theorem isSeamPairing_slideCircle :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ slideCircleMate straight₀ circ₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The minimal surface from the straight state to the circle after the slide. -/
noncomputable def slideCircle : DisorientedSurface (S₀ straight₀) (S₁ circ₁) :=
  Diagram.PD.stateSurface isSeamPairing_slideCircle (dartJoin sameArc₀₁)

/-- The seams of `birthEdge`. -/
def birthEdgeMate : HoleMark L₀ L₁ → HoleMark L₀ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `birthEdge` pair the marks. -/
theorem isSeamPairing_birthEdge :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₁ birthEdgeMate high₀ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The surface from the state after the small circle to the isotopy layer of the other side. -/
noncomputable def birthEdge : DisorientedSurface (S₀ high₀) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_birthEdge (dartJoin sameArc₀₁)

/-- The seams of `turn1`. -/
def turn1Mate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((1 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((1 : Fin 3), true))]

/-- The seams of `turn1` pair the marks. -/
theorem isSeamPairing_turn1 :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ turn1Mate low₀ low₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn1 : DisorientedSurface (S₀ low₀) (S₀ low₀) :=
  Diagram.PD.stateSurface isSeamPairing_turn1 (dartJoin offTurn1)

/-- The seams of `turn2`. -/
def turn2Mate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `turn2` pair the marks. -/
theorem isSeamPairing_turn2 :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ turn2Mate high₀ high₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn2 : DisorientedSurface (S₀ high₀) (S₀ high₀) :=
  Diagram.PD.stateSurface isSeamPairing_turn2 (dartJoin offTurn2)

/-- The seams of `turn3`. -/
def turn3Mate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((1 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `turn3` pair the marks. -/
theorem isSeamPairing_turn3 :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ turn3Mate iso₀ iso₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn3 : DisorientedSurface (S₀ iso₀) (S₀ iso₀) :=
  Diagram.PD.stateSurface isSeamPairing_turn3 (dartJoin offTurn3)

/-- The seams of `turn4`. -/
def turn4Mate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inl ((1 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inl ((2 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inl ((1 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `turn4` pair the marks. -/
theorem isSeamPairing_turn4 :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ turn4Mate isoV₁ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn4 : DisorientedSurface (S₁ isoV₁) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_turn4 (dartJoin offTurn4)

/-- The seams of `squarePULeft`. -/
def squarePULeftMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((1 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `squarePULeft` pair the marks. -/
theorem isSeamPairing_squarePULeft :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ squarePULeftMate iso₀ isoU₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def squarePULeft : DisorientedSurface (S₀ iso₀) (S₀ isoU₀) :=
  Diagram.PD.stateSurface isSeamPairing_squarePULeft (dartJoin joinSquarePULeft)

/-- The seams of `squarePURight`. -/
def squarePURightMate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((1 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inr ((1 : Fin 3), true)),
    (inr ((1 : Fin 3), false), inl ((1 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `squarePURight` pair the marks. -/
theorem isSeamPairing_squarePURight :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ squarePURightMate iso₁ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def squarePURight : DisorientedSurface (S₁ iso₁) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_squarePURight (dartJoin joinSquarePURight)

/-- The seams of `turn5`. -/
def turn5Mate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((0 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `turn5` pair the marks. -/
theorem isSeamPairing_turn5 :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ turn5Mate isoV₀ isoV₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn5 : DisorientedSurface (S₀ isoV₀) (S₀ isoV₀) :=
  Diagram.PD.stateSurface isSeamPairing_turn5 (dartJoin offTurn5)

/-- The seams of `turn6`. -/
def turn6Mate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inl ((0 : Fin 3), false)),
    (inr ((0 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `turn6` pair the marks. -/
theorem isSeamPairing_turn6 :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ turn6Mate isoT₁ isoT₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn6 : DisorientedSurface (S₁ isoT₁) (S₁ isoT₁) :=
  Diagram.PD.stateSurface isSeamPairing_turn6 (dartJoin offTurn6)

/-- The seams of `squareVTLeft`. -/
def squareVTLeftMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `squareVTLeft` pair the marks. -/
theorem isSeamPairing_squareVTLeft :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ squareVTLeftMate isoV₀ isoT₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def squareVTLeft : DisorientedSurface (S₀ isoV₀) (S₀ isoT₀) :=
  Diagram.PD.stateSurface isSeamPairing_squareVTLeft (dartJoin joinSquareVTLeft)

/-- The seams of `squareVTRight`. -/
def squareVTRightMate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((2 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inr ((2 : Fin 3), true)),
    (inr ((2 : Fin 3), false), inl ((2 : Fin 3), false))]

/-- The seams of `squareVTRight` pair the marks. -/
theorem isSeamPairing_squareVTRight :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ squareVTRightMate isoU₁ isoT₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def squareVTRight : DisorientedSurface (S₁ isoU₁) (S₁ isoT₁) :=
  Diagram.PD.stateSurface isSeamPairing_squareVTRight (dartJoin joinSquareVTRight)

/-- The seams of `turn7`. -/
def turn7Mate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `turn7` pair the marks. -/
theorem isSeamPairing_turn7 :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ turn7Mate straight₀ straight₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn7 : DisorientedSurface (S₀ straight₀) (S₀ straight₀) :=
  Diagram.PD.stateSurface isSeamPairing_turn7 (dartJoin offTurn7)

/-- The seams of `turn8`. -/
def turn8Mate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inl ((2 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inl ((2 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inl ((1 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `turn8` pair the marks. -/
theorem isSeamPairing_turn8 :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ turn8Mate isoV₁ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A product turned at an interval. -/
noncomputable def turn8 : DisorientedSurface (S₁ isoV₁) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_turn8 (dartJoin offTurn8)

/-- The seams of `straightULeft`. -/
def straightULeftMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inr ((0 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false))]

/-- The seams of `straightULeft` pair the marks. -/
theorem isSeamPairing_straightULeft :
    IsSeamPairing (Diagram.PD.stateMate (seams₀₀ straightULeftMate straight₀ high₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def straightULeft : DisorientedSurface (S₀ straight₀) (S₀ high₀) :=
  Diagram.PD.stateSurface isSeamPairing_straightULeft (dartJoin joinStraightULeft)

/-- The seams of `straightURight`. -/
def straightURightMate : HoleMark L₁ L₁ → HoleMark L₁ L₁ :=
  pairing [(inl ((0 : Fin 3), true), inr ((2 : Fin 3), true)),
    (inl ((1 : Fin 3), true), inr ((1 : Fin 3), true)),
    (inr ((0 : Fin 3), false), inl ((0 : Fin 3), false)),
    (inr ((1 : Fin 3), false), inl ((1 : Fin 3), false)),
    (inr ((2 : Fin 3), false), inr ((0 : Fin 3), true))]

/-- The seams of `straightURight` pair the marks. -/
theorem isSeamPairing_straightURight :
    IsSeamPairing (Diagram.PD.stateMate (seams₁₁ straightURightMate straight₁ isoV₁)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- A turn glued on a saddle. -/
noncomputable def straightURight : DisorientedSurface (S₁ straight₁) (S₁ isoV₁) :=
  Diagram.PD.stateSurface isSeamPairing_straightURight (dartJoin joinStraightURight)

end ClarkMorrisonWalker.CyclicClosure

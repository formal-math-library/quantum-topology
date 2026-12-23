/-
The entries of the chain maps of the steps of a movie, between disoriented smoothings.
-/
import Canon.BarNatan.MovieEntry
import Canon.ClarkMorrisonWalker.Cube
import Canon.ClarkMorrisonWalker.StepSurface

/-!
# The entries of the chain maps of steps

Inside a diagram an interaction has, between two states that agree outside its hole, a multiple of
one surface: its seams and joins are those of `ClarkMorrisonWalker.actMate` and
`ClarkMorrisonWalker.ActJoin` for seams and joins that the interaction allows in the hole, and all
its regions have genus zero.  Between other states it has the entry zero.  A relabelling has the
product with a sign.

## Main definitions

* `ClarkMorrisonWalker.recordComplex`: the disoriented complex of a diagram.
* `ClarkMorrisonWalker.chainEntry`: the entry of a chain map between two states.
* `ClarkMorrisonWalker.IsActEntry`: an entry of an interaction inside a diagram, for the rule
  of the interaction in its hole.
* `ClarkMorrisonWalker.IsMorseMap`: the chain maps of a birth, a death or a saddle.
* `ClarkMorrisonWalker.IsRelabelEntry`: an entry of a relabelling.
-/

open BarNatan CategoryTheory Sum

namespace ClarkMorrisonWalker

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The disoriented smoothing of a diagram at a state, as an object of the category of disoriented
cobordisms. -/
noncomputable abbrev stateObject (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool) : DisCob R ω :=
  DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 a)

/-- The disoriented complex of a diagram of a link: that of the code of the diagram.  The quantum
shifts of its summands are the second component of `Diagram.PD.disorientedComplex`. -/
noncomputable abbrev recordComplex (X : OrientedTangleDiagram []) :
    CochainComplex (Mat_ (DisCob R ω)) ℤ :=
  (X.toCode.1.disorientedComplex X.toCode.2 R ω).1

variable {R ω}

/-- The entry of a chain map between the disoriented complexes of two diagrams from one state to
another, zero between states of different heights. -/
noncomputable def chainEntry {X Y : OrientedTangleDiagram []}
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) (a a') :
    stateObject R ω X a ⟶ stateObject R ω Y a' :=
  if hr : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a then
    φ.f (X.toCode.1.stateHeight X.toCode.2 a) ⟨a, rfl⟩ ⟨a', hr⟩
  else 0

/-- A rule of a step in its hole: which coefficients, seams and joins it lists for a state of the
picture before and one of the picture after. -/
abbrev LocalComponents (R : Type) {s : List Bool} (L L' : OrientedTangleDiagram s) : Type :=
  L.State → L'.State → R → (HoleMark L L' → HoleMark L L') →
    (HolePoint L L' → HolePoint L L' → Prop) → Prop

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A morphism is an entry prescribed by the rule `allowed` inside a diagram.  Between states that
agree outside the hole and for which the rule lists a coefficient, seams and joins it is that
multiple of the undotted surface with these seams and joins in the hole and the product outside,
all regions having genus zero; between all others it is zero.  The crossings of the hole come
first and the maps of the rules have degree zero, so the product outside brings no Koszul sign. -/
def IsActEntry (allowed : LocalComponents R L L') (a a')
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  let p := allowed (holeState L T a) (holeState L' T a')
  (AgreesOutside L L' T a a' ∧ ∃ k mate join,
      p k mate join ∧ ∃ h : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate
          (a := a) (a' := a'))),
        x = k • DisCob.ofSurface (Diagram.PD.stateSurface h
          (ActJoin D T J ν hJ J' ν' hJ' join))) ∨
    ((AgreesOutside L L' T a a' → ∀ k mate join, ¬ p k mate join) ∧ x = 0)

/-- What a birth, a death or a saddle allows in its hole: coefficient one, and, there being no
crossing there, no seams and no further joins. -/
def MorseAllowed (_ : L.State) (_ : L'.State) (k : R) (mate : HoleMark L L' → HoleMark L L')
    (join : HolePoint L L' → HolePoint L L' → Prop) : Prop :=
  k = 1 ∧ mate = id ∧ join = fun _ _ => False

variable {D T J ν hJ J' ν' hJ'} in
/-- The **chain maps of a birth, a death or a saddle** inside a diagram: the two pictures in the
hole have no crossings and are the sides of an elementary interaction, which is then one of these
three, and between states that agree outside the hole the entry is the surface of genus zero that
is the cup, the cap or the saddle in the hole and the product outside, with coefficient one;
between other states it is zero.

See more: clark-morrison-walker-functoriality p.18
Convention: a Morse move is recorded by its two sides, those of one birth, death or saddle in one position in the disk, and has no map between other pictures; its sides have no crossings, so its one morphism of disoriented cobordisms is applied by the planar operation in every state outside, with no sign. -/
def IsMorseMap (φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
    recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')) : Prop :=
  (L.numCrossings = 0 ∧ L'.numCrossings = 0 ∧ Nonempty (LocalStep L L')) ∧
    ∀ a a', IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' (chainEntry φ a a')

/-- The sign of a relabelling at a state: `-1` to the number of pairs of crossings, both resolved
in the disoriented way, whose order the renumbering reverses. -/
noncomputable def relabelSign {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (a : Fin X.numCrossings → Bool) : ℤ :=
  cubeInvSign inferInstance (LinearOrder.lift' e e.injective) fun c => decide (IsDisoriented X a c)

/-- An **entry of a relabelling**: `e`, `r` and `π` make the record `Y` a relabelling of the record
`X` of the same diagram, and from a state to the same state under the new names the entry is the
product, with seams over the same crossings, times `relabelSign`; otherwise zero.

See more: clark-morrison-walker-functoriality p.18
Convention: reordering maps for every renumbering of one diagram, a composite of neighbour switches: sign `-1` to the number of reversed pairs both resolved in the disoriented way; renaming darts, regions or closed curves changes nothing; bijections that are no isomorphism of the two records have no entries. -/
def IsRelabelEntry {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool)
    (x : stateObject R ω X a ⟶ stateObject R ω Y a') : Prop :=
  X.IsRelabelling Y e r π ∧
  (((∀ c, a' (e c) = a c) ∧
      ∃ h : IsSeamPairing (Diagram.PD.stateMate (relabelMate e (a := a) (a' := a'))),
        x = (relabelSign e a : R) •
          DisCob.ofSurface (Diagram.PD.stateSurface h (RelabelJoin e r π))) ∨
    (¬ (∀ c, a' (e c) = a c) ∧ x = 0))

end ClarkMorrisonWalker

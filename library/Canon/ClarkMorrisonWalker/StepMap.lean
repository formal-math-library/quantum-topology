/-
The chain maps of the steps of movies, and of movies, between disoriented Khovanov complexes.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.ClarkMorrisonWalker.StepEntry
import Mathlib.Algebra.Homology.Homotopy

/-!
# The chain maps of movies

To each step of a movie of link diagrams belong chain maps of the disoriented complexes: to a
birth, a death or a saddle the map with that surface in every state, to a Reidemeister move a
homotopy equivalence, to a renumbering the copy of every smoothing with a sign.  To a movie
belong the composites of maps of its steps.

## Main definitions

* `FurtherNotions.ClarkMorrisonWalker.Reordering`: another order of the crossings of a diagram.
* `FurtherNotions.ClarkMorrisonWalker.OrderedMove`: a move between diagrams with ordered crossings.
* `ClarkMorrisonWalker.IsActMap`: the chain maps of a move.
* `ClarkMorrisonWalker.IsStepMap`: the chain maps of a step.
* `ClarkMorrisonWalker.IsMovieMap`: the chain maps of a movie.
-/

open BarNatan CategoryTheory

namespace FurtherNotions.ClarkMorrisonWalker

/-- A **reordering** of the crossings of a link diagram: `X` and `Y` are records of the diagram, and
the crossing `c` of `X` has the number `crossing c` in `Y`.

See more: clark-morrison-walker-functoriality p.11
Convention: a record also numbers the regions of the diagram, and these numbers may change too. -/
structure Reordering (X Y : OrientedTangleDiagram []) where
  /-- The new numbers of the crossings. -/
  crossing : Fin X.numCrossings ≃ Fin Y.numCrossings
  /-- Both records have the same number of closed curves without crossings. -/
  loops_eq : X.arcs.loops = Y.arcs.loops
  /-- With the new numbers `X` becomes `Y`, its darts and closed curves keeping their order. -/
  isRelabelling : X.IsRelabelling Y crossing (fun _ => 0) (finCongr loops_eq)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- A **move between link diagrams with ordered crossings**, in the hole `0` of the arc diagram
`D`, whose other holes contain the diagrams `T`.

* `interaction`: a Reidemeister or Morse move whose crossings come first in both diagrams.
* `reordering`: a reordering of the crossings of the whole diagram.
* `between`: a Reidemeister or Morse move between diagrams whose crossings have any orders, that is
  a reordering, the same move with its crossings first, and a reordering.

See more: clark-morrison-walker-functoriality p.11 -/
inductive OrderedMove : OrientedTangleDiagram [] → OrientedTangleDiagram [] → Type
  | interaction {L L' : OrientedTangleDiagram s₀} (σ : LocalStep L L')
      {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
      {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
      {hJ : D.IsRegionGluing (withActive L T) J}
      {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
      {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
      {hJ' : D.IsRegionGluing (withActive L' T) J'} :
      OrderedMove (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
  | reordering {X Y : OrientedTangleDiagram []} (ρ : Reordering X Y) : OrderedMove X Y
  | between {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram []}
      {m J ν hJ m' J' ν' hJ'} (ρ : Reordering X (D.composite (withActive L T) (m := m) J ν hJ))
      (σ : LocalStep L L')
      (ρ' : Reordering (D.composite (withActive L' T) (m := m') J' ν' hJ') Y) : OrderedMove X Y

variable {D T}

/-- A Reidemeister or Morse move as a move whose crossings come first. -/
instance {L L' : OrientedTangleDiagram s₀} {m J ν hJ m' J' ν' hJ'} :
    Coe (LocalStep L L') (OrderedMove D T (D.composite (withActive L T) (m := m) J ν hJ)
      (D.composite (withActive L' T) (m := m') J' ν' hJ')) :=
  ⟨fun σ => .interaction σ⟩

end FurtherNotions.ClarkMorrisonWalker

namespace ClarkMorrisonWalker

open FurtherNotions.ClarkMorrisonWalker (OrderedMove Reordering)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The **chain maps of a move** between link diagrams with ordered crossings.

* A birth, a death and a saddle have the maps `IsMorseMap`.
* A first move that adds a curl has the maps `IsKinkMap`, a second move that adds a bigon the
  maps `IsBigonMap`; the moves that remove them have homotopy inverses of these maps.
* A third move has the maps `IsThirdMoveMap`, and its inverse their homotopy inverses.
* A reordering of the crossings has the map that is `1` or `-1` on every smoothing: `-1` for each
  two crossings, both resolved in the disoriented way, whose order it reverses.
* A move between diagrams with other orders of the crossings has the maps of the move with its
  crossings first, composed with the maps of the reorderings before and after it.

The Reidemeister moves have their maps at `ω ^ 2 = -1`, where movies act functorially: at other
units two movies of one surface can have different maps.

See more: clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.19
Convention: the functor needs `ω ^ 2 = -1` for the Reidemeister moves (p.9, p.55), so they have maps only there. The moves have their crossings first; reordering maps are `IsRelabelEntry`, composing with them gives other orders. Any homotopy inverse of a map adding a curl or bigon removes it, none chosen. -/
def IsActMap {d : ℕ} {ss : Fin d → List Bool} (T : ∀ j, OrientedTangleDiagram (ss j))
    {s₀ : List Bool} {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {X Y : OrientedTangleDiagram []} (σ : OrderedMove D T X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) : Prop :=
  let first : ∀ {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀}, LocalStep L L' →
      ∀ {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
        {m J ν hJ m' J' ν' hJ'},
        (recordComplex R ω (D.composite (withActive L T) (m := m) J ν hJ) ⟶
          recordComplex R ω (D.composite (withActive L' T) (m := m') J' ν' hJ')) → Prop := @fun
    | _, _, _, .r1 b a => fun φ =>
        (ω : R) ^ 2 = -1 ∧ ∃ e : HomotopyEquiv _ _, e.hom = φ ∧ IsKinkMap b a e.inv
    | _, _, _, .r1Inv b a => fun φ => (ω : R) ^ 2 = -1 ∧ IsKinkMap b a φ
    | _, _, _, .r2 a c => fun φ =>
        (ω : R) ^ 2 = -1 ∧ ∃ e : HomotopyEquiv _ _, e.hom = φ ∧ IsBigonMap a c e.inv
    | _, _, _, .r2Inv a c => fun φ => (ω : R) ^ 2 = -1 ∧ IsBigonMap a c φ
    | _, _, _, .r3 h a b c => fun φ => (ω : R) ^ 2 = -1 ∧ IsThirdMoveMap h a b c φ
    | _, _, _, .r3Inv h a b c => fun φ =>
        (ω : R) ^ 2 = -1 ∧ ∃ e : HomotopyEquiv _ _, e.hom = φ ∧ IsThirdMoveMap h a b c e.inv
    | _, _, _, .birth _ => fun φ => IsMorseMap φ
    | _, _, _, .death _ => fun φ => IsMorseMap φ
    | _, _, _, .saddle _ => fun φ => IsMorseMap φ
  let reordered : ∀ {X Y : OrientedTangleDiagram []}, Reordering X Y →
      (recordComplex R ω X ⟶ recordComplex R ω Y) → Prop := fun ρ φ =>
    ∀ r s t, IsRelabelEntry ρ.crossing (fun _ => 0) (finCongr ρ.loops_eq) s.1 t.1 (φ.f r s t)
  match σ with
  | .interaction σ => first σ φ
  | .reordering ρ => reordered ρ φ
  | .between ρ σ ρ' => ∃ τ ψ τ', reordered ρ τ ∧ first σ ψ ∧ reordered ρ' τ' ∧ φ = τ ≫ ψ ≫ τ'

/-- The **chain maps of a step** of a movie between the disoriented complexes of its two
diagrams: those of the interaction it performs, `IsActMap`, and for a renumbering the products,
negated once for each two crossings, both resolved in the disoriented way, whose order it
reverses.

See more: clark-morrison-walker-functoriality p.11 ; clark-morrison-walker-functoriality p.18 ; clark-morrison-walker-functoriality p.55
Convention: the functor needs `ω ^ 2 = -1` for Reidemeister moves (p.55: at `ω = 1` two movies of one surface differ), so they have maps only there. The move's crossings come first; composing with renumberings gives other orders. A move is a local model in hole `0` of an arc diagram, other diagrams in the rest. -/
def IsStepMap : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y →
    (recordComplex R ω X ⟶ recordComplex R ω Y) → Prop
  | _, _, .act D σ T _ _ _ _ _ _ => fun φ => IsActMap (D := D) T σ φ
  | _, _, .relabel e r π _ => fun φ => ∀ a a', IsRelabelEntry e r π a a' (chainEntry φ a a')

/-- The **chain maps of a movie** of link diagrams between the disoriented complexes of its first
and its last diagram: the composites of chain maps of its steps, in their order, and the identity
alone for the movie without steps.

See more: clark-morrison-walker-functoriality p.17 ; clark-morrison-walker-functoriality p.18
Convention: the maps of the Reidemeister moves are determined up to homotopy only, so the maps of a movie are given by a predicate. -/
def IsMovieMap {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y →
      (recordComplex R ω X ⟶ recordComplex R ω Y) → Prop
  | _, @Quiver.Path.nil _ movieQuiver _, φ => φ = 𝟙 _
  | _, @Quiver.Path.cons _ movieQuiver _ Y _ m σ, φ =>
      ∃ (ψ : recordComplex R ω X ⟶ recordComplex R ω Y) (χ : recordComplex R ω Y ⟶ _),
        IsMovieMap m ψ ∧ IsStepMap σ χ ∧ φ = ψ ≫ χ

end ClarkMorrisonWalker

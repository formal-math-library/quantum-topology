/-
The chain maps of the third Reidemeister move between disoriented complexes.
-/
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.PlanarSmoothing
import Canon.Lemmas.BarNatan.CircleContraction
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Mathlib.Algebra.Homology.Homotopy

/-!
# The third Reidemeister move

A third move happens in the hole `0` of a planar arc diagram, between the two triangles
`BarNatan.OrientedTangleDiagram.triangle` and `triangle'`, whose crossings carry the pairs of
strands.  The apex is the crossing of the two higher strands, the highest crossing, and the lowest
strand slides.  The cube of either side has two layers by the smoothing of the apex: parallel where
that is the smoothing of the state with the small circle, orthogonal otherwise.  In the orthogonal
layer the slide is an isotopy.

Between two smoothed pictures that are one picture the map is a multiple of the identity cylinder.
Its seams inside the hole are minimal: each stays on one strand of the two pictures glued along the
ends of the disk, and none is a loop.  Where one picture has a circle more, a disc closes it.

The source tells the two triangles apart by the side of the lowest strand on which the triangle
lies, and orders their crossings differently.  Here both keep the pairs of strands as names of the
crossings, and `Triangle.orderSign` is the sign of the tensor product that this costs.

## Main definitions

* `ClarkMorrisonWalker.IsThirdMoveMap`: the chain maps of a third move, by the entries that
  `ClarkMorrisonWalker.IsThirdMoveEntry` describes.
* `ClarkMorrisonWalker.IsSeamSurface`: the surface with minimal seams of Lemma 2.10, the cylinder
  between two states with one picture; `FurtherNotions.ClarkMorrisonWalker.ConsistsOfAnnuli` says that a
  disoriented surface is a cylinder.
* `ClarkMorrisonWalker.IsMinimalMultiple`: a multiple of that cylinder.
* `ClarkMorrisonWalker.IsDiscSurface`: a surface with a disc component on a circle;
  `ClarkMorrisonWalker.HasDiscOnCircle` is that clause for a disoriented surface.
* `ClarkMorrisonWalker.StaysOnStrands`: seams in a disk that stay on the strands of two pictures.
* `Triangle.moveSide`: the two tangles of a move, each with the order of its crossings in the
  source, told by `Triangle.IsInitial`; `Triangle.orderSign`: the sign of that order.
* `Triangle.IsOrthogonal`: the two layers; `Triangle.normalState`, `Triangle.normalCoefficient`: the
  state and the coefficient that fix the map of a third move.
-/

open BarNatan CategoryTheory Sum
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace ClarkMorrisonWalker

section Local

variable {s : List Bool} (L L' : OrientedTangleDiagram s)

/-- The state smooths a crossing of a tangle diagram against the directions of the strands: by the
`1`-smoothing at a positive crossing and by the `0`-smoothing at a negative one. -/
def IsDisorientedIn (v : L.State) (c : Fin L.numCrossings) : Prop :=
  v c = decide (L.sign c = 1)

instance (v : L.State) (c : Fin L.numCrossings) : Decidable (IsDisorientedIn L v c) :=
  inferInstanceAs (Decidable (_ = _))

/-- The marked points of two tangle diagrams in one disk. -/
abbrev DiskPoint : Type :=
  ArcEnd (Fin L.numCrossings) (fun _ => 4) s.length ⊕
    ArcEnd (Fin L'.numCrossings) (fun _ => 4) s.length

/-- One step along the two smoothed pictures glued at the ends of the disk: along an arc of either
diagram, along an arc of the smoothing of a crossing, or from an end to the same end. -/
def StrandStep (v : L.State) (w : L'.State) (p q : DiskPoint L L') : Prop :=
  (∃ x, p = inl x ∧ q = inl (L.arcs.pair x)) ∨
    (∃ x, p = inr x ∧ q = inr (L'.arcs.pair x)) ∨
    (∃ c i, p = inl (inr ⟨c, i⟩) ∧
      q = inl (inr ⟨c, (crossingSmoothing (L.oddOver c) (v c)).pair i⟩)) ∨
    (∃ c i, p = inr (inr ⟨c, i⟩) ∧
      q = inr (inr ⟨c, (crossingSmoothing (L'.oddOver c) (w c)).pair i⟩)) ∨
    ∃ e, p = inl (inl e) ∧ q = inr (inl e)

namespace StrandStep

variable {L L'} {v : L.State} {w : L'.State}

theorem arc (x) : StrandStep L L' v w (inl x) (inl (L.arcs.pair x)) :=
  .inl ⟨x, rfl, rfl⟩

theorem arc' (x) : StrandStep L L' v w (inr x) (inr (L'.arcs.pair x)) :=
  .inr (.inl ⟨x, rfl, rfl⟩)

theorem smooth (c i) : StrandStep L L' v w (inl (inr ⟨c, i⟩))
    (inl (inr ⟨c, (crossingSmoothing (L.oddOver c) (v c)).pair i⟩)) :=
  .inr (.inr (.inl ⟨c, i, rfl, rfl⟩))

theorem smooth' (c i) : StrandStep L L' v w (inr (inr ⟨c, i⟩))
    (inr (inr ⟨c, (crossingSmoothing (L'.oddOver c) (w c)).pair i⟩)) :=
  .inr (.inr (.inr (.inl ⟨c, i, rfl, rfl⟩)))

theorem glue (e) : StrandStep L L' v w (inl (inl e)) (inr (inl e)) :=
  .inr (.inr (.inr (.inr ⟨e, rfl, rfl⟩)))

end StrandStep

/-- The mark is present in the two states, and lies at the dart: a sink on the arc of the incoming
darts of a crossing smoothed against the directions, a source on that of the outgoing ones. -/
def LiesAtDart (v : L.State) (w : L'.State) : HoleMark L L' → DiskPoint L L' → Prop
  | inl (c, t), x => IsDisorientedIn L v c ∧
      ∃ p, x = inl (inr ⟨c, p⟩) ∧ L.start (inr ⟨c, p⟩) = !t
  | inr (c, t), x => IsDisorientedIn L' w c ∧
      ∃ p, x = inr (inr ⟨c, p⟩) ∧ L'.start (inr ⟨c, p⟩) = !t

/-- The seams `mate` stay on the strands: where a mark is present, the mark at the other end of its
seam is present too, and both lie on one component of the two smoothed pictures glued at the ends
of the disk. For tangles placed into a planar diagram it is a condition on the seams of the whole
diagram: `ClarkMorrisonWalker.staysOnStrands_iff`.

See more: none, an auxiliary predicate of the library on which no page has a definition.
Convention: an auxiliary predicate on pairings of marks: `mate` gives for each mark the other end of its seam; marks that are absent in the two states do not matter. -/
def StaysOnStrands (v : L.State) (w : L'.State) (mate : HoleMark L L' → HoleMark L L') : Prop :=
  ∀ m x, LiesAtDart L L' v w m x →
    ∃ y, LiesAtDart L L' v w (mate m) y ∧ Relation.EqvGen (StrandStep L L' v w) x y

/-- The two smoothed pictures of the disk are one picture: none has a circle in the disk, and
their arcs join the same ends. -/
def ShowsSamePicture (v : L.State) (w : L'.State) : Prop :=
  (L.smoothing v).pair = (L'.smoothing w).pair ∧
    IsEmpty (L.smoothing v).Loop ∧ IsEmpty (L'.smoothing w).Loop

end Local

namespace Triangle

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- The first triangle is the initial tangle of the move in the source: the triangle lies on the
left side of the lowest strand.  That strand passes under at its two crossings, those other than the
one opposite it; at one of them it comes in at the dart `p` with the triangle, which is the region
`6`, on its left, which is the region that ends at `p`. -/
def IsInitial : Prop :=
  ∃ (k : Fin 3) (p : Fin 4), k ≠ Fin.rev (h.symm 0) ∧
    decide (p.val % 2 = 1) = !(triangle h a b c).oddOver k ∧
    (triangle h a b c).start (inr ⟨k, p⟩) = false ∧ ((triangle h a b c).region (inr ⟨k, p⟩)).val = 6

instance : Decidable (IsInitial h a b c) :=
  inferInstanceAs (Decidable (∃ (k : Fin 3) (p : Fin 4), _))

/-- The place of a crossing in the order of the source: in the initial tangle the crossing of the
high and the low strand, then that of the middle and the low, then that of the high and the middle
one; in the final tangle the first two are exchanged.  The strand not at the crossing `k` is
`Fin.rev k`. -/
def sourcePosition (initial : Bool) (k : Fin 3) : Fin 3 :=
  (if initial then ![2, 0, 1] else ![2, 1, 0] : Fin 3 → Fin 3) (h (Fin.rev k))

/-- The two tangles of a **third Reidemeister move**, for the heights and the directions of the
three strands, each with the order of its crossings in the source.  They differ by a third move, and
the order is the one of the source, told by the side of the lowest strand on which the triangle
lies: theorem `ClarkMorrisonWalker.Triangle.rMove_moveSide_and_order`.  The strand between the ends
`i` and `i + 3` is directed away from `i` iff `a`, `b`, `c` say so; every variation of the move,
forwards or backwards, is one.  The initial tangle is the one with the triangle on the left of its
bottom strand; it has the order middle, low, high, and the final one the order low, middle, high.

See more: clark-morrison-walker-functoriality p.24 ; bar-natan-tangles-cobordisms p.14
Convention: crossings are named by pairs of strands and the second component gives their places `0`, `1`, `2` in the source's order; one position for all heights and directions (at `false` strand `0` meets `2` before `1`), so either side may be the initial tangle, the move then a variation or its inverse. -/
abbrev moveSide : Bool → OrientedTangleDiagram [a, b, c, !a, !b, !c] × (Fin 3 → Fin 3)
  | false => (triangle h a b c, sourcePosition h (decide (IsInitial h a b c)))
  | true => (triangle' h a b c, sourcePosition h (!decide (IsInitial h a b c)))

/-- The over strands at the three crossings of the triangle. -/
abbrev heights : Fin 3 → Bool := (moveSide h true true true false).1.oddOver

/-- The apex: the crossing of the high and the middle strand, opposite the lowest strand.  The
crossings are numbered as pairs of strands in lexicographic order. -/
def apex : Fin 3 := Fin.rev (h.symm 0)

/-- The state lies in the orthogonal layer: the arcs at the apex, the highest crossing, cross the
direction of the lowest strand, being smoothed away from the state with the small circle, whose
arcs there run parallel to that strand.  There the slide is an isotopy. -/
def IsOrthogonal (v : Fin 3 → Bool) : Prop :=
  v (apex h) ≠ triangleCircle (heights h) (apex h)

/-- The orthogonal layer comes first: the differentials between the two layers lead out of it, since
the parallel layer has the `1`-smoothing of the apex. -/
def IsOrthogonalFirst : Prop :=
  triangleCircle (heights h) (apex h) = true

/-- The state lies in the highest or the lowest homological height of its layer: it smooths the two
crossings of the lowest strand alike. -/
def IsExtreme (v : Fin 3 → Bool) : Prop :=
  v (apex h + 1) = v (apex h + 2)

/-- The sign of passing to the order `place` in the tensor product at a state that resolves the
crossings `dis` against the directions: `-1` to the number of pairs of these whose order it
reverses. -/
def orderSign (place : Fin 3 → Fin 3) (dis : Fin 3 → Bool) : ℤ :=
  (-1) ^ (Finset.univ.filter fun q : Fin 3 × Fin 3 =>
    q.1 < q.2 ∧ dis q.1 ∧ dis q.2 ∧ place q.2 < place q.1).card

/-- The orthogonal layer is disoriented: it resolves the apex against the directions of the
strands. -/
abbrev IsDisorientedLayer : Prop :=
  (!triangleCircle (heights h) (apex h)) =
    decide ((moveSide h a b c false).1.sign (apex h) = 1)

/-- The state of the orthogonal layer at which the map of the move is normalised: if the apex is
then smoothed against the directions, the other crossings are both smoothed opposite to the apex,
which is the end of that layer; otherwise all three are smoothed along the directions. -/
def normalState : Fin 3 → Bool := fun k =>
  if k = apex h then !triangleCircle (heights h) k
  else if IsDisorientedLayer h a b c then triangleCircle (heights h) (apex h)
  else decide ((moveSide h a b c false).1.sign k ≠ 1)

variable {R : Type} [CommRing R]

/-- The coefficient `κ` of a disoriented orthogonal layer at its lowest height: `-1` if that
layer comes first, as for the heights middle, low, high, and `ω ^ 2` if it comes last, as for
high, low, middle. -/
def lowestCoefficient (ω : Rˣ) : R :=
  if triangleCircle (heights h) (apex h) then -1 else (ω : R) ^ 2

/-- The coefficient of the orthogonal layer at an end, the highest height if `top`: in an
oriented layer `1`; in a disoriented one `κ` at the lowest height and `-ω ^ 2 * κ` at the
highest. -/
def endCoefficient (top : Bool) (ω : Rˣ) : R :=
  if IsDisorientedLayer h a b c then
    if top then -(ω : R) ^ 2 * lowestCoefficient h ω else lowestCoefficient h ω
  else 1

/-- The coefficient at the normal state: with the crossings in the order of the source on both
sides, that of the highest height if the layer comes first and of the lowest if it comes last,
carried over to the order by pairs of strands; at each crossing both sides have one sign. -/
def normalCoefficient (ω : Rˣ) : R :=
  let v := normalState h a b c
  let dis := fun k => v k == decide ((moveSide h a b c false).1.sign k = 1)
  ((orderSign (moveSide h a b c false).2 dis * orderSign (moveSide h a b c true).2 dis : ℤ) : R) *
    endCoefficient h a b c (triangleCircle (heights h) (apex h)) ω

end Triangle

section Surface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)

/-- Seams forgotten, the surface consists of annuli that lead from the circles of one end to those
of the other: each component has Euler characteristic zero and has on its boundary one circle of
either end. -/
def _root_.FurtherNotions.ClarkMorrisonWalker.ConsistsOfAnnuli : Prop :=
  ∀ k, Y.componentEuler k = 0 ∧ (∃! c, Y.lowerComp c = k) ∧ ∃! c, Y.upperComp c = k

/-- Seams forgotten, the surface has a component that is a disc on a circle of one of its ends: its
Euler characteristic is one and it has just this circle on its boundary. -/
def HasDiscOnCircle : Prop :=
  ∃ k, Y.componentEuler k = 1 ∧ ∃! c, Sum.elim Y.lowerComp Y.upperComp c = k

end Surface

open FurtherNotions.ClarkMorrisonWalker (ConsistsOfAnnuli)

section Move

open Triangle

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}

section Entry

variable {s₀ : List Bool} (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The morphism is the **disorientation cylinder with minimal seams**, the surface `1` of the
proof of Corollary A.5, with coefficient one.  The states agree outside the hole and in it show one
picture, whose arcs join the same ends and which has no circle.  Seams forgotten, the surface is the
identity of the picture, an annulus from each circle to its copy.  No seam is a loop: outside the
hole each leads from a mark to its copy, and in the hole each stays on one strand.  This is the
unique surface with minimal seams of Lemma 2.10. It is the one surface with minimal seams that two
states with one picture in the hole span (`FurtherTheory.isSeamSurface_iff`).  Between two states of
the sides of a third move there is one such surface, and only one, exactly when the states agree
outside the hole and show one picture in it (`ClarkMorrisonWalker.existsUnique_isSeamSurface_iff`).

See more: clark-morrison-walker-functoriality p.78 ; clark-morrison-walker-functoriality p.29 ; clark-morrison-walker-functoriality p.27
See more: clark-morrison-walker-functoriality p.82
Convention: p.78's cylinder `1` alone, coefficient one. Disc surfaces: `IsDiscSurface`. No hole circle: a picture on both sides of a move has none. A seam is its pair of ends. Forgetting seams it is the identity, an annulus from each circle to its copy: `ActJoin` at the empty relation joins copies only. -/
def IsSeamSurface (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool)
    (y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  AgreesOutside L L' T a a' ∧ ShowsSamePicture L L' (holeState L T a) (holeState L' T a') ∧
    ∃ mate, StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate ∧
      ∃ hm : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' mate
          (a := a) (a' := a'))),
        let Y := Diagram.PD.stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
        ConsistsOfAnnuli Y ∧ y = DisCob.ofSurface Y

/-- The morphism is the multiple by `k` of the disorientation cylinder with minimal seams: `k · 1`
in the notation of the proof of Corollary A.5, where the coefficient of the third move is `p⋆`.
Between two states of the sides of a third move stands exactly one morphism `1` whose multiples
`k · 1` these are, if and only if the states agree outside the hole and show one picture in it
(`ClarkMorrisonWalker.existsUnique_isMinimalMultiple_iff`). The entries of the map of the third move
between straight states are such multiples by units:
`ClarkMorrisonWalker.IsThirdMoveEntry.exists_isUnit`.

See more: clark-morrison-walker-functoriality p.29 ; clark-morrison-walker-functoriality p.78 ; clark-morrison-walker-functoriality p.27
Convention: auxiliary: the coefficient `k` is any scalar; in the source it is `p⋆`, a unit. -/
def IsMinimalMultiple (k : R) (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool)
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a') : Prop :=
  ∃ y, IsSeamSurface D T J ν hJ J' ν' hJ' a a' y ∧ x = k • y

variable (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
  (a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool)
  (y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
    stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a')

/-- The morphism is a **surface with a disc component attached to a circle** in the source or the
target object, with coefficient one: between states that agree outside the hole, it is the class of
a surface without dots that leads outside the hole from every point to its copy, and of which one
component is a disc whose boundary is a circle of one of the two states.  So a point of the diagram
before the move outside the hole, or on the edge of the disk, is on one component with the same
point of the diagram after it, and the circle of the disc lies in the hole
(`ClarkMorrisonWalker.exists_hasDiscAt_and_avoidsOutside`).  Such a surface is a smooth disoriented
surface of which a component is a closed disc:
`ClarkMorrisonWalker.isDiscSurface_iff_exists_smoothCobordism`.

See more: clark-morrison-walker-functoriality p.29 ; clark-morrison-walker-functoriality p.82 ; clark-morrison-walker-functoriality p.27
Convention: any surface, with any seams and regions, coefficient one; in the whole link, so outside the hole it joins each point to its copy; no dots, as a dot lowers the degree, 0 here (p.82); component: regions joined across seams; disc: χ = 1, one circle. -/
def IsDiscSurface : Prop :=
  AgreesOutside L L' T a a' ∧ ∃ Y, (∀ r, Y.dots r = 0) ∧
    (∀ u v p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (inl u) (inr v) →
      Diagram.PD.LiesOnPiece _ _ a u p → Diagram.PD.LiesOnPiece _ _ a' v q →
        Y.lowerPoint (p.map id (inl ·.1)) = Y.upperPoint (q.map id (inl ·.1))) ∧
    HasDiscOnCircle Y ∧ y = DisCob.ofSurface Y

end Entry

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1))
    (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

variable (h a b c D T J ν hJ J' ν' hJ') in
open Classical in
/-- What a chain map of a third move is from the state `s` to the state `t`.  It is zero unless the
states agree outside the hole.  If they do, it depends on the layers in which they lie in the hole.

* Between the orthogonal layers, from `O` to `O`: where both states show one picture, a unit times
  the cylinder with minimal seams, the unit at the normal state being `normalCoefficient`; elsewhere
  zero.
* Between the parallel layers, from `P` to `P`: zero at the highest and the lowest height.  In the
  middle a unit times the cylinder where both states show one picture, and elsewhere a multiple of a
  surface with a disc on a circle.
* On the diagonal against the differentials: zero.
* On the other diagonal: zero, a multiple of the cylinder or one of a surface with a disc. -/
def IsThirdMoveEntry
    (s : Fin (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ).numCrossings → Bool)
    (t : Fin (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ').numCrossings → Bool)
    (x : stateObject R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ') t) : Prop :=
  let v := holeState (moveSide h a b c false).1 T s
  let w := holeState (moveSide h a b c true).1 T t
  let samePicture := ShowsSamePicture (moveSide h a b c false).1 (moveSide h a b c true).1 v w
  let minimal := fun k : R => IsMinimalMultiple D T J ν hJ J' ν' hJ' k s t x
  let disc := ∃ (k : R) (y : _), IsDiscSurface D T J ν hJ J' ν' hJ' s t y ∧ x = k • y
  let forward := x = 0 ∨ (∃ k, minimal k) ∨ disc
  if ¬AgreesOutside (moveSide h a b c false).1 (moveSide h a b c true).1 T s t then x = 0
  else if IsOrthogonal h v then
    if IsOrthogonal h w then
      if samePicture then
        ∃ k, IsUnit k ∧ (v = normalState h a b c → k = normalCoefficient h a b c ω) ∧ minimal k
      else x = 0
    else if IsOrthogonalFirst h then forward else x = 0
  else if IsOrthogonal h w then
    if IsOrthogonalFirst h then x = 0 else forward
  else if IsExtreme h v ∨ IsExtreme h w then x = 0
  else if samePicture then ∃ k, IsUnit k ∧ minimal k
  else disc

variable (h a b c) in
/-- The **chain maps of a third move**, up to homotopy, in the disoriented theory.  The source takes
a composite: the complex of one side is simplified, an isotopy carries what is left to the other
side, and there it is unsimplified (`IsSimplifyingMap`,
`ClarkMorrisonWalker.IsThirdMoveMap.exists_isSimplifyingMap`).  The maps described here are exactly
those homotopic to it (`ClarkMorrisonWalker.isThirdMoveMap_iff_homotopy`), and the composites with
second moves by which the source defines the other variations have the same maps
(`FurtherTheory.nonempty_homotopy_thirdMove_movieMap`).  Every third move has a map that the
simplifications construct (`ClarkMorrisonWalker.exists_isSimplifyingMap`), and every map described
here is a homotopy equivalence (`ClarkMorrisonWalker.IsThirdMoveMap.exists_homotopyEquiv`).

Convention: up to homotopy, ω² = -1. Lemmas 2.8 to 2.10 for all eight variations and inverses; p.26's R2 composites are the same maps (proved for any ω). One coefficient is asked, κ at an end of O, in any crossing order; the chain rule gives the others, as p⋆. Forward diagonal: what the grading leaves (p.78). 

The highest crossing splits the cube of either side into the orthogonal layer `O` and the parallel
layer `P`.  Up to homotopy the map is the identity outside the hole, with these components in it
(`IsThirdMoveEntry`).

* From `O` to `O` each state goes to the one with the same picture by the cylinder with minimal
  seams, times a unit (Lemma 2.9).
* From `P` to `P` it is zero at the highest and the lowest height; in the middle the common picture
  goes to itself by the cylinder, times a unit, and the rest are multiples of surfaces with a disc
  on a circle (Lemma 2.10).
* Between the layers it is zero against the differentials (Lemma 2.8).

See more: clark-morrison-walker-functoriality p.22 ; clark-morrison-walker-functoriality p.27 ; clark-morrison-walker-functoriality p.29 -/
def IsThirdMoveMap
    (φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')) : Prop :=
  (ω : R) ^ 2 = -1 ∧ ∃ φ₀, Nonempty (Homotopy φ φ₀) ∧
    ∀ s t, IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t (chainEntry φ₀ s t)

end Move

end ClarkMorrisonWalker

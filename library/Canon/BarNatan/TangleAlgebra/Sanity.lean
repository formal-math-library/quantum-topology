/-
Tests for the oriented planar algebra of oriented tangles.
-/
import Canon.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.StrandPair
import Canon.BarNatan.PlanarArcDiagram.Sanity

namespace BarNatan.TangleAlgebraSanity

open BarNatan

/-! ### Diagrams used in the tests -/

/-- The diagram with one hole carrying the string in, out and no marked point on the outer
circle, whose only arc leaves the hole at its second marked point and returns to it at the
first: it closes a strand up.  The outer circle lies in the region `r`: the arc passes on one
side of the hole or on the other. -/
def handle (r : Fin 2) : OrientedPlanarArcCode (Fin 1) (fun _ => [true, false]) [] :=
  .mk (PlanarArcDiagramSanity.closeUp r) (fun l => l.elim0) (fun l => l.elim0)
    (by revert r; decide)

/-- The diagram `handle r` with its arc directed the other way: the arc leaves the hole at its
first marked point and returns to it at the second, so the hole carries the string out, in. -/
def handleRev (r : Fin 2) : OrientedPlanarArcCode (Fin 1) (fun _ => [false, true]) [] :=
  .mk (PlanarArcDiagramSanity.closeUp r) (fun l => l.elim0) (fun l => l.elim0)
    (by revert r; decide)

/-- The disk without holes with one arc between its two marked points, as a record of a diagram
whose strings are read from lists. -/
def capCode : PlanarArcCode (Fin 0) (fun j => (j.elim0 : List Bool).length)
    ([true, false] : List Bool).length :=
  .mk { pair := fun x => Sum.elim (fun q => Sum.inl (Fin.rev q)) (fun y => y.1.elim0) x,
        loops := 0 } 2
    (fun x => Sum.elim (fun q => q) (fun y => y.1.elim0) x) (fun _ => 1) Fin.elim0

/-- The diagram without holes whose only arc enters the disk at the first marked point of the
outer circle and leaves it at the second one. -/
def cap : OrientedPlanarArcCode (Fin 0) (fun j => j.elim0) [true, false] :=
  .mk capCode (fun l => l.elim0) (fun l => l.elim0) (by decide)

/-- The disk without holes and without marked points with one closed arc, its empty set of holes
numbered as the holes of a diagram that is placed into the only hole of a diagram: the region `0`
borders the outer circle and the region `1` is the inside of the closed arc. -/
def circleCode : PlanarArcCode (Fin (∑ _i : Fin 1, 0))
    (fun c => (Fin.elim0 (finSigmaFinEquiv.symm c).2 : List Bool).length)
    ([] : List Bool).length :=
  .mk { pair := Sum.map id id, loops := 1,
        pair_ne := by
          rintro (q | y)
          · exact q.elim0
          · exact (finSigmaFinEquiv.symm y.1).2.elim0 } 2
    (Sum.elim Fin.elim0 fun y => (finSigmaFinEquiv.symm y.1).2.elim0) (fun _ => 0)
    (fun _ => s(0, 1))

/-- The closed arc of `circleCode`, directed counterclockwise when `inside` is `true`, so that
the region that it encloses is on its left, and clockwise otherwise. -/
def circle (inside : Bool) : OrientedPlanarArcCode (Fin (∑ _i : Fin 1, 0))
    (fun c => Fin.elim0 (finSigmaFinEquiv.symm c).2) [] :=
  .mk circleCode (fun _ => if inside then (1 : Fin 2) else (0 : Fin 2))
    (by revert inside; decide) (by decide)

/-- The arc diagram with two holes, each carrying two marked points, that joins two strands end
to end: the outer point `0` is joined to the point `0` of the first hole, the point `1` of the
first hole to the point `0` of the second, and the point `1` of the second hole to the outer
point `1`. -/
def joinArcs : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 1⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inl 1
  loops := 0

/-- A record of the planar arc diagram with two holes that joins two strands end to end: a strand
runs from the first marked point of the outer circle through the first hole and then through the
second hole to the second marked point of the outer circle.  The region `0` lies on the side of
the base points and the region `1` on the other side of the strand. -/
def joinCode : PlanarArcCode (Fin 2) (fun _ => ([true, false] : List Bool).length)
    ([true, false] : List Bool).length :=
  .mk joinArcs 2
    (Sum.elim (fun q => Fin.rev q) fun y => y.2) (fun _ => 0) Fin.elim0

/-- The oriented planar arc diagram with two holes that joins two directed strands end to
end. -/
def joinHoles : OrientedPlanarArcCode (Fin 2) (fun _ => [true, false]) [true, false] :=
  .mk joinCode (fun l => l.elim0) (fun l => l.elim0) (by decide)

/-- The disk without holes, without marked points and without arcs. -/
def emptyCode : PlanarArcCode (Fin 0) (fun j => (j.elim0 : List Bool).length)
    ([] : List Bool).length :=
  .mk { pair := fun x => x, loops := 0,
        pair_pair := fun _ => rfl,
        pair_ne := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0 } 1
    (fun _ => 0) (fun _ => 0) Fin.elim0

/-- The diagram without holes, without marked points and without arcs. -/
def empty : OrientedPlanarArcCode (Fin 0) (fun j => j.elim0) [] :=
  .mk emptyCode (fun l => l.elim0) (fun l => l.elim0) (by decide)

/-- Placing the arc across a disk into the hole of the diagram `handle 0` closes the arc up: the
result is the disk with one closed arc, directed clockwise. -/
theorem isSubst_handle_cap :
    (OrientedPlanarArcDiagram.mk (handle 0)).IsSubst (fun _ => OrientedPlanarArcDiagram.mk cap)
      finSigmaFinEquiv (OrientedPlanarArcDiagram.mk (circle false)) := by
  refine OrientedPlanarArcDiagram.isSubst_mk_iff.2 ⟨ArcDiagram.ext (by decide) (by decide),
    Sum.elim (fun a : Fin 2 => a) fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide

/-- The two directions of a closed arc are different oriented planar arc diagrams. -/
theorem circle_ne :
    OrientedPlanarArcDiagram.mk (circle true) ≠ OrientedPlanarArcDiagram.mk (circle false) := by
  intro h
  obtain ⟨eL, eR, hr, hl⟩ := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
  have h0 : eR (0 : Fin 2) = (0 : Fin 2) := (hr.base none).symm
  have h1 : (0 : Fin 2) = eR (1 : Fin 2) := hl (0 : Fin 1)
  exact absurd (eR.injective (h0.trans h1)) (show (0 : Fin 2) ≠ 1 by decide)

/-! ### Tangle diagrams used in the tests -/

/-- The diagram without ends, without crossings and without curves: one region. -/
def void : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 0 ![] Fin.elim0 1 ![] 0
  start := OrientedTangleDiagram.tableStart 0 0 ![]
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- One circle without crossings in a disk without ends: the region `0` is its outside and the
region `1` its inside, and the circle runs counterclockwise, with its inside on its left, iff
`ccw`. -/
def ring (ccw : Bool) : OrientedTangleDiagram [] where
  numCrossings := 0
  arcs := { pair := fun x => x, loops := 1, pair_pair := fun _ => rfl,
            pair_ne := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0 }
  oddOver := Fin.elim0
  regions := 2
  region := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  base := fun _ => 0
  sides := fun _ => s(0, 1)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide
  start := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  start_pair := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := fun _ => if ccw then 1 else 0
  left_mem := fun _ => by cases ccw <;> simp

/-- One strand across a disk with two ends, directed from the end `0` to the end `1`: the
region `0` lies on the side of the strand that borders the piece of the boundary from the end `0`
to the end `1`, counterclockwise, and the region `1` on the side of the base point. -/
def arc : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 0 ![1, 0] Fin.elim0 2 ![0, 1] 1
  start := OrientedTangleDiagram.tableStart 2 0 ![true, false]
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A strand with a curl, directed from the end `0` to the end `1`: it runs from the end `0`
through the crossing from the dart `0` to the dart `2`, round the curl to the dart `1`, through
the crossing to the dart `3` and to the end `1`; the bit tells which passage is over.  The
regions `0` and `1` are those of `arc`, the curl lies in the region `0`, and the region `2` is
its inside. -/
def curl (b : Bool) : OrientedTangleDiagram [true, false] where
  toTangleDiagram := TangleDiagram.ofTable 2 1 ![2, 5, 0, 4, 3, 1] (fun _ => b) 3
    ![0, 1, 1, 0, 2, 0] 1
  start := OrientedTangleDiagram.tableStart 2 1 ![true, false, false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A closed curve with one crossing: from the dart `0` of the crossing it runs through the
crossing to the dart `2`, round a curl to the dart `1`, through the crossing to the dart `3` and
back to the dart `0`.  The region `2` is the inside of the curl, the region `0` lies on the
other side of the strand that the curl is on, and the outside of the diagram is the region
`r`: for `r = 1` the curve has the shape of the figure eight, for `r = 0` the curl lies inside
the rest of the curve. -/
def closedKink (r : Fin 2) (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => b) 3 ![0, 1, 2, 1]
    (Fin.castSucc r) (hr := by unfold BarNatan.ArcDiagram.IsRegions; decide +revert)
  start := OrientedTangleDiagram.tableStart 0 1 ![false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The strand and the strand with a curl are the pictures between which the first Reidemeister
move takes place, so they draw one oriented tangle. -/
theorem orientedTangle_curl (b : Bool) :
    arc = OrientedTangleDiagram.strand true ∧ curl b = OrientedTangleDiagram.kink b true ∧
      OrientedTangle.mk (curl b) = OrientedTangle.mk arc :=
  ⟨rfl, rfl, Quot.sound (Or.inr (OrientedTangleDiagram.RMove.r1 b true))⟩

/-- The numbers of closed strands of the oriented tangles drawn by the diagrams without
ends. -/
theorem numClosed_mk :
    (OrientedTangle.mk void).numClosed = 0 ∧ (∀ ccw, (OrientedTangle.mk (ring ccw)).numClosed = 1) ∧
      ∀ r b, (OrientedTangle.mk (closedKink r b)).numClosed = 1 := by
  refine ⟨?_, fun ccw => ?_, fun r b => ?_⟩
  · change void.toTangleDiagram.numClosed = 0
    decide
  · change (ring ccw).toTangleDiagram.numClosed = 1
    decide +revert
  · change (closedKink r b).toTangleDiagram.numClosed = 1
    decide +revert

/-! ### Records of the results of placing tangle diagrams into holes -/

section glued

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The curves made of the arcs of `D` and of the arcs of the oriented tangle diagrams `T i`
outside their crossings, when `T i` is placed into the hole `i` of `D`: a wiring diagram whose
holes are the small disks around the crossings of all the `T i`, those of `T 0` first. -/
abbrev gluedArcs (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) :
    ArcDiagram (Fin (∑ i, (T i).numCrossings))
      (fun c => (dartString fun p => (T (finSigmaFinEquiv.symm c).1).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)).length) s.length :=
  (D.toPlanarArcCode.toArcDiagram.subst
    fun i => (T i).outside.toPlanarArcCode.toArcDiagram).reindex finSigmaFinEquiv

/-- A record with the arcs `gluedArcs D T` and `m` regions: the map `J` sends the regions of `D`
and of the diagrams `T i` to the regions of the record, the regions at the marked points and at
the base points are the images of those of `D` and of the `T i`, and the closed arcs have the
given sides and the given regions on their left. -/
def glued (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    (m : ℕ)
    (J : PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (T i).outside.toPlanarArcCode) →
      Fin m)
    (sides : Fin (gluedArcs D T).loops → Sym2 (Fin m))
    (left : Fin (gluedArcs D T).loops → Fin m)
    (hr : (gluedArcs D T).IsRegions m
      (Sum.elim (fun q => J (Sum.inl (D.toPlanarArcCode.region (Sum.inl q))))
        fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
          (T (finSigmaFinEquiv.symm y.1).1).region
            (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩))
      (fun c => c.elim (J (Sum.inl (D.toPlanarArcCode.base none)))
        fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
          (T (finSigmaFinEquiv.symm c).1).base (some (finSigmaFinEquiv.symm c).2)⟩)) sides := by
        unfold BarNatan.ArcDiagram.IsRegions
        decide +revert)
    (hl : ∀ l, left l ∈ sides l := by decide +revert)
    (ho : (gluedArcs D T).IsOrientedBy
      (fun c => dartString fun p => (T (finSigmaFinEquiv.symm c).1).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s := by decide +revert) :
    OrientedPlanarArcCode (Fin (∑ i, (T i).numCrossings))
      (fun c => dartString fun p => (T (finSigmaFinEquiv.symm c).1).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s :=
  .mk (.mk (gluedArcs D T) m _ _ sides hr) left hl ho

/-- The oriented tangle diagram whose crossings are those of the diagrams `T i`, those of `T 0`
first, with their over strands and the directions of their strands, and which outside small
disks around its crossings is the oriented planar arc diagram with the record `F`. -/
def placed (T : ∀ i, OrientedTangleDiagram (ss i))
    (F : OrientedPlanarArcCode (Fin (∑ i, (T i).numCrossings))
      (fun c => dartString fun p => (T (finSigmaFinEquiv.symm c).1).start
        (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩)) s) : OrientedTangleDiagram s :=
  OrientedTangleDiagram.ofOutside (n := ∑ i, (T i).numCrossings)
    (fun c p => (T (finSigmaFinEquiv.symm c).1).start (Sum.inr ⟨(finSigmaFinEquiv.symm c).2, p⟩))
    (fun c p => (T (finSigmaFinEquiv.symm c).1).start_opp (finSigmaFinEquiv.symm c).2 p) F
    (fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2)

/-- No closed arcs: the function on an empty set of closed arcs. -/
def noLoops {n : ℕ} {α : Type} (h : n = 0) : Fin n → α :=
  fun l => (finCongr h l).elim0

end glued

/-! ### Results of placing tangle diagrams into holes -/

/-- The diagram without arcs, as a record of a tangle diagram outside its crossings, of which
there are none. -/
def emptyOutside :=
  glued empty (fun i => i.elim0) 1 (Sum.elim id fun y => y.1.elim0)
    (noLoops (by decide)) (noLoops (by decide)) (hl := fun l => (finCongr (by decide) l).elim0)

/-- The diagram without holes and without arcs is the tangle diagram without curves. -/
theorem placed_empty : ∃ U, empty.IsActOriented (fun i => i.elim0) U ∧ U.Iso void := by
  refine ⟨placed (fun i => i.elim0) emptyOutside,
    ⟨emptyOutside, ⟨rfl, fun x => id (Sum.elim id (fun y => y.1.elim0) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide), fun c => 0, finCongr (by decide), Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide
  · decide

/-- The arc of the diagram `cap`, as a record of a tangle diagram outside its crossings, of
which there are none. -/
def capStrand :=
  glued cap (fun i => i.elim0) 2 (Sum.elim id fun y => y.1.elim0)
    (noLoops (by decide)) (noLoops (by decide)) (hl := fun l => (finCongr (by decide) l).elim0)

/-- The diagram without holes `cap` is the tangle diagram of one strand, directed from the first
end to the second. -/
theorem placed_cap :
    ∃ U, cap.IsActOriented (fun i => i.elim0) U ∧ U.Iso (arc) := by
  refine ⟨placed (fun i => i.elim0) capStrand,
    ⟨capStrand, ⟨rfl, fun x => id (Sum.elim id (fun y => y.1.elim0) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide), fun c => 0, finCongr (by decide), Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide
  · decide

/-- The closed curve made of a strand and of the arc of `handle r`: the two regions of
`handle r` are each glued to a region of the strand, and the region `0`, which borders the piece
of the hole with the base point, is on the left of the curve. -/
def closedStrand (r : Fin 2) :=
  glued (handle r) (fun _ => arc) 2
    (Sum.elim id fun y => Fin.rev y.2) (fun _ => s(0, 1)) (fun _ => 0)
    (hl := fun _ => Sym2.mem_mk_left 0 1)

/-- **Closing a strand up.**  Placing a strand into the hole of `handle r` gives one circle
without crossings: it runs clockwise when the closing arc passes on the side on which the outer
circle lies in the region `0`, and counterclockwise when it passes on the other side. -/
theorem placed_handle_strand (r : Fin 2) :
    ∃ U, (handle r).IsActOriented (fun _ => arc) U ∧
      U.Iso (ring (decide (r = 1))) := by
  refine ⟨placed (fun _ => arc) (closedStrand r),
    ⟨closedStrand r, ⟨rfl, fun x => id (Sum.elim (id : Fin 2 → Fin 2) (fun y => Fin.rev y.2) x),
      ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => 0, Equiv.refl _, Equiv.swap (0 : Fin 2) r, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert r <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert r
    decide
  · revert r
    decide

/-- The closed curve with one crossing made of a strand with a curl and of the arc of
`handle r`: the regions of `handle r` are glued to the two regions on the two sides of the
strand, and the inside of the curl is the region `2`. -/
def closedKinkOutside (r : Fin 2) (b : Bool) :=
  glued (handle r) (fun _ => curl b) 3
    (Sum.elim Fin.castSucc fun y => ![1, 0, 2] y.2)
    (noLoops (by decide +revert)) (noLoops (by decide +revert))
    (hl := fun l => (finCongr (by decide +revert) l).elim0)

/-- **Closing a curl up.**  Placing a strand with a curl into the hole of `handle r` gives the
closed curve with one crossing `closedKink r b`. -/
theorem placed_handle_kink (r : Fin 2) (b : Bool) :
    ∃ U, (handle r).IsActOriented (fun _ => curl b) U ∧
      U.Iso (closedKink r b) := by
  refine ⟨placed (fun _ => curl b) (closedKinkOutside r b),
    ⟨closedKinkOutside r b, ⟨rfl, fun x => id (Sum.elim Fin.castSucc
      (fun y => (![1, 0, 2] : Fin 3 → Fin 3) y.2) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => 0, finCongr (by decide +revert), Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert r b <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert r b
    decide
  · revert r b
    decide

/-- The closed curve made of a strand directed from its second end to its first and of the arc
of `handleRev 1`: the regions are glued as in `closedStrand`, and now the region `1` is on the
left of the curve. -/
def closedStrandRev :=
  glued (handleRev 1) (fun _ => OrientedTangleDiagram.strand false) 2
    (Sum.elim id fun y => Fin.rev y.2) (fun _ => s(0, 1)) (fun _ => 1)
    (hl := fun _ => Sym2.mem_mk_right 0 1)

/-- Placing a strand directed from its second end to its first into the hole of `handleRev 1`
gives the circle that runs clockwise. -/
theorem placed_handleRev_strand :
    ∃ U, (handleRev 1).IsActOriented (fun _ => OrientedTangleDiagram.strand false) U ∧
      U.Iso (ring false) := by
  refine ⟨placed (fun _ => OrientedTangleDiagram.strand false) closedStrandRev,
    ⟨closedStrandRev, ⟨rfl, fun x => id (Sum.elim (id : Fin 2 → Fin 2) (fun y => Fin.rev y.2) x),
      ?_, ?_⟩, rfl⟩,
    finCongr (by decide), fun c => 0, Equiv.refl _, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    decide
  · decide

/-- The closed curve with one crossing made of a strand with a curl, directed from its second
end to its first, and of the arc of `handleRev 1`, with the regions of `closedKinkOutside`. -/
def closedKinkRevOutside (b : Bool) :=
  glued (handleRev 1) (fun _ => OrientedTangleDiagram.kink b false) 3
    (Sum.elim Fin.castSucc fun y => ![1, 0, 2] y.2)
    (noLoops (by decide +revert)) (noLoops (by decide +revert))
    (hl := fun l => (finCongr (by decide +revert) l).elim0)

set_option synthInstance.maxSize 2048 in
/-- **The figure eight is symmetric.**  Placing a strand with a curl, directed from its second
end to its first, into the hole of `handleRev 1` gives the figure eight `closedKink 1 b` again,
turned by a half turn about its crossing: the curl of the strand is now the loop of the figure
eight that the closing arc of `handle 1` makes, and the closing arc of `handleRev 1` is its
curl. -/
theorem placed_handleRev_kink (b : Bool) :
    ∃ U, (handleRev 1).IsActOriented (fun _ => OrientedTangleDiagram.kink b false) U ∧
      U.Iso (closedKink 1 b) := by
  refine ⟨placed (fun _ => OrientedTangleDiagram.kink b false) (closedKinkRevOutside b),
    ⟨closedKinkRevOutside b, ⟨rfl, fun x => id (Sum.elim Fin.castSucc
      (fun y => (![1, 0, 2] : Fin 3 → Fin 3) y.2) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => (2 : Fin 4), finCongr (by decide +revert),
    Equiv.swap (0 : Fin 3) (2 : Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert b <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert b
    decide
  · revert b
    decide

/-- The strand with a curl made of a strand with a curl in the first hole of `joinHoles` and of
a strand in the second: the regions of the pieces keep their numbers, and the regions of
`joinHoles` are glued to the regions on the two sides of the strand. -/
def joinedOutside (b : Bool) :=
  glued joinHoles
    (fun i => (![curl b, arc] i :
      OrientedTangleDiagram [true, false])) 3
    (Sum.elim ![1, 0] fun y => Fin.ofNat 3 y.2)
    (noLoops (by decide +revert)) (noLoops (by decide +revert))
    (hl := fun l => (finCongr (by decide +revert) l).elim0)

set_option synthInstance.maxSize 2048 in
/-- **A diagram with two holes.**  Placing a strand with a curl into the first hole of the
diagram that joins two strands end to end and a strand into the second hole gives the strand
with the curl. -/
theorem placed_joinHoles (b : Bool) :
    ∃ U, joinHoles.IsActOriented
        (fun i => (![curl b, arc] i :
          OrientedTangleDiagram [true, false])) U ∧
      U.Iso (curl b) := by
  refine ⟨placed _ (joinedOutside b),
    ⟨joinedOutside b, ⟨rfl, fun x => id (Sum.elim (![1, 0] : Fin 2 → Fin 3)
      (fun y => Fin.ofNat 3 y.2) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => 0, finCongr (by decide +revert), Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert b <;> decide +kernel
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert b
    decide +kernel
  · revert b
    decide +kernel

/-- The closed arc of `circle inside`, as a record of a tangle diagram outside its crossings, of
which there are none. -/
def circleOutside (inside : Bool) :=
  glued (circle inside) (fun c => (finSigmaFinEquiv.symm c).2.elim0) 2
    (Sum.elim id fun y => (finSigmaFinEquiv.symm y.1).2.elim0) (fun _ => s(0, 1))
    (fun _ => if inside then 1 else 0)
    (hl := fun _ => by cases inside <;> simp)

/-- The diagram without holes `circle inside` is the tangle diagram of one circle without
crossings, counterclockwise iff `inside`. -/
theorem placed_circle (inside : Bool) :
    ∃ U, (circle inside).IsActOriented (fun c => (finSigmaFinEquiv.symm c).2.elim0) U ∧
      U.Iso (ring inside) := by
  refine ⟨placed (fun c => (finSigmaFinEquiv.symm c).2.elim0) (circleOutside inside),
    ⟨circleOutside inside, ⟨rfl, fun x => id (Sum.elim (id : Fin 2 → Fin 2)
      (fun y => (finSigmaFinEquiv.symm y.1).2.elim0) x), ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => 0, Equiv.refl _, Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert inside <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert inside
    decide
  · revert inside
    decide

/-! ### The planar algebra of tangles exists and is unique -/

/-- The oriented tangles form an oriented planar algebra by placing diagrams of the tangles into
the holes. -/
theorem exists_isPlanarAlgebra :
    ∃ C : OrientedPlanarAlgebra OrientedTangle, OrientedTangle.IsPlanarAlgebra C :=
  ⟨OrientedTangle.planarAlgebra, OrientedTangle.isPlanarAlgebra_planarAlgebra⟩

/-- There is only one such oriented planar algebra: every oriented planar arc diagram has a
record, every oriented tangle is drawn by a diagram, and the diagrams can be placed into the
holes. -/
theorem isPlanarAlgebra_unique {C C' : OrientedPlanarAlgebra OrientedTangle}
    (h : OrientedTangle.IsPlanarAlgebra C) (h' : OrientedTangle.IsPlanarAlgebra C') : C = C' := by
  obtain ⟨op, h1, h2⟩ := C
  obtain ⟨op', h1', h2'⟩ := C'
  have hop : @op = @op' := by
    funext d ss s D x
    exact h.op_eq h' D x
  subst hop
  rfl

/-! ### Values -/

variable {C : OrientedPlanarAlgebra OrientedTangle}

/-- The diagram without holes and without arcs gives the empty tangle. -/
theorem op_empty (h : OrientedTangle.IsPlanarAlgebra C)
    (x : ∀ i : Fin 0, OrientedTangle i.elim0) :
    C.op (OrientedPlanarArcDiagram.mk empty) x = OrientedTangle.mk void := by
  obtain ⟨U, hU, hiso⟩ := placed_empty
  obtain rfl : (fun i : Fin 0 => OrientedTangle.mk (i.elim0 : OrientedTangleDiagram i.elim0)) = x :=
    funext fun i => i.elim0
  exact (h.op_mk hU).trans (Quot.sound (Or.inl hiso))

/-- The diagram without holes with one arc gives the oriented tangle of one strand. -/
theorem op_cap (h : OrientedTangle.IsPlanarAlgebra C) (x : ∀ i : Fin 0, OrientedTangle i.elim0) :
    C.op (OrientedPlanarArcDiagram.mk cap) x =
      OrientedTangle.mk (arc) := by
  obtain ⟨U, hU, hiso⟩ := placed_cap
  obtain rfl : (fun i : Fin 0 => OrientedTangle.mk (i.elim0 : OrientedTangleDiagram i.elim0)) = x :=
    funext fun i => i.elim0
  exact (h.op_mk hU).trans (Quot.sound (Or.inl hiso))

/-- **Closing a strand up** gives the oriented tangle of one circle, which runs clockwise or
counterclockwise according to the side on which the closing arc passes. -/
theorem op_handle_strand (h : OrientedTangle.IsPlanarAlgebra C) (r : Fin 2) :
    C.op (OrientedPlanarArcDiagram.mk (handle r))
        (fun _ => OrientedTangle.mk (arc)) =
      OrientedTangle.mk (ring (decide (r = 1))) := by
  obtain ⟨U, hU, hiso⟩ := placed_handle_strand r
  exact (h.op_mk hU).trans (Quot.sound (Or.inl hiso))

/-- **Closing a curl up** gives the oriented tangle of the closed curve with one crossing, and
this is the oriented tangle of a circle: the operations are defined on tangles, the curl can be
removed by a Reidemeister move, and the strand and the strand with a curl are one tangle. -/
theorem op_handle_kink (h : OrientedTangle.IsPlanarAlgebra C) (r : Fin 2) (b : Bool) :
    C.op (OrientedPlanarArcDiagram.mk (handle r))
        (fun _ => OrientedTangle.mk (curl b)) =
      OrientedTangle.mk (closedKink r b) ∧
    OrientedTangle.mk (closedKink r b) =
      OrientedTangle.mk (ring (decide (r = 1))) := by
  obtain ⟨U, hU, hiso⟩ := placed_handle_kink r b
  have h1 : C.op (OrientedPlanarArcDiagram.mk (handle r))
      (fun _ => OrientedTangle.mk (curl b)) =
      OrientedTangle.mk (closedKink r b) :=
    (h.op_mk hU).trans (Quot.sound (Or.inl hiso))
  refine ⟨h1, h1.symm.trans ?_⟩
  have h2 : OrientedTangle.mk (curl b) =
      OrientedTangle.mk (arc) :=
    Quot.sound (Or.inr (OrientedTangleDiagram.RMove.r1 b true))
  rw [h2]
  exact op_handle_strand h r

/-- A closed-up strand is one closed strand: it is not the empty tangle, which the diagram
without arcs gives. -/
theorem op_handle_strand_ne_op_empty (h : OrientedTangle.IsPlanarAlgebra C) (r : Fin 2)
    (x : ∀ i : Fin 0, OrientedTangle i.elim0) :
    (C.op (OrientedPlanarArcDiagram.mk (handle r)) (fun _ => OrientedTangle.mk arc)).numClosed = 1 ∧
    C.op (OrientedPlanarArcDiagram.mk (handle r)) (fun _ => OrientedTangle.mk arc) ≠
      C.op (OrientedPlanarArcDiagram.mk empty) x := by
  rw [op_handle_strand h r, op_empty h x]
  refine ⟨numClosed_mk.2.1 _, fun h0 => ?_⟩
  have h1 := congrArg OrientedTangle.numClosed h0
  rw [numClosed_mk.2.1, numClosed_mk.1] at h1
  exact absurd h1 (by decide)

/-- **A diagram with two holes.**  Placing the tangle of a strand with a curl into the first hole
of the diagram that joins two strands end to end and the tangle of a strand into the second hole
gives the tangle of the strand with the curl, which is the tangle of a strand. -/
theorem op_joinHoles (h : OrientedTangle.IsPlanarAlgebra C) (b : Bool) :
    C.op (OrientedPlanarArcDiagram.mk joinHoles)
        (fun i => OrientedTangle.mk
          (![curl b, arc] i :
            OrientedTangleDiagram [true, false])) =
      OrientedTangle.mk (curl b) := by
  obtain ⟨U, hU, hiso⟩ := placed_joinHoles b
  exact (h.op_mk hU).trans (Quot.sound (Or.inl hiso))

/-- A closed arc gives the oriented tangle of one circle, directed as the arc is. -/
theorem op_circle (h : OrientedTangle.IsPlanarAlgebra C) (inside : Bool)
    (x : ∀ c : Fin (∑ _i : Fin 1, 0), OrientedTangle (Fin.elim0 (finSigmaFinEquiv.symm c).2)) :
    C.op (OrientedPlanarArcDiagram.mk (circle inside)) x =
      OrientedTangle.mk (ring inside) := by
  obtain ⟨U, hU, hiso⟩ := placed_circle inside
  obtain rfl : (fun c => OrientedTangle.mk ((finSigmaFinEquiv.symm c).2.elim0 :
      OrientedTangleDiagram (Fin.elim0 (finSigmaFinEquiv.symm c).2))) = x :=
    funext fun c => (finSigmaFinEquiv.symm c).2.elim0
  exact (h.op_mk hU).trans (Quot.sound (Or.inl hiso))

/-- Associativity on an example: the closed arc is obtained by placing the arc across a disk
into the hole of `handle 0`, so the clockwise circle is also obtained in two steps, by closing
up the strand that the arc gives. -/
theorem op_handle_cap (h : OrientedTangle.IsPlanarAlgebra C)
    (x : ∀ (_ : Fin 1) (j : Fin 0), OrientedTangle (Fin.elim0 j)) :
    C.op (OrientedPlanarArcDiagram.mk (handle 0))
        (fun i => C.op (OrientedPlanarArcDiagram.mk cap) (x i)) =
      C.op (OrientedPlanarArcDiagram.mk (circle false))
        (fun c => x (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ∧
    C.op (OrientedPlanarArcDiagram.mk (handle 0))
        (fun i => C.op (OrientedPlanarArcDiagram.mk cap) (x i)) =
      OrientedTangle.mk (ring false) := by
  have h1 := C.op_subst _ _ _ isSubst_handle_cap x
  exact ⟨h1.symm, h1.symm.trans (op_circle h false _)⟩

/-- **The two directions of a circle.**  The figure eight is a circle with a curl in two ways:
one of its loops is a curl on the other, which runs counterclockwise, and the other loop is a
curl on the first, which runs clockwise.  So Reidemeister moves of the first kind, performed
inside the hole of `handle 1` and of `handleRev 1`, lead from the counterclockwise circle
through the figure eight to the clockwise circle: the two directions of a circle are one oriented
tangle. -/
theorem mk_ring_eq : OrientedTangle.mk (ring true) = OrientedTangle.mk (ring false) := by
  have key : ∀ {s : List Bool} {D : OrientedPlanarArcCode (Fin 1) (fun _ => s) []}
      {T T' : OrientedTangleDiagram s} {U V U' V' : OrientedTangleDiagram []},
      D.IsActOriented (fun _ => T) U → U.Iso U' → D.IsActOriented (fun _ => T') V → V.Iso V' →
      OrientedTangleDiagram.RMove T T' → OrientedTangle.mk U' = OrientedTangle.mk V' := by
    intro s D T T' U V U' V' hU hUU' hV hVV' hm
    have h1 : OrientedTangle.mk U = OrientedTangle.mk U' := Quot.sound (Or.inl hUU')
    have h2 : OrientedTangle.mk V = OrientedTangle.mk V' := Quot.sound (Or.inl hVV')
    have h3 : OrientedTangle.mk U = OrientedTangle.mk V :=
      Quot.sound (Or.inr (OrientedTangleDiagram.RMove.act_of_isActOriented D (fun _ => T)
        (fun _ => T') 0 U V hU hV hm fun j hj => absurd (Subsingleton.elim j 0) hj))
    exact h1.symm.trans (h3.trans h2)
  obtain ⟨U, hU, hUU'⟩ := placed_handle_kink 1 true
  obtain ⟨V, hV, hVV'⟩ := placed_handle_strand 1
  obtain ⟨W, hW, hWW'⟩ := placed_handleRev_kink true
  obtain ⟨X, hX, hXX'⟩ := placed_handleRev_strand
  exact (key hU hUU' hV hVV' (OrientedTangleDiagram.RMove.r1 true true)).symm.trans
    (key hW hWW' hX hXX' (OrientedTangleDiagram.RMove.r1 true false))

/-- The two diagrams `handle 0` and `handle 1` are different oriented planar arc diagrams, and
closing a strand up with them gives two different pictures, the clockwise and the
counterclockwise circle, which are not records of one diagram; but the operations take their
values in the tangles, and the two values are the same oriented tangle. -/
theorem op_handle_strand_eq (h : OrientedTangle.IsPlanarAlgebra C) :
    OrientedPlanarArcDiagram.mk (handle 0) ≠ OrientedPlanarArcDiagram.mk (handle 1) ∧
    ¬ (ring false).Iso (ring true) ∧
    C.op (OrientedPlanarArcDiagram.mk (handle 0)) (fun _ => OrientedTangle.mk arc) =
      C.op (OrientedPlanarArcDiagram.mk (handle 1)) (fun _ => OrientedTangle.mk arc) := by
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · obtain ⟨eL, eR, hr, hl⟩ := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h0
    have h1 : (1 : Fin 2) = eR (0 : Fin 2) := hr.base none
    have h2 : (0 : Fin 2) = eR (0 : Fin 2) := hr.base (some 0)
    exact absurd (h2.trans h1.symm) (by decide)
  · rintro ⟨e, r, eL, eR, -, -, -, -, hb, -, hl⟩
    have h1 : (0 : Fin 2) = eR (0 : Fin 2) := hb
    have h2 : (1 : Fin 2) = eR (0 : Fin 2) := hl (0 : Fin 1)
    exact absurd (h1.trans h2.symm) (by decide)
  · rw [op_handle_strand h, op_handle_strand h]
    exact mk_ring_eq.symm

/-! ### The laws, read on diagrams -/

/-- **The radial diagrams act as identities.**  Placing a tangle diagram into the hole of a
radial diagram gives a diagram of the same oriented tangle. -/
theorem mk_eq_of_isActOriented_radial (h : OrientedTangle.IsPlanarAlgebra C) {s : List Bool}
    (D : OrientedPlanarArcCode (Fin 1) (fun _ => s) s)
    (hD : D.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    (T U : OrientedTangleDiagram s) (hU : D.IsActOriented (fun _ => T) U) :
    OrientedTangle.mk U = OrientedTangle.mk T :=
  (h.op_mk hU).symm.trans (C.op_radial s (OrientedPlanarArcDiagram.mk D) hD _)

/-- **The operations are associative.**  Let `F` be the diagram obtained by placing diagrams
`E i` into the holes of `D`.  Placing tangle diagrams into the holes of the `E i` and the
results into the holes of `D` gives a diagram of the same oriented tangle as placing them into
the holes of `F`. -/
theorem mk_eq_of_isSubst (h : OrientedTangle.IsPlanarAlgebra C) {d : ℕ} {ss : Fin d → List Bool}
    {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s) {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i))
    (F : OrientedPlanarArcCode (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s)
    (hF : (OrientedPlanarArcDiagram.mk D).IsSubst (fun i => OrientedPlanarArcDiagram.mk (E i))
      finSigmaFinEquiv (OrientedPlanarArcDiagram.mk F))
    (T : ∀ i j, OrientedTangleDiagram (ts i j)) (V : ∀ i, OrientedTangleDiagram (ss i))
    (hV : ∀ i, (E i).IsActOriented (T i) (V i)) (U U' : OrientedTangleDiagram s)
    (hU : D.IsActOriented V U)
    (hU' : F.IsActOriented
      (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) U') :
    OrientedTangle.mk U' = OrientedTangle.mk U := by
  rw [← h.op_mk hU', ← h.op_mk hU]
  refine (C.op_subst _ _ _ hF fun i j => OrientedTangle.mk (T i j)).trans ?_
  exact congrArg _ (funext fun i => h.op_mk (hV i))

/-- **The tangles without crossings are closed under the operations.**  Placing diagrams into
the holes adds up the numbers of their crossings: the operation of an oriented planar arc diagram
on the tangles drawn by diagrams `T i` gives a tangle drawn by a diagram with as many crossings
as all the `T i` together.  So it sends tangles drawn without crossings to a tangle drawn without
crossings. -/
theorem op_numCrossings (h : OrientedTangle.IsPlanarAlgebra C) {d : ℕ}
    {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) :
    ∃ U : OrientedTangleDiagram s, U.numCrossings = ∑ i, (T i).numCrossings ∧
      C.op D (fun i => OrientedTangle.mk (T i)) = OrientedTangle.mk U := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  obtain ⟨U, hU⟩ := D.exists_isActOriented T
  refine ⟨U, ?_, h.op_mk hU⟩
  obtain ⟨F, -, rfl⟩ := hU
  rfl

/-! ### An oriented planar algebra on the oriented tangles that is not the one of tangles -/

/-- An oriented planar algebra carried along bijections of its sets: the inputs are carried
back, the operation is applied, and the result is carried forward. -/
def conj {P : List Bool → Type} (A : OrientedPlanarAlgebra P) (e : ∀ s, P s ≃ P s) :
    OrientedPlanarAlgebra P where
  op D x := e _ (A.op D fun i => (e _).symm (x i))
  op_radial s D h x := by rw [A.op_radial s D h, Equiv.apply_symm_apply]
  op_subst D _ _ E F h x := by
    simp only [Equiv.symm_apply_apply]
    exact congrArg (e _) (A.op_subst D E F h fun i j => (e _).symm (x i j))

open Classical in
/-- The bijections of the sets of oriented tangles that exchange two oriented tangles without
ends and move nothing else. -/
noncomputable def swapClosed (a b : OrientedTangle []) : ∀ s, OrientedTangle s ≃ OrientedTangle s
  | [] => Equiv.swap a b
  | _ :: _ => Equiv.refl _

/-- Not every oriented planar algebra on the sets of oriented tangles is the planar algebra of
tangles: exchanging the tangle that the diagram without arcs gives in the planar algebra of
tangles with another tangle without ends carries the planar algebra of tangles to an oriented
planar algebra in which the diagram without arcs gives that other tangle. -/
theorem exists_not_isPlanarAlgebra :
    ∃ C : OrientedPlanarAlgebra OrientedTangle, ¬ OrientedTangle.IsPlanarAlgebra C := by
  classical
  let x₀ : ∀ i : Fin 0, OrientedTangle (Fin.elim0 i) := fun i => i.elim0
  let b : OrientedTangle [] :=
    OrientedTangle.planarAlgebra.op (OrientedPlanarArcDiagram.mk empty) x₀
  obtain ⟨a, hab⟩ : ∃ a : OrientedTangle [], a ≠ b := by
    by_cases h0 : OrientedTangle.mk void = b
    · refine ⟨OrientedTangle.mk (ring true), fun h1 => ?_⟩
      have h2 := congrArg OrientedTangle.numClosed (h1.trans h0.symm)
      rw [numClosed_mk.2.1, numClosed_mk.1] at h2
      exact absurd h2 (by decide)
    · exact ⟨_, h0⟩
  refine ⟨conj OrientedTangle.planarAlgebra (swapClosed a b), fun h => hab ?_⟩
  have h1 := h.op_eq OrientedTangle.isPlanarAlgebra_planarAlgebra
    (OrientedPlanarArcDiagram.mk empty) x₀
  have h2 : (conj OrientedTangle.planarAlgebra (swapClosed a b)).op
      (OrientedPlanarArcDiagram.mk empty) x₀ = a := by
    change Equiv.swap a b (OrientedTangle.planarAlgebra.op (OrientedPlanarArcDiagram.mk empty)
      fun i => (swapClosed a b _).symm (x₀ i)) = a
    rw [show (fun i => (swapClosed a b _).symm (x₀ i)) = x₀ from funext fun i => i.elim0]
    exact Equiv.swap_apply_right a b
  exact h2.symm.trans h1

end BarNatan.TangleAlgebraSanity

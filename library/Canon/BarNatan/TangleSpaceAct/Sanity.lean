/-
Tests for the action of planar arc diagrams on the spaces of tangle diagrams and of tangles.
-/
import Canon.BarNatan.TangleAlgebra.Sanity
import Canon.BarNatan.TangleComposite
import Canon.BarNatan.TangleSpaceAct
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleSpaceAct

/-!
# Tests: the action of planar arc diagrams on the spaces of tangle diagrams and of tangles

Tests for `BarNatan.TangleSpace.act`.

* The value does not depend on the choices in the definition: on the points drawn by given
  diagrams, for a given record of the planar arc diagram, it is drawn by every result of placing
  the diagrams into the holes of the record, and the maps are determined by this.
* The examples of the source: a tangle diagram is the value of the planar arc diagram that it is
  outside small disks around its crossings on its crossings; a tangle diagram and a crossing
  placed side by side; the radial diagrams act as identities.
* Computed values on diagrams: two curls placed one after the other on a strand, a strand closed
  up to a closed curve, a closed curve placed beside a strand on the side of the hole; oriented:
  a strand and a strand with a curl closed up, and a closed arc with its direction.
* Computed values on tangles: curls are removed before the pieces are placed, closed strands are
  kept.
* Forgetting the directions carries the map of an oriented planar arc diagram to the map of the
  diagram without directions; the map of an oriented diagram is given by the composite record,
  and on oriented tangles it is the operation of the planar algebra of oriented tangles.
-/

namespace BarNatan.TangleSpaceActSanity

open BarNatan

/-! ### Diagrams used in the tests -/

/-- A strand with two curls on the same side, one after the other: the strand runs from the end
`0` through the first crossing, from its dart `0` to its dart `2`, comes back to it at the dart
`1`, leaves it at the dart `3` and runs through the second crossing in the same way.  The bits
tell which passage is over at the first and at the second crossing.  The regions `0` and `1` are
those of the strand, and the regions `2` and `3` are the insides of the two curls. -/
def twoKinks (b₀ b₁ : Bool) : TangleDiagram 2 :=
  TangleDiagram.ofTable 2 2 ![2, 9, 0, 4, 3, 6, 5, 8, 7, 1] ![b₀, b₁] 4
    ![0, 1, 1, 0, 2, 0, 1, 0, 3, 0] 1

/-- One closed curve without crossings in a disk without ends: the base point lies in the region
`0`, and the region `1` is the inside of the curve. -/
def ring : TangleDiagram 0 where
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

/-- A strand across a disk with two ends and a closed curve without crossings beside it: the
regions `0` and `1` are those of `BarNatan.TangleDiagram.strand`, the closed curve lies in the
region `r`, and the region `2` is its inside. -/
def strandRing (r : Fin 2) : TangleDiagram 2 where
  numCrossings := 0
  arcs := { pair := Sum.map Fin.rev id, loops := 1,
            pair_ne := by rintro (q | y); exacts [by revert q; decide, y.1.elim0] }
  oddOver := Fin.elim0
  regions := 3
  region := Sum.elim Fin.castSucc fun y => y.1.elim0
  base := fun _ => 1
  sides := fun _ => s(Fin.castSucc r, 2)
  isRegions := by
    revert r
    unfold BarNatan.ArcDiagram.IsRegions
    decide

/-- A curl beside a crossing in a disk with six ends: the curl `BarNatan.TangleDiagram.kink b`
joins the ends `0` and `1`, and the ends `2`, `3`, `4`, `5` are joined to the darts `0`, `1`,
`2`, `3` of a second crossing, at which the strand between the ends `3` and `5` passes over iff
`o`.  The region `0` borders the piece of the boundary from the end `0` to the end `1`, the
regions `1`, `2`, `3` border the pieces between the ends `2` and `5`, the region `4` contains
the base point, and the region `5` is the inside of the curl. -/
def kinkCrossing (b o : Bool) : TangleDiagram 6 :=
  TangleDiagram.ofTable 6 2 ![6, 9, 10, 11, 12, 13, 0, 8, 7, 1, 2, 3, 4, 5] ![b, o] 6
    ![0, 4, 1, 2, 3, 4, 4, 0, 5, 0, 4, 1, 2, 3] 4

/-- One oriented circle without crossings in a disk without ends: the region `0` is its outside
and the region `1` its inside, and the circle runs counterclockwise, with its inside on its
left, iff `ccw`. -/
def orientedRing (ccw : Bool) : OrientedTangleDiagram [] where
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

/-- An oriented closed curve with one crossing: from the dart `0` of the crossing it runs through
the crossing to the dart `2`, round a curl to the dart `1`, through the crossing to the dart `3`
and back to the dart `0`; the bit tells which passage is over.  The region `2` is the inside of
the curl, the region `0` lies on the other side of the strand that the curl is on, and the
outside of the diagram is the region `r`: for `r = 1` the curve has the shape of the figure
eight, for `r = 0` the curl lies inside the rest of the curve. -/
def closedKink (r : Fin 2) (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => b) 3 ![0, 1, 2, 1]
    (Fin.castSucc r) (hr := by unfold BarNatan.ArcDiagram.IsRegions; decide +revert)
  start := OrientedTangleDiagram.tableStart 0 1 ![false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-! ### Planar arc diagrams used in the tests -/

/-- The radial diagram with two arcs: the region `0` lies between the arcs at the marked points
`0` and `1`, counterclockwise, and the region `1` on the other side, where the base points
are. -/
def radialTwo : PlanarArcCode (Fin 1) (fun _ => 2) 2 :=
  .mk (ArcDiagram.radial 2) 2 (Sum.elim id fun y => Fin.rev y.2) (fun _ => 1) Fin.elim0

/-- The disk with two holes on one strand: the strand runs from the end `0` to the marked point
`0` of the first hole, from the marked point `1` of the first hole to the marked point `0` of
the second, and from the marked point `1` of the second hole to the end `1`.  The region `0`
borders the piece of the boundary from the end `0` to the end `1`, and the base points of the
disk and of the two holes lie in the region `1`. -/
def chain : PlanarArcCode (Fin 2) (fun _ => 2) 2 :=
  .mk { pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨1, 1⟩]
          fun y => ![![Sum.inl 0, Sum.inr ⟨1, 0⟩], ![Sum.inr ⟨0, 1⟩, Sum.inl 1]] y.1 y.2,
        loops := 0 } 2
    (Sum.elim id fun y => Fin.rev y.2) (fun _ => 1) Fin.elim0

/-- The disk without ends with one hole whose two marked points are joined by an arc.  The
region `0` borders the piece of the boundary of the hole that carries its base point, the region
`1` borders the other piece, and the base point of the disk lies in the region `r`: the arc
passes on one side of the hole or on the other. -/
def closeUp (r : Fin 2) : PlanarArcCode (Fin 1) (fun _ => 2) 0 :=
  .mk { pair := Sum.map id fun y => ⟨y.1, Fin.rev y.2⟩, loops := 0 } 2
    (Sum.elim Fin.elim0 fun y => y.2) (fun c => c.elim r fun _ => 0) Fin.elim0

/-- The oriented radial diagram with two arcs, of which the first runs from the hole to the outer
circle and the second from the outer circle to the hole: the planar arc diagram without
directions is `radialTwo`. -/
def radialOutIn : OrientedPlanarArcCode (Fin 1) (fun _ => [false, true]) [false, true] :=
  .mk radialTwo Fin.elim0 (fun l => l.elim0)

/-- The oriented diagram with one hole carrying the string in, out and no marked point on the
outer circle, whose only arc leaves the hole at its second marked point and returns to it at the
first: it closes a strand up.  The planar arc diagram without directions is `closeUp r`: the arc
passes on one side of the hole or on the other. -/
def handle (r : Fin 2) : OrientedPlanarArcCode (Fin 1) (fun _ => [true, false]) [] :=
  .mk (closeUp r) (fun l => l.elim0) (fun l => l.elim0) (by revert r; decide)

/-- The disk without holes and without marked points with one closed arc: the region `0` borders
the outer circle and the region `1` is the inside of the closed arc. -/
def loopCode : PlanarArcCode (Fin 0) (fun i => (i.elim0 : List Bool).length)
    ([] : List Bool).length :=
  .mk { pair := fun x => x, loops := 1, pair_pair := fun _ => rfl,
        pair_ne := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0 } 2
    (fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0) (fun _ => 0) (fun _ => s(0, 1))

/-- The closed arc of `loopCode`, directed counterclockwise iff `ccw`, so that the region that it
encloses is then on its left. -/
def loopDisk (ccw : Bool) : OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [] :=
  .mk loopCode (fun _ => if ccw then (1 : Fin 2) else (0 : Fin 2)) (by revert ccw; decide)
    (by decide)

/-- A strand across a disk with two ends and a hole without marked points beside it: the
regions `0` and `1` are those of `BarNatan.TangleDiagram.strand`, and the hole lies in the
region `r`. -/
def arcHole (r : Fin 2) : PlanarArcCode (Fin 1) (fun _ => 0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 0,
        pair_ne := by rintro (q | y); exacts [by revert q; decide, y.2.elim0] } 2
    (Sum.elim id fun y => y.2.elim0) (fun c => c.elim 1 fun _ => r) Fin.elim0

/-- The wiring diagram with six ends and two holes, the first with two and the second with four
marked points, in which every marked point of a hole is joined to an end: the marked points `0`,
`1` of the first hole to the ends `0`, `1`, and the marked points `0`, `1`, `2`, `3` of the
second hole to the ends `2`, `3`, `4`, `5`. -/
def besideArcs : ArcDiagram (Fin 2) ![2, 4] 6 where
  pair := fun x => match x with
    | Sum.inl q => if h : (q : ℕ) < 2 then Sum.inr ⟨0, ⟨q, h⟩⟩
        else Sum.inr ⟨1, ⟨q - 2, show (q : ℕ) - 2 < 4 by omega⟩⟩
    | Sum.inr ⟨0, p⟩ => Sum.inl ⟨p, Nat.lt_of_lt_of_le (show (p : ℕ) < 2 from p.2) (by decide)⟩
    | Sum.inr ⟨1, p⟩ => Sum.inl ⟨p + 2, Nat.add_lt_add_right (show (p : ℕ) < 4 from p.2) 2⟩
  loops := 0

/-- Two holes side by side in a disk with six ends, the first with two and the second with four
marked points, every marked point being joined to an end by the arcs of `besideArcs`.  The
region `0` lies between the two arcs at the first hole, the regions `1`, `2`, `3` between the
arcs at the second hole, and the region `4` between the two holes; it contains the base points
of the disk and of the two holes. -/
def beside : PlanarArcCode (Fin 2) ![2, 4] 6 :=
  .mk besideArcs 5
    (Sum.elim ![0, 4, 1, 2, 3, 4] fun y =>
      if (y.2 : ℕ) = 0 then 4 else if y.1 = 0 then 0 else Fin.ofNat 5 y.2)
    (fun _ => 4) Fin.elim0

/-- A curl for the first hole of `beside` and the crossing `BarNatan.TangleDiagram.crossing o`,
at which the strand between the ends `1` and `3` passes over iff `o`, for the second. -/
def besidePieces (b o : Bool) : ∀ i : Fin 2, TangleDiagram (![2, 4] i)
  | 0 => TangleDiagram.kink b
  | 1 => TangleDiagram.crossing o

/-! ### Records that are not records of one diagram -/

/-- A closed curve on one side of a strand and a closed curve on the other side are not records
of one diagram, although the two records have the same arcs and the same number of closed
curves: the regions tell them apart. -/
theorem strandRing_not_iso : (strandRing 0).arcs = (strandRing 1).arcs ∧
    ¬ (strandRing 0).Iso (strandRing 1) := by
  refine ⟨rfl, ?_⟩
  unfold TangleDiagram.Iso
  decide +kernel

/-! ### Results of placing diagrams into the holes of the records -/

set_option maxRecDepth 100000 in
/-- Two curls placed into the two holes on a strand give the strand with two curls, the curl in
the first hole coming first. -/
theorem exists_isPlacement_chain_kink (b₀ b₁ : Bool) :
    ∃ U, chain.IsPlacement (fun i => TangleDiagram.kink (![b₀, b₁] i)) U ∧
      U.Iso (twoKinks b₀ b₁) := by
  refine ⟨_, ⟨(twoKinks b₀ b₁).outside, ⟨ArcDiagram.ext (by revert b₀ b₁; decide)
      (by revert b₀ b₁; decide),
      Sum.elim (fun a : Fin 2 => (![0, 1] : Fin 2 → Fin 4) a)
        (fun y : (_ : Fin 2) × Fin 3 =>
          (![![0, 1, 2], ![0, 1, 3]] : Fin 2 → Fin 3 → Fin 4) y.1 y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 2), fun _ => 0, Equiv.refl (Fin 0), Equiv.refl (Fin 4), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases b₀ <;> cases b₁ <;> decide +kernel
  · cases b₀ <;> cases b₁ <;> decide +kernel

set_option maxRecDepth 100000 in
/-- Closing up a strand gives a closed curve without crossings, on whichever side of the hole
the arc passes. -/
theorem exists_isPlacement_closeUp_strand (r : Fin 2) :
    ∃ U, (closeUp r).IsPlacement (fun _ => TangleDiagram.strand) U ∧ U.Iso ring := by
  refine ⟨_, ⟨ring.outside, ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0)
      (by revert r; decide),
      Sum.elim (fun a : Fin 2 => if a = r then (0 : Fin 2) else (1 : Fin 2))
        (fun y : (_ : Fin 1) × Fin 2 => if Fin.rev y.2 = r then (0 : Fin 2) else (1 : Fin 2)),
      ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 1), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert r <;> decide +kernel
  · revert r
    decide +kernel

set_option maxRecDepth 100000 in
/-- A closed curve placed into a hole beside a strand lies on the side of the strand on which
the hole lies. -/
theorem exists_isPlacement_arcHole_ring (r : Fin 2) :
    ∃ U, (arcHole r).IsPlacement (fun _ => ring) U ∧ U.Iso (strandRing r) := by
  refine ⟨_, ⟨(strandRing r).outside, ⟨ArcDiagram.ext (by revert r; decide) (by revert r; decide),
      Sum.elim (fun a : Fin 2 => Fin.castSucc a)
        (fun y : (_ : Fin 1) × Fin 2 => if y.2 = 0 then Fin.castSucc r else (2 : Fin 3)), ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 1), Equiv.refl (Fin 3), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert r <;> decide +kernel
  · revert r
    decide +kernel

/-- A certificate for the clause of `BarNatan.PlanarArcCode.IsGluing` that says that regions are
glued only along the seams: every region is its own representative or is joined by one seam to
the representative of the region that it is glued to. -/
theorem apply_eq_of_rep {d : ℕ} {ks : Fin d → ℕ} {k n : ℕ} (D : PlanarArcCode (Fin d) ks k)
    {κ : Fin d → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (J : D.SubstRegion E → Fin n)
    (rep : Fin n → D.SubstRegion E)
    (cert : ∀ a, a = rep (J a) ∨
      (∃ i p, Sum.inl (D.region (Sum.inr ⟨i, p⟩)) = rep (J a) ∧
        Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩ = a) ∨
      ∃ i, Sum.inl (D.base (some i)) = rep (J a) ∧ Sum.inr ⟨i, (E i).base none⟩ = a)
    (f : D.SubstRegion E → Bool)
    (h1 : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (E i).region (ArcDiagram.rotPerm (κ i) (ls i) (ks i) (Sum.inl p))⟩))
    (h2 : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (E i).base none⟩))
    (a b : D.SubstRegion E) (hab : J a = J b) : f a = f b := by
  have key : ∀ a, f a = f (rep (J a)) := fun a => by
    rcases cert a with h | ⟨i, p, hr, ha⟩ | ⟨i, hr, ha⟩
    · exact congrArg f h
    · subst ha
      rw [← hr]
      exact (h1 i p).symm
    · subst ha
      rw [← hr]
      exact (h2 i).symm
  exact (key a).trans ((congrArg (fun j => f (rep j)) hab).trans (key b).symm)

set_option maxRecDepth 100000 in
/-- A curl and a crossing placed into two holes side by side give the curl beside the crossing:
the holes have different numbers of marked points, and the crossing of the curl comes first. -/
theorem exists_isPlacement_beside (b o : Bool) :
    ∃ U, beside.IsPlacement (besidePieces b o) U ∧ U.Iso (kinkCrossing b o) := by
  refine ⟨_, ⟨(kinkCrossing b o).outside,
    ⟨ArcDiagram.ext (by cases b <;> cases o <;> decide +kernel)
      (by cases b <;> cases o <;> decide +kernel),
      Sum.elim (fun a : Fin 5 => Fin.castSucc a)
        (fun y => if y.1 = 0 then (![0, 4, 5] : Fin 3 → Fin 6) (Fin.ofNat 3 y.2)
          else (![1, 2, 3, 4] : Fin 4 → Fin 6) (Fin.ofNat 4 y.2)), ?_⟩, rfl⟩,
    Equiv.refl (Fin 2), fun _ => 0, Equiv.refl (Fin 0), Equiv.refl (Fin 6), ?_⟩
  · refine ⟨?_, ?_, ?_, apply_eq_of_rep _ _ _
      (fun j => if h : (j : ℕ) < 5 then Sum.inl ⟨j, h⟩ else Sum.inr ⟨0, (2 : Fin 3)⟩) ?_,
      ?_, ?_, ?_, ?_, ?_⟩ <;> cases b <;> cases o <;> decide +kernel
  · cases b <;> cases o <;> decide +kernel

/-! ### The value does not depend on the choices -/

section Values

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- The map of a planar arc diagram, on tangle diagrams (`moves = false`) and on tangles
(`moves = true`): on the points drawn by the diagrams `T i`, for a record `D` of the planar arc
diagram, its value is drawn by every result of placing the `T i` into the holes of `D`.  So the
record and the diagrams chosen in the definition do not matter, and the map on tangles is the
same insertion as the map on diagrams. -/
theorem act_mk (moves : Bool) (D : PlanarArcCode (Fin d) ks k) (T : ∀ i, TangleDiagram (ks i))
    (U : TangleDiagram k) (h : D.IsPlacement T U) :
    TangleSpace.act moves (Sum.inl ⟨_, _, PlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mk moves (T i)) = TangleSpace.mk moves U :=
  TangleSpace.act_inl_mk h

/-- The diagrams that draw the value on tangle diagrams are exactly the records of the results of
placing the pieces into the holes. -/
theorem act_eq_iff (D : PlanarArcCode (Fin d) ks k) (T : ∀ i, TangleDiagram (ks i))
    (V : TangleDiagram k) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mk false (T i)) = TangleSpace.mk false V ↔
      ∃ U, D.IsPlacement T U ∧ U.Iso V := by
  obtain ⟨U₀, h₀⟩ := D.exists_isPlacement T
  have h1 := TangleSpace.act_inl_mk (moves := false) h₀
  exact ⟨fun h => ⟨U₀, h₀, TangleSpace.mk_false_eq_mk_iff.1 (h1.symm.trans h)⟩,
    fun ⟨U, hU, hV⟩ => h1.trans (TangleSpace.mk_eq_mk_of_iso ((h₀.iso hU).trans hV))⟩

/-- The map of an oriented planar arc diagram, on oriented tangle diagrams (`moves = false`) and
on oriented tangles (`moves = true`): on the points drawn by the diagrams `T i`, for a record `D`
of the planar arc diagram, its value is drawn by every result of placing the `T i` into the
holes of `D`. -/
theorem actOriented_mk (moves : Bool) (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) (U : OrientedTangleDiagram s)
    (h : D.IsActOriented T U) :
    TangleSpace.act moves (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mkOriented moves (T i)) = TangleSpace.mkOriented moves U :=
  TangleSpace.act_inr_mk h

/-- The diagrams that draw the value on oriented tangle diagrams are exactly the records of the
results of placing the pieces into the holes. -/
theorem actOriented_eq_iff (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) (V : OrientedTangleDiagram s) :
    TangleSpace.act false (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mkOriented false (T i)) = TangleSpace.mkOriented false V ↔
      ∃ U, D.IsActOriented T U ∧ U.Iso V := by
  obtain ⟨U₀, h₀⟩ := D.exists_isActOriented T
  have h1 := TangleSpace.act_inr_mk (moves := false) h₀
  exact ⟨fun h => ⟨U₀, h₀, TangleSpace.mkOriented_false_eq_iff.1 (h1.symm.trans h)⟩,
    fun ⟨U, hU, hV⟩ => h1.trans (TangleSpace.mkOriented_eq_of_iso ((h₀.iso hU).trans hV))⟩

end Values

/-- The maps on tangle diagrams and on tangles are determined by their values on the points
drawn by diagrams: maps `F` that send the points drawn by pieces to the point drawn by a result
of placing the pieces into the holes are the maps `BarNatan.TangleSpace.act moves`. -/
theorem act_unique (moves : Bool)
    (F : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}, PlanarArcDiagram (Fin d) ks k →
      (∀ i, TangleSpace moves (Sum.inl (ks i))) → TangleSpace moves (Sum.inl k))
    (hF : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcCode (Fin d) ks k)
      (T : ∀ i, TangleDiagram (ks i)) (U : TangleDiagram k), D.IsPlacement T U →
      F (PlanarArcDiagram.mk D) (fun i => TangleSpace.mk moves (T i)) = TangleSpace.mk moves U)
    {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (x : ∀ i, TangleSpace moves (Sum.inl (ks i))) :
    F D x = TangleSpace.act moves (Sum.inl ⟨_, _, D⟩) x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  choose T hT using fun i => TangleSpace.exists_mk_eq (x i)
  obtain rfl : (fun i => TangleSpace.mk moves (T i)) = x := funext hT
  obtain ⟨U, hU⟩ := D.exists_isPlacement T
  exact (hF D T U hU).trans (TangleSpace.act_inl_mk hU).symm

/-- The maps of the oriented planar arc diagrams, on diagrams and on tangles, are determined by
their values on the points drawn by diagrams. -/
theorem actOriented_unique (moves : Bool)
    (F : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool},
      OrientedPlanarArcDiagram (Fin d) ss s →
      (∀ i, TangleSpace moves (Sum.inr (ss i))) → TangleSpace moves (Sum.inr s))
    (hF : ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
      (U : OrientedTangleDiagram s), D.IsActOriented T U →
      F (OrientedPlanarArcDiagram.mk D) (fun i => TangleSpace.mkOriented moves (T i)) =
        TangleSpace.mkOriented moves U)
    {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin d) ss s)
    (x : ∀ i, TangleSpace moves (Sum.inr (ss i))) :
    F D x = TangleSpace.act moves (Sum.inr ⟨_, _, D⟩) x := by
  obtain ⟨D, rfl⟩ := D.exists_mk
  choose T hT using fun i => TangleSpace.exists_mkOriented_eq (x i)
  obtain rfl : (fun i => TangleSpace.mkOriented moves (T i)) = x := funext hT
  obtain ⟨U, hU⟩ := D.exists_isActOriented T
  exact (hF D T U hU).trans (TangleSpace.act_inr_mk hU).symm

/-! ### The examples of the source -/

/-- **A tangle diagram from its crossings.**  Let `T` be a tangle diagram with `d` crossings and
let `D` be the planar arc diagram with `d` holes that `T` is outside small disks around its
crossings.  Then `D` sends the crossings of `T`, with their over strands, to `T`. -/
theorem act_outside (moves : Bool) {k : ℕ} (T : TangleDiagram k) :
    TangleSpace.act moves (Sum.inl ⟨_, _, PlanarArcDiagram.mk T.outside⟩)
        (fun c => TangleSpace.mk moves (TangleDiagram.crossing (T.oddOver c))) =
      TangleSpace.mk moves T := by
  obtain ⟨U, hU⟩ := T.outside.exists_isPlacement fun c => TangleDiagram.crossing (T.oddOver c)
  exact (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso
    (PlanarArcCode.IsPlacement.outside (fun _ => (TangleDiagram.crossing false).outside)
      (fun _ => ArcDiagram.ext (by decide) rfl) hU))

/-- **Side by side.**  The planar arc diagram with two holes side by side, the first with two and
the second with four arc ends, all arcs running from the holes to the outer circle, sends a
curl and a crossing to the diagram with six ends that shows the curl beside the crossing. -/
theorem act_beside (moves b o : Bool) :
    TangleSpace.act moves (Sum.inl ⟨_, _, PlanarArcDiagram.mk beside⟩)
        (fun i => TangleSpace.mk moves (besidePieces b o i)) =
      TangleSpace.mk moves (kinkCrossing b o) := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_beside b o
  exact (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso)

/-- **The radial diagrams act as identities**, on tangle diagrams and on tangles: there is a
radial diagram with `k` arcs, and every such diagram sends every point of the spaces with `k`
ends to itself. -/
theorem act_radial (moves : Bool) (k : ℕ) :
    (∃ D : PlanarArcDiagram (Fin 1) (fun _ => k) k, D.toArcDiagram = ArcDiagram.radial k) ∧
      ∀ D : PlanarArcDiagram (Fin 1) (fun _ => k) k, D.toArcDiagram = ArcDiagram.radial k →
        ∀ x : TangleSpace moves (Sum.inl k),
          TangleSpace.act moves (Sum.inl ⟨_, _, D⟩) (fun _ => x) = x := by
  obtain ⟨R, hR⟩ := PlanarArcCode.exists_radial k
  exact ⟨⟨PlanarArcDiagram.mk R, hR⟩, fun D hD x => TangleSpace.act_inl_radial D hD x⟩

/-- The radial diagram with two arcs sends the curl to itself. -/
theorem act_radialTwo_kink (b : Bool) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk radialTwo⟩)
        (fun _ => TangleSpace.mk false (TangleDiagram.kink b)) =
      TangleSpace.mk false (TangleDiagram.kink b) :=
  TangleSpace.act_inl_radial _ rfl _

/-- **The oriented radial diagrams act as identities**, on oriented tangle diagrams and on
oriented tangles. -/
theorem actOriented_radial (moves : Bool) {s : List Bool}
    (D : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (hD : D.toArcDiagram = ArcDiagram.radial s.length) (x : TangleSpace moves (Sum.inr s)) :
    TangleSpace.act moves (Sum.inr ⟨_, _, D⟩) (fun _ => x) = x :=
  TangleSpace.act_inr_radial D hD x

/-- The oriented radial diagram with two arcs, the first running outwards and the second
inwards, sends every point to itself. -/
theorem actOriented_radialOutIn (moves : Bool) (x : TangleSpace moves (Sum.inr [false, true])) :
    TangleSpace.act moves
        (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk radialOutIn⟩)
        (fun _ => x) = x :=
  TangleSpace.act_inr_radial _ rfl x

/-! ### Computed values on tangle diagrams -/

/-- Two curls placed into the two holes on a strand give the strand with two curls, the curl in
the first hole coming first. -/
theorem act_chain_kink (b₀ b₁ : Bool) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk chain⟩)
        (fun i => TangleSpace.mk false (TangleDiagram.kink (![b₀, b₁] i))) =
      TangleSpace.mk false (twoKinks b₀ b₁) := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_chain_kink b₀ b₁
  exact (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso)

set_option maxRecDepth 100000 in
/-- The order of the holes matters, and the crossings of the pieces stay: two different curls
placed into the two holes on a strand give neither the strand with the two curls in the other
order nor the strand without curls. -/
theorem act_chain_kink_ne :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk chain⟩)
        (fun i => TangleSpace.mk false (TangleDiagram.kink (![true, false] i))) ≠
      TangleSpace.mk false (twoKinks false true) ∧
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk chain⟩)
        (fun i => TangleSpace.mk false (TangleDiagram.kink (![true, false] i))) ≠
      TangleSpace.mk false TangleDiagram.strand := by
  have h := act_chain_kink true false
  refine ⟨fun h' => ?_, fun h' =>
    absurd (TangleSpace.mk_false_eq_mk_iff.1 (h.symm.trans h')).numCrossings_eq (by decide)⟩
  have h2 := TangleSpace.mk_false_eq_mk_iff.1 (h.symm.trans h')
  revert h2
  unfold TangleDiagram.Iso
  decide +kernel

/-- Closing up a strand gives a closed curve without crossings, on whichever side of the hole
the closing arc passes. -/
theorem act_closeUp_strand (r : Fin 2) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk (closeUp r)⟩)
        (fun _ => TangleSpace.mk false TangleDiagram.strand) = TangleSpace.mk false ring := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_closeUp_strand r
  exact (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso)

/-- A closed curve placed into a hole beside a strand lies on the side of the strand on which
the hole lies. -/
theorem act_arcHole_ring (r : Fin 2) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole r)⟩)
        (fun _ => TangleSpace.mk false ring) = TangleSpace.mk false (strandRing r) := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_arcHole_ring r
  exact (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso)

/-- The two planar arc diagrams with a hole on one side and on the other side of a strand have
the same arcs, but they send the closed curve to different tangle diagrams: a planar arc diagram
is more than its arcs. -/
theorem act_arcHole_ring_ne :
    (arcHole 0).toArcDiagram = (arcHole 1).toArcDiagram ∧
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole 0)⟩)
        (fun _ => TangleSpace.mk false ring) ≠
      TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole 1)⟩)
        (fun _ => TangleSpace.mk false ring) := by
  exact ⟨rfl, fun h => strandRing_not_iso.2 (TangleSpace.mk_false_eq_mk_iff.1
    ((act_arcHole_ring 0).symm.trans (h.trans (act_arcHole_ring 1))))⟩

/-! ### Computed values on tangles -/

set_option maxRecDepth 100000 in
/-- Two strands placed into the two holes on a strand give the strand. -/
theorem exists_isPlacement_chain_strand :
    ∃ U, chain.IsPlacement (fun _ => TangleDiagram.strand) U ∧ U.Iso TangleDiagram.strand := by
  refine ⟨_, ⟨TangleDiagram.strand.outside, ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) (fun y : (_ : Fin 2) × Fin 2 => y.2), ?_⟩, rfl⟩,
    Equiv.refl (Fin 0), Fin.elim0, Equiv.refl (Fin 0), Equiv.refl (Fin 2), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · decide +kernel

/-- **On tangles the curls can be removed before the pieces are placed**: the map on tangles
sends the tangles of two curls, placed into the two holes on a strand, to the tangle of the
strand, while the map on tangle diagrams sends the two curls to a diagram with two crossings
(`act_chain_kink_ne`). -/
theorem act_chain_kink_tangle (b₀ b₁ : Bool) :
    TangleSpace.act true (Sum.inl ⟨_, _, PlanarArcDiagram.mk chain⟩)
        (fun i => TangleSpace.mk true (TangleDiagram.kink (![b₀, b₁] i))) =
      TangleSpace.mk true TangleDiagram.strand := by
  have h : (fun i : Fin 2 => TangleSpace.mk true (TangleDiagram.kink (![b₀, b₁] i))) =
      fun _ => TangleSpace.mk true TangleDiagram.strand :=
    funext fun i => Quot.sound (Or.inr ⟨rfl, TangleDiagram.RMove.r1 _⟩)
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_chain_strand
  exact (congrArg (TangleSpace.act true (Sum.inl ⟨_, _, PlanarArcDiagram.mk chain⟩)) h).trans
    ((TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso))

/-- The map on tangles keeps the closed strands: a closed curve placed beside a strand gives a
tangle with a closed strand, which is not the tangle of the strand. -/
theorem act_arcHole_ring_tangle (r : Fin 2) :
    TangleSpace.act true (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole r)⟩)
        (fun _ => TangleSpace.mk true ring) = TangleSpace.mk true (strandRing r) ∧
    TangleSpace.act true (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole r)⟩)
        (fun _ => TangleSpace.mk true ring) ≠ TangleSpace.mk true TangleDiagram.strand := by
  obtain ⟨U, hU, hiso⟩ := exists_isPlacement_arcHole_ring r
  have h : TangleSpace.act true (Sum.inl ⟨_, _, PlanarArcDiagram.mk (arcHole r)⟩)
      (fun _ => TangleSpace.mk true ring) = TangleSpace.mk true (strandRing r) :=
    (TangleSpace.act_inl_mk hU).trans (TangleSpace.mk_eq_mk_of_iso hiso)
  refine ⟨h, fun h' => ?_⟩
  have key : ∀ r : Fin 2, (strandRing r).numClosed ≠ TangleDiagram.strand.numClosed := by
    decide +kernel
  exact key r (TangleSpace.numClosed_eq_of_mk_eq (h.symm.trans h'))

/-! ### Computed values of oriented diagrams, on diagrams and on tangles -/

/-- Closing up the oriented strand with a curl `BarNatan.OrientedTangleDiagram.kink b true`,
directed from the end `0` to the end `1`, gives the closed curve with one crossing, on oriented
tangle diagrams and on oriented tangles. -/
theorem actOriented_handle_kink (moves : Bool) (r : Fin 2) (b : Bool) :
    TangleSpace.act moves (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (handle r)⟩)
        (fun _ => TangleSpace.mkOriented moves (OrientedTangleDiagram.kink b true)) =
      TangleSpace.mkOriented moves (closedKink r b) := by
  obtain ⟨U, hU, hiso⟩ := TangleAlgebraSanity.placed_handle_kink r b
  exact (TangleSpace.act_inr_mk
    (D := handle r) (T := fun _ => OrientedTangleDiagram.kink b true) hU).trans
    (TangleSpace.mkOriented_eq_of_iso (T' := closedKink r b) hiso)

/-- Closing up the oriented strand `BarNatan.OrientedTangleDiagram.strand true`, directed from
the end `0` to the end `1`, gives a circle without crossings, which runs counterclockwise iff the
closing arc passes on the side `r = 1` of the hole. -/
theorem actOriented_handle_strand (moves : Bool) (r : Fin 2) :
    TangleSpace.act moves (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (handle r)⟩)
        (fun _ => TangleSpace.mkOriented moves (OrientedTangleDiagram.strand true)) =
      TangleSpace.mkOriented moves (orientedRing (decide (r = 1))) := by
  obtain ⟨U, hU, hiso⟩ := TangleAlgebraSanity.placed_handle_strand r
  exact (TangleSpace.act_inr_mk
    (D := handle r) (T := fun _ => OrientedTangleDiagram.strand true) hU).trans
    (TangleSpace.mkOriented_eq_of_iso (T' := orientedRing (decide (r = 1))) hiso)

/-- **On tangles the curl can be removed before closing up**: the map on oriented tangles sends
the tangle of the strand with a curl to the tangle of the circle without crossings, while the
map on oriented tangle diagrams sends the strand with a curl to a diagram with a crossing. -/
theorem actOriented_handle_kink_tangle (r : Fin 2) (b : Bool) :
    TangleSpace.act true (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (handle r)⟩)
        (fun _ => TangleSpace.mkOriented true (OrientedTangleDiagram.kink b true)) =
      TangleSpace.mkOriented true (orientedRing (decide (r = 1))) ∧
    TangleSpace.act false (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (handle r)⟩)
        (fun _ => TangleSpace.mkOriented false (OrientedTangleDiagram.kink b true)) ≠
      TangleSpace.mkOriented false (orientedRing (decide (r = 1))) := by
  constructor
  · have h : (fun _ : Fin 1 => TangleSpace.mkOriented true (OrientedTangleDiagram.kink b true)) =
        fun _ => TangleSpace.mkOriented true (OrientedTangleDiagram.strand true) :=
      funext fun _ => Quot.sound (Or.inr ⟨rfl, OrientedTangleDiagram.RMove.r1 b true⟩)
    exact (congrArg (TangleSpace.act true
      (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (handle r)⟩)) h).trans
      (actOriented_handle_strand true r)
  · have key : ∀ (r : Fin 2) (b : Bool),
        (closedKink r b).numCrossings ≠ (orientedRing (decide (r = 1))).numCrossings := by decide
    exact fun h => key r b (TangleSpace.mkOriented_false_eq_iff.1
      ((actOriented_handle_kink false r b).symm.trans h)).toTangleDiagram.numCrossings_eq

/-- The closed arc of `loopDisk ccw`, as a record of a tangle diagram outside its crossings, of
which there are none. -/
def loopOutside (ccw : Bool) :=
  TangleAlgebraSanity.glued (loopDisk ccw) (fun i => i.elim0) 2
    (Sum.elim id fun y => y.1.elim0) (fun _ => s(0, 1)) (fun _ => if ccw then 1 else 0)
    (hl := fun _ => by cases ccw <;> simp)

/-- The disk with one closed arc is the tangle diagram of one circle without crossings, with the
direction of the arc. -/
theorem exists_isActOriented_loopDisk (ccw : Bool) :
    ∃ U, (loopDisk ccw).IsActOriented (fun i => i.elim0) U ∧ U.Iso (orientedRing ccw) := by
  refine ⟨TangleAlgebraSanity.placed (fun i => i.elim0) (loopOutside ccw),
    ⟨loopOutside ccw, ⟨rfl, fun x => id (Sum.elim (id : Fin 2 → Fin 2) (fun y => y.1.elim0) x),
      ?_, ?_⟩, rfl⟩,
    finCongr (by decide +revert), fun c => 0, Equiv.refl _, Equiv.refl _, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> revert ccw <;> decide
  · unfold OrientedPlanarArcCode.IsLeftGluing
    revert ccw
    decide
  · revert ccw
    decide

/-- A closed arc of the planar arc diagram becomes a circle of the result with its direction, on
oriented tangle diagrams and on oriented tangles. -/
theorem actOriented_loopDisk (moves ccw : Bool) :
    TangleSpace.act moves (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (loopDisk ccw)⟩)
        (fun i => i.elim0) = TangleSpace.mkOriented moves (orientedRing ccw) := by
  obtain ⟨U, hU, hiso⟩ := exists_isActOriented_loopDisk ccw
  have h : (fun i : Fin 0 => (i.elim0 : TangleSpace moves (Sum.inr (i.elim0 : List Bool)))) =
      fun i : Fin 0 => TangleSpace.mkOriented moves
        (Fin.elim0 i : OrientedTangleDiagram (Fin.elim0 i)) :=
    funext fun i => i.elim0
  exact (congrArg (TangleSpace.act moves
    (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (loopDisk ccw)⟩)) h).trans
    ((TangleSpace.act_inr_mk hU).trans (TangleSpace.mkOriented_eq_of_iso hiso))

/-- The two directions of a closed arc are the same planar arc diagram when the directions are
forgotten, but they send nothing to different oriented tangle diagrams: an oriented planar arc
diagram is more than its planar arc diagram without directions. -/
theorem actOriented_loopDisk_ne :
    (OrientedPlanarArcDiagram.mk (loopDisk true)).toPlanarArcDiagram =
      (OrientedPlanarArcDiagram.mk (loopDisk false)).toPlanarArcDiagram ∧
    TangleSpace.act false (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (loopDisk true)⟩)
        (fun i => i.elim0) ≠
      TangleSpace.act false (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk (loopDisk false)⟩)
        (fun i => i.elim0) := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨e, r, eL, eR, -, -, -, -, hb, -, hl⟩ := TangleSpace.mkOriented_false_eq_iff.1
    ((actOriented_loopDisk false true).symm.trans (h.trans (actOriented_loopDisk false false)))
  have h1 : (0 : Fin 2) = eR (0 : Fin 2) := hb
  have h2 : (0 : Fin 2) = eR (1 : Fin 2) := hl (0 : Fin 1)
  exact absurd (eR.injective (h1.symm.trans h2)) (show (0 : Fin 2) ≠ 1 by decide)

/-! ### Forgetting the directions, and the composite record -/

section Forget

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}

/-- **Forgetting the directions.**  If the map of an oriented planar arc diagram sends oriented
tangle diagrams `T i` to the diagram drawn by `U`, then the map of the planar arc diagram without
directions sends the diagrams `T i` without directions to `U` without directions. -/
theorem act_forget (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) (U : OrientedTangleDiagram s)
    (h : TangleSpace.act false (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk D⟩)
      (fun i => TangleSpace.mkOriented false (T i)) = TangleSpace.mkOriented false U) :
    TangleSpace.act false (Sum.inl ⟨_, _, PlanarArcDiagram.mk D.toPlanarArcCode⟩)
        (fun i => TangleSpace.mk false (T i).toTangleDiagram) =
      TangleSpace.mk false U.toTangleDiagram := by
  obtain ⟨U₀, h₀, hiso⟩ := (actOriented_eq_iff D T U).1 h
  exact (TangleSpace.act_inl_mk_toTangleDiagram h₀).trans
    (TangleSpace.mk_eq_mk_of_iso hiso.toTangleDiagram)

/-- The map of an oriented planar arc diagram on oriented tangle diagrams is given by the
composite record `BarNatan.OrientedPlanarArcCode.composite`, for every numbering of its regions
and of its closed curves. -/
theorem actOriented_composite (moves : Bool) (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    TangleSpace.act moves (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mkOriented moves (T i)) =
      TangleSpace.mkOriented moves (D.composite T J ν hJ) :=
  TangleSpace.act_inr_mk (OrientedPlanarArcCode.isActOriented_composite hJ ν)

/-- **The planar algebra of oriented tangles.**  The operations of an oriented planar algebra on
the sets of oriented tangles that places diagrams into holes
(`BarNatan.OrientedTangle.IsPlanarAlgebra`) are the maps of the oriented planar arc diagrams on
the spaces of oriented tangles: the two send the tangles drawn by diagrams `T i` to the tangles
drawn by the same diagrams `U`. -/
theorem actOriented_isPlanarAlgebra {C : OrientedPlanarAlgebra OrientedTangle}
    (hC : OrientedTangle.IsPlanarAlgebra C) (D : OrientedPlanarArcCode (Fin d) ss s)
    (T : ∀ i, OrientedTangleDiagram (ss i)) (U : OrientedTangleDiagram s) :
    TangleSpace.act true (Sum.inr ⟨_, _, OrientedPlanarArcDiagram.mk D⟩)
        (fun i => TangleSpace.mkOriented true (T i)) = TangleSpace.mkOriented true U ↔
      C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
        OrientedTangle.mk U := by
  obtain ⟨U₀, hU₀⟩ := D.exists_isActOriented T
  have h1 := TangleSpace.act_inr_mk (moves := true) hU₀
  have h2 := (hC.op_eq OrientedTangle.isPlanarAlgebra_planarAlgebra _ _).trans
    (OrientedTangle.place_mk hU₀)
  exact ⟨fun h => h2.trans (TangleSpace.mkOriented_true_eq_iff.1 (h1.symm.trans h)),
    fun h => h1.trans (TangleSpace.mkOriented_true_eq_iff.2 (h2.symm.trans h))⟩

end Forget

end BarNatan.TangleSpaceActSanity

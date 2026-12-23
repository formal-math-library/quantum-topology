/-
Tests of oriented planar arc diagrams.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram
import Canon.BarNatan.PlanarArcDiagram.Sanity
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.OrientedSubstAssoc
import Canon.Lemmas.BarNatan.OrientedSubstExists
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionSubstRadial

/-!
# Tests of oriented planar arc diagrams

Examples of oriented planar arc diagrams: a closed arc with either direction, two closed arcs
side by side, an arc that leaves a hole and returns to it on either side, an arc in a disk,
radial diagrams, the annulus without arcs and with a closed arc, a strand through two holes and
a diagram with four inputs.  The two directions of a closed arc give different diagrams over
one diagram without directions, and they are the only ones; strings that no arcs can follow
carry no diagram; the numbering of the regions does not matter.  For placing diagrams into
holes: the closed curve
that appears when an arc is placed into a hole gets the direction of its arcs, and the closed
arc with the other direction is not the result; a closed arc placed into a hole and a closed
arc of the diagram whose hole is filled keep their directions; every diagram placed into the
hole of a radial diagram is given back, and a radial diagram placed into a hole leaves it as it
is; one diagram can be placed into one hole of several; and there is always exactly one result.
-/

namespace BarNatan.OrientedPlanarArcDiagramSanity

open BarNatan

/-! ### Diagrams used in the tests -/

/-- A family of strings indexed by no hole is the empty family. -/
theorem eq_elim0 (ss : Fin 0 → List Bool) : ss = fun i => i.elim0 := funext fun i => i.elim0

/-- The wiring diagram of the disk without holes and without marked points with `n` closed
arcs. -/
def loopsDiagram (ss : Fin 0 → List Bool) (n : ℕ) :
    ArcDiagram (Fin 0) (fun i => (ss i).length) 0 where
  pair x := x
  pair_pair _ := rfl
  pair_ne x := x.elim (fun q => q.elim0) (fun y => y.1.elim0)
  loops := n

/-- The closed arc in a disk without holes, without its direction: the region `0` borders the
outer circle and the region `1` is the inside of the closed arc. -/
def circleCode (ss : Fin 0 → List Bool) : PlanarArcCode (Fin 0) (fun i => (ss i).length) 0 :=
  .mk (loopsDiagram ss 1) 2 (fun _ => 0) (fun _ => 0) (fun _ => s(0, 1))
    (by obtain rfl := eq_elim0 ss; unfold ArcDiagram.IsRegions; decide)

/-- The closed arc in a disk without holes, directed counterclockwise when `inside` is `true`,
so that the region that it encloses, the region `1`, is on its left, and clockwise otherwise. -/
def circle (ss : Fin 0 → List Bool) (inside : Bool) : OrientedPlanarArcCode (Fin 0) ss [] :=
  .mk (circleCode ss) (fun _ => (if inside then 1 else 0 : Fin 2))
    (by cases inside <;> exact (show ∀ _ : Fin 1, (_ : Fin 2) ∈ s((0 : Fin 2), 1) by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))

/-- The record `circle ss inside` with the names of its two regions exchanged: the region `1`
borders the outer circle and the region `0` is the inside of the closed arc. -/
def circleRenamed (ss : Fin 0 → List Bool) (inside : Bool) :
    OrientedPlanarArcCode (Fin 0) ss [] :=
  .mk (.mk (loopsDiagram ss 1) 2 (fun _ => 1) (fun _ => 1) (fun _ => s(0, 1))
      (by obtain rfl := eq_elim0 ss; unfold ArcDiagram.IsRegions; decide))
    (fun _ => (if inside then 0 else 1 : Fin 2))
    (by cases inside <;> exact (show ∀ _ : Fin 1, (_ : Fin 2) ∈ s((0 : Fin 2), 1) by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))

/-- Two closed arcs side by side in a disk without holes, without their directions: the first
encloses the region `1` and the second the region `2`. -/
def twoCirclesCode (ss : Fin 0 → List Bool) :
    PlanarArcCode (Fin 0) (fun i => (ss i).length) 0 :=
  .mk (loopsDiagram ss 2) 3 (fun _ => 0) (fun _ => 0) ![s(0, 1), s(0, 2)]
    (by obtain rfl := eq_elim0 ss; unfold ArcDiagram.IsRegions; decide)

/-- Two closed arcs side by side in a disk without holes: the first is directed counterclockwise
when `a` is `true` and the second when `b` is `true`. -/
def twoCircles (ss : Fin 0 → List Bool) (a b : Bool) : OrientedPlanarArcCode (Fin 0) ss [] :=
  .mk (twoCirclesCode ss) (![if a then 1 else 0, if b then 2 else 0] : Fin 2 → Fin 3)
    (by
      cases a <;> cases b <;>
      exact (show ∀ l : Fin 2, (![_, _] : Fin 2 → Fin 3) l ∈
        (![s(0, 1), s(0, 2)] : Fin 2 → Sym2 (Fin 3)) l by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))

/-- The diagram with one hole carrying the string out, in and no marked point on the outer
circle, whose only arc leaves the hole at its first marked point and enters it at the second
one.  The arc and the hole enclose the region `1`, which borders the piece of the boundary of
the hole from the first marked point to the second when `short` is `true`, so that the arc turns
counterclockwise around it, and the other piece, with the base point, otherwise, so that the
arc turns clockwise around the hole. -/
def handle (short : Bool) : OrientedPlanarArcCode (Fin 1) (fun _ => [false, true]) [] :=
  .mk (.mk { pair := fun x => Sum.elim (fun q => Sum.inl q)
               (fun y => Sum.inr ⟨y.1, Fin.rev y.2⟩) x, loops := 0 } 2
      (fun x => Sum.elim (fun _ => 0)
        (fun y => if short then ⟨y.2, y.2.isLt⟩ else Fin.rev y.2) x)
      (fun c => if short then 0 else c.elim 0 fun _ => 1) Fin.elim0
      (by cases short <;> (unfold ArcDiagram.IsRegions; decide)))
    Fin.elim0 (fun l => l.elim0)

/-- The diagram without holes whose only arc enters the disk at the second marked point of the
outer circle and leaves it at the first one. -/
def cap : OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [false, true] :=
  .mk (.mk { pair := fun x => Sum.elim (fun q => Sum.inl (Fin.rev q)) (fun y => y.1.elim0) x,
             loops := 0 } 2
      (fun x => Sum.elim (fun q => Fin.rev q) (fun y => y.1.elim0) x) (fun _ => 0) Fin.elim0)
    Fin.elim0 (fun l => l.elim0)

/-- The radial diagram whose first arc runs from the hole to the outer circle and whose second
arc runs from the outer circle to the hole. -/
def radialOutIn : OrientedPlanarArcCode (Fin 1) (fun _ => [false, true]) [false, true] :=
  .mk (.mk (ArcDiagram.radial 2) 2 (fun x => Sum.elim (fun q => q) (fun y => Fin.rev y.2) x)
      (fun _ => 1) Fin.elim0)
    Fin.elim0 (fun l => l.elim0)

/-- The annulus without arcs: the radial diagram without marked points. -/
def annulus : OrientedPlanarArcCode (Fin 1) (fun _ => []) [] :=
  .mk (.mk (ArcDiagram.radial 0) 1 (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0
    (fun l => l.elim0)

/-- The annulus with one closed arc, which lies beside the hole and does not go around it: the
region `0` borders the outer circle and the hole, and the region `1` is the inside of the closed
arc, which is directed counterclockwise when `inside` is `true` and clockwise otherwise. -/
def annulusLoop (inside : Bool) : OrientedPlanarArcCode (Fin 1) (fun _ => []) [] :=
  .mk (.mk { ArcDiagram.radial 0 with loops := 1 } 2 (fun _ => 0) (fun _ => 0)
      (fun _ => s(0, 1)))
    (fun _ => (if inside then 1 else 0 : Fin 2))
    (by cases inside <;> exact (show ∀ _ : Fin 1, (_ : Fin 2) ∈ s((0 : Fin 2), 1) by decide))
    (fun x => x.elim (fun q => q.elim0) (fun y => y.2.elim0))

/-- The disk without holes and without arcs. -/
def disk : OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [] :=
  .mk (.mk (loopsDiagram (fun i => i.elim0) 0) 1 (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0
    (fun l => l.elim0)

/-- The diagram with two holes in which a strand leaves the first hole, passes through the
second hole, which it enters at its first marked point and leaves at the second one, and leaves
the output disk.  Its arcs do not cut the disk: there is one region. -/
def chain : OrientedPlanarArcCode (Fin 2) ![[false], [true, false]] [false] :=
  .mk (.mk { pair := fun x => match x with
               | Sum.inl _ => Sum.inr ⟨1, (1 : Fin 2)⟩
               | Sum.inr ⟨0, _⟩ => Sum.inr ⟨1, (0 : Fin 2)⟩
               | Sum.inr ⟨1, p⟩ => if (p : ℕ) = 0 then Sum.inr ⟨0, (0 : Fin 1)⟩ else Sum.inl 0,
             loops := 0 } 1
      (fun _ => 0) (fun _ => 0) Fin.elim0)
    Fin.elim0 (fun l => l.elim0)

/-- The radial diagram with one arc, which runs from the hole to the outer circle. -/
def radialOut : OrientedPlanarArcCode (Fin 1) (fun _ => [false]) [false] :=
  .mk (.mk (ArcDiagram.radial 1) 1 (fun _ => 0) (fun _ => 0) Fin.elim0) Fin.elim0
    (fun l => l.elim0)

/-- The diagram without holes whose only arc enters the disk at the first marked point of the
outer circle and leaves it at the second one. -/
def strand : OrientedPlanarArcCode (Fin 0) (fun _ => [false]) [true, false] :=
  .mk (.mk { pair := fun x => Sum.elim (fun q => Sum.inl (Fin.rev q)) (fun y => y.1.elim0) x,
             loops := 0 } 2
      (fun x => Sum.elim (fun q => Fin.rev q) (fun y => y.1.elim0) x) (fun _ => 0) Fin.elim0)
    Fin.elim0 (fun l => l.elim0)

/-- The diagrams placed into the two holes of `chain`: the radial diagram, which leaves the
first hole as it is, and a strand without holes, which fills the second hole. -/
def chainPieces : ∀ i : Fin 2,
    OrientedPlanarArcCode (Fin (![1, 0] i)) (fun _ => [false]) (![[false], [true, false]] i)
  | 0 => radialOut
  | 1 => strand

/-- The only hole that remains when the second hole of `chain` is filled. -/
def chainHoles : (Σ i : Fin 2, Fin (![1, 0] i)) ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => ⟨0, (0 : Fin 1)⟩, by decide, by decide⟩

/-- An oriented planar arc diagram with four inputs, over the diagram `fourInput r` of the tests
of planar arc diagrams.  A strand enters the disk at the first marked point of the outer circle,
passes through the holes `0` and `1` and leaves the disk at the second marked point; a second
strand enters the disk at the third marked point, passes through the hole `2` and leaves the
disk at the fourth one; an arc leaves the hole `3` at its second marked point and returns to it
at the first one, and this piece lies in the region `r`; and a closed arc in the region `0`
encloses the region `4`, directed counterclockwise when `inside` is `true` and clockwise
otherwise. -/
def fourInput (r : Fin 3) (inside : Bool) :
    OrientedPlanarArcCode (Fin 4) (fun _ => [true, false]) [true, false, true, false] :=
  .mk (PlanarArcDiagramSanity.fourInput r) (fun _ => (if inside then 4 else 0 : Fin 5))
    (by cases inside <;> exact (show ∀ _ : Fin 1, (_ : Fin 5) ∈ s((0 : Fin 5), 4) by decide))
    (show ArcDiagram.IsOrientedBy (fun _ => [true, false]) [true, false, true, false]
      PlanarArcDiagramSanity.fourInputWiring by decide)

/-- The holes of the result of placing a diagram without holes into the only hole of a
diagram. -/
def noHoles : (Σ _ : Fin 1, Fin 0) ≃ Fin 0 :=
  ⟨fun x => x.2, fun c => c.elim0, fun x => x.2.elim0, fun c => c.elim0⟩

/-- The holes of the result of placing a diagram with one hole into the only hole of a
diagram. -/
def oneHole : (Σ _ : Fin 1, Fin 1) ≃ Fin 1 :=
  ⟨fun _ => 0, fun _ => ⟨0, 0⟩, by decide, by decide⟩

/-! ### Records -/

/-- The radial diagram with two arcs is an oriented planar arc diagram for the strings out, in
on both circles. -/
theorem toArcDiagram_radialOutIn :
    (OrientedPlanarArcDiagram.mk radialOutIn).toArcDiagram = ArcDiagram.radial 2 := rfl

/-- The diagram with four inputs has the wiring diagram of the diagram with four inputs of the
tests of planar arc diagrams, whatever the region of the piece at the hole `3` and the direction
of the closed arc, and its strands run as described: the arc that starts at the first marked
point of the outer circle stops at the hole `0`, and the arc that starts at the hole `0` stops
at the hole `1`. -/
theorem toArcDiagram_fourInput (r : Fin 3) (inside : Bool) :
    (OrientedPlanarArcDiagram.mk (fourInput r inside)).toArcDiagram =
        PlanarArcDiagramSanity.fourInputWiring ∧
      (OrientedPlanarArcDiagram.mk (fourInput r inside)).toArcDiagram.pair (Sum.inl 0) =
        Sum.inr ⟨0, (0 : Fin 2)⟩ ∧
      (OrientedPlanarArcDiagram.mk (fourInput r inside)).toArcDiagram.pair
        (Sum.inr ⟨0, (1 : Fin 2)⟩) = Sum.inr ⟨1, (0 : Fin 2)⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- In the diagram with two holes the arc that starts at the first hole stops at the first
marked point of the second hole, and the arc that starts at the second marked point of the
second hole stops at the outer circle. -/
theorem pair_chain :
    (OrientedPlanarArcDiagram.mk chain).toArcDiagram.pair (Sum.inr ⟨0, (0 : Fin 1)⟩) =
        Sum.inr ⟨1, (0 : Fin 2)⟩ ∧
      (OrientedPlanarArcDiagram.mk chain).toArcDiagram.pair (Sum.inr ⟨1, (1 : Fin 2)⟩) =
        Sum.inl 0 :=
  ⟨rfl, rfl⟩

/-- The two directions of a closed arc are given by the region on its left: the inside for the
counterclockwise closed arc and the region at the outer circle for the clockwise one. -/
theorem left_circle (ss : Fin 0 → List Bool)
    (l : Fin (circle ss true).toPlanarArcCode.toArcDiagram.loops) :
    ((circle ss true).left l : ℕ) = 1 ∧ ((circle ss false).left l : ℕ) = 0 :=
  ⟨rfl, rfl⟩

/-- In every record of an oriented planar arc diagram, the two regions that a closed arc
separates are the region on its left and one other region: a closed arc has two different
sides, so that the region on its left is a direction. -/
theorem exists_sides_eq {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} (D : OrientedPlanarArcDiagram ι ss s) :
    ∀ d : OrientedPlanarArcCode ι ss s, OrientedPlanarArcDiagram.mk d = D →
      ∀ l, ∃ r, r ≠ d.left l ∧ d.toPlanarArcCode.sides l = s(d.left l, r) := by
  intro d _ l
  obtain ⟨r, hr⟩ := Sym2.mem_iff_exists.1 (d.left_mem l)
  refine ⟨r, fun h => d.toPlanarArcCode.not_isDiag_sides l ?_, hr⟩
  rw [hr, h]
  exact Sym2.mk_isDiag_iff.2 rfl

/-- In every record of an oriented planar arc diagram, different closed arcs separate different
pairs of regions, so that a closed arc is known by the two regions that it separates, and its
direction by the one of them on its left. -/
theorem sides_injective {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} (D : OrientedPlanarArcDiagram ι ss s) :
    ∀ d : OrientedPlanarArcCode ι ss s, OrientedPlanarArcDiagram.mk d = D →
      Function.Injective d.toPlanarArcCode.sides :=
  fun d _ => d.toPlanarArcCode.sides_injective

/-- The arc in a disk is a record for the string out, in, and for no other direction of the same
arc: it is not oriented by the string in, in. -/
theorem cap_not_isOrientedBy :
    (OrientedPlanarArcDiagram.mk cap).toArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0)
        [false, true] ∧
      ¬ (OrientedPlanarArcDiagram.mk cap).toArcDiagram.IsOrientedBy (fun i : Fin 0 => i.elim0)
        [true, true] := by
  decide

/-! ### The directions of the closed arcs -/

/-- The closed arcs with the two directions are the same diagram when the directions are
forgotten. -/
theorem toPlanarArcDiagram_circle (ss : Fin 0 → List Bool) :
    (OrientedPlanarArcDiagram.mk (circle ss true)).toPlanarArcDiagram =
      PlanarArcDiagram.mk (circleCode ss) ∧
    (OrientedPlanarArcDiagram.mk (circle ss false)).toPlanarArcDiagram =
      PlanarArcDiagram.mk (circleCode ss) :=
  ⟨rfl, rfl⟩

/-- The counterclockwise and the clockwise closed arc are different oriented planar arc
diagrams. -/
theorem ne_circle (ss : Fin 0 → List Bool) :
    OrientedPlanarArcDiagram.mk (circle ss true) ≠
      OrientedPlanarArcDiagram.mk (circle ss false) := by
  intro h
  obtain ⟨eL, eR, r, hl⟩ := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
  have h0 : (0 : Fin 2) = eR (0 : Fin 2) := r.base none
  have h1 : (0 : Fin 2) = eR (1 : Fin 2) := hl (0 : Fin 1)
  exact absurd (eR.injective (h0.symm.trans h1)) (show (0 : Fin 2) ≠ 1 by decide)

/-- A closed arc has exactly two directions: an oriented planar arc diagram that is a closed
arc when the directions are forgotten is the counterclockwise or the clockwise closed arc. -/
theorem eq_circle_or (ss : Fin 0 → List Bool) (D : OrientedPlanarArcDiagram (Fin 0) ss [])
    (h : D.toPlanarArcDiagram = PlanarArcDiagram.mk (circleCode ss)) :
    D = OrientedPlanarArcDiagram.mk (circle ss true) ∨
      D = OrientedPlanarArcDiagram.mk (circle ss false) := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  obtain ⟨left, hm, ho, hd⟩ := d.exists_iso_mk_of_iso (circleCode ss)
    (PlanarArcDiagram.mk_eq_mk_iff.1 h)
  rw [OrientedPlanarArcDiagram.mk_eq_mk_iff.2 hd]
  have h0 : left (0 : Fin 1) = (0 : Fin 2) ∨ left (0 : Fin 1) = (1 : Fin 2) :=
    (show ∀ r : Fin 2, r = 0 ∨ r = 1 by decide) _
  have key : ∀ inside : Bool, left (0 : Fin 1) = (if inside then 1 else 0 : Fin 2) →
      OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.mk (circleCode ss) left hm ho) =
        OrientedPlanarArcDiagram.mk (circle ss inside) := by
    intro inside hi
    have hleft : left = fun _ => (if inside then 1 else 0 : Fin 2) := by
      funext l
      obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hi
    subst hleft
    rfl
  rcases h0 with h0 | h0
  · exact Or.inr (key false h0)
  · exact Or.inl (key true h0)

/-- Two closed arcs side by side have exactly four directions: the region on the left of each
of them is the outer region or the region that it encloses, never the region that the other
one encloses. -/
theorem eq_twoCircles (ss : Fin 0 → List Bool) (D : OrientedPlanarArcDiagram (Fin 0) ss [])
    (h : D.toPlanarArcDiagram = PlanarArcDiagram.mk (twoCirclesCode ss)) :
    ∃ a b, D = OrientedPlanarArcDiagram.mk (twoCircles ss a b) := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  obtain ⟨left, hm, ho, hd⟩ := d.exists_iso_mk_of_iso (twoCirclesCode ss)
    (PlanarArcDiagram.mk_eq_mk_iff.1 h)
  rw [OrientedPlanarArcDiagram.mk_eq_mk_iff.2 hd]
  have h0 : left (0 : Fin 2) = (0 : Fin 3) ∨ left (0 : Fin 2) = (1 : Fin 3) :=
    (show ∀ r : Fin 3, r ∈ s((0 : Fin 3), 1) → r = 0 ∨ r = 1 by decide) _ (hm (0 : Fin 2))
  have h1 : left (1 : Fin 2) = (0 : Fin 3) ∨ left (1 : Fin 2) = (2 : Fin 3) :=
    (show ∀ r : Fin 3, r ∈ s((0 : Fin 3), 2) → r = 0 ∨ r = 2 by decide) _ (hm (1 : Fin 2))
  have key : ∀ a b : Bool, left (0 : Fin 2) = (if a then 1 else 0 : Fin 3) →
      left (1 : Fin 2) = (if b then 2 else 0 : Fin 3) →
      ∃ a b, OrientedPlanarArcDiagram.mk (OrientedPlanarArcCode.mk (twoCirclesCode ss) left hm ho) =
        OrientedPlanarArcDiagram.mk (twoCircles ss a b) := by
    intro a b ha hb
    refine ⟨a, b, ?_⟩
    have hleft : left = (![if a then 1 else 0, if b then 2 else 0] : Fin 2 → Fin 3) := by
      funext l
      rcases (show ∀ l : Fin 2, l = 0 ∨ l = 1 by decide) l with rfl | rfl
      · exact ha
      · exact hb
    subst hleft
    rfl
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact key false false h0 h1
  · exact key false true h0 h1
  · exact key true false h0 h1
  · exact key true true h0 h1

/-- No oriented planar arc diagram without holes has the string in, in on its outer circle: its
only arc would have to start at both of its ends. -/
theorem isEmpty_in_in (ss : Fin 0 → List Bool) :
    IsEmpty (OrientedPlanarArcDiagram (Fin 0) ss [true, true]) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨d, rfl⟩ := D.exists_mk
  have h := d.oriented (Sum.inl 0)
  have h1 : ∀ x : ArcEnd (Fin 0) (fun i => (ss i).length) 2,
      ArcDiagram.isStart ss [true, true] x = true := by
    rintro (q | ⟨i, -⟩)
    · fin_cases q <;> rfl
    · exact i.elim0
  rw [h1, h1] at h
  exact absurd h (by decide)

/-- The diagram with four inputs gives six different oriented planar arc diagrams with one
wiring diagram: the piece at the hole `3` lies in one of three regions, and the closed arc has
one of two directions. -/
theorem mk_fourInput_injective :
    Function.Injective fun p : Fin 3 × Bool => OrientedPlanarArcDiagram.mk (fourInput p.1 p.2) := by
  rintro ⟨r, b⟩ ⟨r', b'⟩ h
  have hr : r = r' := PlanarArcDiagramSanity.mk_fourInput_injective
    (congrArg OrientedPlanarArcDiagram.toPlanarArcDiagram h)
  subst hr
  obtain ⟨eL, eR, hR, hl⟩ := OrientedPlanarArcDiagram.mk_eq_mk_iff.1 h
  have h0 : (0 : Fin 5) = eR (0 : Fin 5) := hR.region (Sum.inl 0)
  have h1 := hl (0 : Fin 1)
  cases b <;> cases b'
  · rfl
  · have h2 : (4 : Fin 5) = eR (0 : Fin 5) := h1
    exact absurd (h2.trans h0.symm) (show (4 : Fin 5) ≠ 0 by decide)
  · have h2 : (0 : Fin 5) = eR (4 : Fin 5) := h1
    exact absurd (eR.injective (h2.symm.trans h0)) (show (4 : Fin 5) ≠ 0 by decide)
  · rfl

/-- An oriented planar arc diagram without closed arcs carries no more than its diagram without
directions: two oriented planar arc diagrams that are one planar arc diagram without closed arcs
when the directions are forgotten are equal. -/
theorem eq_of_toPlanarArcDiagram_eq {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} {D D' : OrientedPlanarArcDiagram ι ss s}
    (h0 : D.toPlanarArcDiagram.toArcDiagram.loops = 0)
    (h : D.toPlanarArcDiagram = D'.toPlanarArcDiagram) : D = D' := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  obtain ⟨d', rfl⟩ := D'.exists_mk
  exact OrientedPlanarArcDiagram.mk_eq_mk_iff.2
    (OrientedPlanarArcCode.iso_of_loops_eq_zero h0 (PlanarArcDiagram.mk_eq_mk_iff.1 h))

/-! ### The numbering of the closed arcs and of the regions does not matter -/

/-- Exchanging the names of the two regions of a closed arc gives a record of the same oriented
diagram: the region on the left is renamed with the others. -/
theorem eq_circleRenamed (ss : Fin 0 → List Bool) (inside : Bool) :
    OrientedPlanarArcDiagram.mk (circleRenamed ss inside) =
      OrientedPlanarArcDiagram.mk (circle ss inside) := by
  refine OrientedPlanarArcDiagram.mk_eq_mk_iff.2
    ⟨Equiv.refl (Fin 1), Equiv.swap (0 : Fin 2) (1 : Fin 2),
      ⟨fun _ => rfl, fun x => ?_, ?_, ?_⟩, ?_⟩
  · exact x.elim (fun q => q.elim0) (fun y => y.1.elim0)
  · exact (show ∀ _ : Option (Fin 0), (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 by decide)
  · exact (show ∀ _ : Fin 1, s((0 : Fin 2), 1) = (s((0 : Fin 2), 1)).map (Equiv.swap 0 1) by
      decide)
  · cases inside
    · exact (show ∀ _ : Fin 1, (0 : Fin 2) = Equiv.swap (0 : Fin 2) 1 1 by decide)
    · exact (show ∀ _ : Fin 1, (1 : Fin 2) = Equiv.swap (0 : Fin 2) 1 0 by decide)

/-- Two records have the same class exactly when they are records of one oriented diagram:
they have the same arcs between marked points, and their closed arcs and regions correspond
under a renaming that keeps the regions on the left of the closed arcs. -/
theorem mk_eq_mk_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
    {D D' : OrientedPlanarArcCode ι ss s} :
    OrientedPlanarArcDiagram.mk D = OrientedPlanarArcDiagram.mk D' ↔
      ∃ (eL : Fin D.toPlanarArcCode.toArcDiagram.loops ≃
          Fin D'.toPlanarArcCode.toArcDiagram.loops)
        (eR : Fin D.toPlanarArcCode.regions ≃ Fin D'.toPlanarArcCode.regions),
        D.toPlanarArcCode.IsRenaming D'.toPlanarArcCode eL eR ∧
          ∀ l, D'.left (eL l) = eR (D.left l) :=
  OrientedPlanarArcDiagram.mk_eq_mk_iff

/-- Every oriented planar arc diagram has a record. -/
theorem exists_mk {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
    (D : OrientedPlanarArcDiagram ι ss s) :
    ∃ d : OrientedPlanarArcCode ι ss s, OrientedPlanarArcDiagram.mk d = D :=
  D.exists_mk

/-! ### Placing diagrams into holes -/

/-- Placing the arc in a disk into the hole closes the arc that leaves the hole and returns to
it, and the closed arc is directed as its two arcs are: it is the counterclockwise closed arc
exactly when the arc turns counterclockwise around the region that it encloses with the hole. -/
theorem isSubst_handle_cap_iff (short inside : Bool) :
    (OrientedPlanarArcDiagram.mk (handle short)).IsSubst
      (fun _ => OrientedPlanarArcDiagram.mk cap) noHoles
      (OrientedPlanarArcDiagram.mk (circle (fun c => (noHoles.symm c).2.elim0) inside)) ↔
        inside = short := by
  rw [OrientedPlanarArcDiagram.isSubst_mk_iff]
  constructor
  · rintro ⟨-, J, hJ, hL⟩
    have h3 := hJ.base_outer
    cases short <;> cases inside
    · rfl
    · obtain ⟨l, -, h1⟩ := (hL s(J (Sum.inl (1 : Fin 2)), J (Sum.inl (0 : Fin 2)))
        (J (Sum.inl (0 : Fin 2)))).2
        (Or.inr (Or.inr ⟨0, 0, by decide, by decide, rfl, rfl⟩))
      have h4 : (1 : Fin 2) = J (Sum.inl (0 : Fin 2)) := h1
      have h5 : (0 : Fin 2) = J (Sum.inl (0 : Fin 2)) := h3
      exact absurd (h4.trans h5.symm) (by decide)
    · obtain ⟨l, h2, h1⟩ := (hL s(J (Sum.inl (0 : Fin 2)), J (Sum.inl (1 : Fin 2)))
        (J (Sum.inl (1 : Fin 2)))).2
        (Or.inr (Or.inr ⟨0, 0, by decide, by decide, rfl, rfl⟩))
      have h4 : (0 : Fin 2) = J (Sum.inl (1 : Fin 2)) := h1
      have h5 : (0 : Fin 2) = J (Sum.inl (0 : Fin 2)) := h3
      have h6 : s((0 : Fin 2), 1) = s(J (Sum.inl (0 : Fin 2)), J (Sum.inl (1 : Fin 2))) := h2
      rw [← h4, ← h5] at h6
      exact absurd h6 (show s((0 : Fin 2), (1 : Fin 2)) ≠ s((0 : Fin 2), (0 : Fin 2)) by decide)
    · rfl
  · rintro rfl
    cases inside
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun r : Fin 2 => r) (fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2),
        ⟨fun b => ⟨Sum.inl b, rfl⟩, by decide, by decide, by decide, fun q => q.elim0,
          fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun r : Fin 2 => r) (fun y : (_ : Fin 1) × Fin 2 => y.2),
        ⟨fun b => ⟨Sum.inl b, rfl⟩, by decide, by decide, by decide, fun q => q.elim0,
          fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide

/-- The arc that leaves a hole and returns to it can pass on either side of the hole: these
are two different oriented planar arc diagrams with one wiring diagram and without closed
arcs. -/
theorem ne_handle :
    (handle true).toPlanarArcCode.toArcDiagram = (handle false).toPlanarArcCode.toArcDiagram ∧
      OrientedPlanarArcDiagram.mk (handle true) ≠ OrientedPlanarArcDiagram.mk (handle false) := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 := (isSubst_handle_cap_iff true true).2 rfl
  rw [h] at h1
  exact absurd ((isSubst_handle_cap_iff false true).1 h1) (by decide)

/-- The direction of the closed curve that appears is part of the result: the closed arc with
the other direction is the same diagram when the directions are forgotten, and it is not the
result of placing the arc in a disk into the hole. -/
theorem not_isSubst_handle_cap (short : Bool) :
    (OrientedPlanarArcDiagram.mk
        (circle (fun c => (noHoles.symm c).2.elim0) (!short))).toPlanarArcDiagram =
      (OrientedPlanarArcDiagram.mk
        (circle (fun c => (noHoles.symm c).2.elim0) short)).toPlanarArcDiagram ∧
    ¬ (OrientedPlanarArcDiagram.mk (handle short)).IsSubst
      (fun _ => OrientedPlanarArcDiagram.mk cap) noHoles
      (OrientedPlanarArcDiagram.mk (circle (fun c => (noHoles.symm c).2.elim0) (!short))) := by
  refine ⟨rfl, fun h => ?_⟩
  have h1 := (isSubst_handle_cap_iff short (!short)).1 h
  cases short <;> exact absurd h1 (by decide)

/-- Placing the radial diagram into the hole of a diagram leaves the diagram as it is. -/
theorem isSubst_handle_radial (short : Bool) :
    (OrientedPlanarArcDiagram.mk (handle short)).IsSubst
      (fun _ => OrientedPlanarArcDiagram.mk radialOutIn) oneHole
      (OrientedPlanarArcDiagram.mk (handle short)) := by
  rw [OrientedPlanarArcDiagram.isSubst_mk_iff]
  cases short
  · refine ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun r : Fin 2 => r) (fun y : (_ : Fin 1) × Fin 2 => y.2),
      ⟨fun b => ⟨Sum.inl b, rfl⟩, by decide, by decide, by decide, fun q => q.elim0,
        by decide, by decide, by decide, by decide⟩, ?_⟩
    unfold OrientedPlanarArcCode.IsLeftGluing
    decide
  · refine ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun r : Fin 2 => r) (fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2),
      ⟨fun b => ⟨Sum.inl b, rfl⟩, by decide, by decide, by decide, fun q => q.elim0,
        by decide, by decide, by decide, by decide⟩, ?_⟩
    unfold OrientedPlanarArcCode.IsLeftGluing
    decide

/-- The radial diagrams are units on the outside, for every oriented planar arc diagram: the
result of placing it into the hole of an oriented diagram whose arcs are radial is the diagram
itself, with its regions and the directions of its closed arcs, and nothing else. -/
theorem isSubst_radial {s : List Bool} {κ : Type} [Fintype κ] [DecidableEq κ]
    {ts : κ → List Bool} (R : OrientedPlanarArcDiagram (Fin 1) (fun _ => s) s)
    (hR : R.toArcDiagram = ArcDiagram.radial s.length) (D F : OrientedPlanarArcDiagram κ ts s) :
    R.IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => κ) F ↔ F = D :=
  ⟨fun h => h.unique (R.isSubst_radial hR D), fun h => h ▸ R.isSubst_radial hR D⟩

/-- The radial diagrams are units on the inside, for every oriented planar arc diagram: the
result of placing oriented diagrams whose arcs are radial into all its holes is the diagram
itself, with its regions and the directions of its closed arcs, and nothing else. -/
theorem isSubst_radial_right {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} (D : OrientedPlanarArcDiagram ι ss s)
    (R : ∀ i, OrientedPlanarArcDiagram (Fin 1) (fun _ => ss i) (ss i))
    (hR : ∀ i, (R i).toArcDiagram = ArcDiagram.radial (ss i).length)
    (F : OrientedPlanarArcDiagram ι ss s) :
    D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) F ↔ F = D :=
  ⟨fun h => h.unique (D.isSubst_radial_right R hR), fun h => h ▸ D.isSubst_radial_right R hR⟩

/-- One diagram placed into one hole, the other hole being left as it is: filling the second
hole of the diagram with two holes by a strand, with the radial diagram placed into the first
hole, gives the radial diagram with one arc, whose hole is the first hole. -/
theorem isSubst_chain :
    (OrientedPlanarArcDiagram.mk chain).IsSubst
      (fun i => OrientedPlanarArcDiagram.mk (chainPieces i)) chainHoles
      (OrientedPlanarArcDiagram.mk radialOut) := by
  rw [OrientedPlanarArcDiagram.isSubst_mk_iff]
  refine ⟨ArcDiagram.ext (by decide) (by decide),
    Sum.elim (fun r : Fin 1 => r) (fun _ => (0 : Fin 1)),
    ⟨fun b => ⟨Sum.inl (0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩,
      fun _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => Subsingleton.elim (α := Fin 1) _ _,
      by decide, fun _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ _ => Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _,
      fun _ => Subsingleton.elim (α := Fin 1) _ _, by decide⟩, ?_⟩
  unfold OrientedPlanarArcCode.IsLeftGluing
  decide

/-- Placing a closed arc into the hole of the annulus without arcs keeps its direction. -/
theorem isSubst_annulus_circle_iff (inside inside' : Bool) :
    (OrientedPlanarArcDiagram.mk annulus).IsSubst
      (fun _ => OrientedPlanarArcDiagram.mk (circle (fun i => i.elim0) inside)) noHoles
      (OrientedPlanarArcDiagram.mk (circle (fun c => (noHoles.symm c).2.elim0) inside')) ↔
        inside' = inside := by
  rw [OrientedPlanarArcDiagram.isSubst_mk_iff]
  constructor
  · rintro ⟨-, J, hJ, hL⟩
    have h0 : J (Sum.inr ⟨0, (0 : Fin 2)⟩) = (0 : Fin 2) :=
      (hJ.seam_base 0).symm.trans hJ.base_outer.symm
    cases inside <;> cases inside'
    · rfl
    · have h := (hL s((0 : Fin 2), (1 : Fin 2)) (1 : Fin 2)).1 ⟨(0 : Fin 1), rfl, rfl⟩
      rcases h with ⟨l, -, -⟩ | ⟨i, l, -, h1⟩ | ⟨i, p, -⟩
      · exact l.elim0
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact absurd (h1.symm.trans h0) (show (1 : Fin 2) ≠ 0 by decide)
      · exact p.elim0
    · have h := (hL s((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2)).1 ⟨(0 : Fin 1), rfl, rfl⟩
      rcases h with ⟨l, -, -⟩ | ⟨i, l, h2, h1⟩ | ⟨i, p, -⟩
      · exact l.elim0
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        have h3 : J (Sum.inr ⟨0, (1 : Fin 2)⟩) = (0 : Fin 2) := h1
        have h4 : s(J (Sum.inr ⟨0, (0 : Fin 2)⟩), J (Sum.inr ⟨0, (1 : Fin 2)⟩)) =
            s((0 : Fin 2), 1) := h2
        rw [h0, h3] at h4
        exact absurd h4 (show s((0 : Fin 2), (0 : Fin 2)) ≠ s((0 : Fin 2), (1 : Fin 2)) by decide)
      · exact p.elim0
    · rfl
  · rintro rfl
    cases inside'
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun _ : Fin 1 => (0 : Fin 2)) (fun y : (_ : Fin 1) × Fin 2 => y.2),
        ⟨fun b => ⟨Sum.inr ⟨0, b⟩, rfl⟩, fun _ p => p.elim0, by decide, by decide,
          fun q => q.elim0, fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun _ : Fin 1 => (0 : Fin 2)) (fun y : (_ : Fin 1) × Fin 2 => y.2),
        ⟨fun b => ⟨Sum.inr ⟨0, b⟩, rfl⟩, fun _ p => p.elim0, by decide, by decide,
          fun q => q.elim0, fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide

/-- Filling the hole of a diagram keeps the directions of the closed arcs of the diagram. -/
theorem isSubst_annulusLoop_disk_iff (inside inside' : Bool) :
    (OrientedPlanarArcDiagram.mk (annulusLoop inside)).IsSubst
      (fun _ => OrientedPlanarArcDiagram.mk disk) noHoles
      (OrientedPlanarArcDiagram.mk (circle (fun c => (noHoles.symm c).2.elim0) inside')) ↔
        inside' = inside := by
  rw [OrientedPlanarArcDiagram.isSubst_mk_iff]
  constructor
  · rintro ⟨-, J, hJ, hL⟩
    have h0 : J (Sum.inl (0 : Fin 2)) = (0 : Fin 2) := hJ.base_outer.symm
    cases inside <;> cases inside'
    · rfl
    · have h := (hL s((0 : Fin 2), (1 : Fin 2)) (1 : Fin 2)).1 ⟨(0 : Fin 1), rfl, rfl⟩
      rcases h with ⟨l, -, h1⟩ | ⟨i, l, -, -⟩ | ⟨i, p, -⟩
      · exact absurd (h1.symm.trans h0) (show (1 : Fin 2) ≠ 0 by decide)
      · exact l.elim0
      · exact p.elim0
    · have h := (hL s((0 : Fin 2), (1 : Fin 2)) (0 : Fin 2)).1 ⟨(0 : Fin 1), rfl, rfl⟩
      rcases h with ⟨l, h2, h1⟩ | ⟨i, l, -, -⟩ | ⟨i, p, -⟩
      · have h3 : J (Sum.inl (1 : Fin 2)) = (0 : Fin 2) := h1
        have h4 : s(J (Sum.inl (0 : Fin 2)), J (Sum.inl (1 : Fin 2))) = s((0 : Fin 2), 1) := h2
        rw [h0, h3] at h4
        exact absurd h4 (show s((0 : Fin 2), (0 : Fin 2)) ≠ s((0 : Fin 2), (1 : Fin 2)) by decide)
      · exact l.elim0
      · exact p.elim0
    · rfl
  · rintro rfl
    cases inside'
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun r : Fin 2 => r) (fun _ => (0 : Fin 2)),
        ⟨fun b => ⟨Sum.inl b, rfl⟩, fun _ p => p.elim0, by decide, by decide,
          fun q => q.elim0, fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide
    · refine ⟨ArcDiagram.ext (fun x => x.elim (fun q => q.elim0) (fun y => y.1.elim0))
        (by decide), Sum.elim (fun r : Fin 2 => r) (fun _ => (0 : Fin 2)),
        ⟨fun b => ⟨Sum.inl b, rfl⟩, fun _ p => p.elim0, by decide, by decide,
          fun q => q.elim0, fun c => c.elim0, by decide, fun c => c.elim0, by decide⟩, ?_⟩
      unfold OrientedPlanarArcCode.IsLeftGluing
      decide

/-- The classes of records are related by placing oriented diagrams into holes exactly when the
records are: the relation can be read off any records of the diagrams. -/
theorem isSubst_mk_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] {D : OrientedPlanarArcCode ι ss s}
    {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s} :
    (OrientedPlanarArcDiagram.mk D).IsSubst (fun i => OrientedPlanarArcDiagram.mk (E i)) τ
      (OrientedPlanarArcDiagram.mk F) ↔ D.IsSubst E τ F :=
  OrientedPlanarArcDiagram.isSubst_mk_iff

/-- The result of placing oriented diagrams into the holes of an oriented diagram is, when the
directions are forgotten, the result of placing the diagrams without directions. -/
theorem toPlanarArcDiagram_isSubst {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : OrientedPlanarArcDiagram ι ss s} {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)}
    {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) :
    D.toPlanarArcDiagram.IsSubst (fun i => (E i).toPlanarArcDiagram) τ F.toPlanarArcDiagram :=
  h.toPlanarArcDiagram_isSubst

/-- The arcs between marked points of the result of placing oriented diagrams into the holes of
an oriented diagram are those of the diagram and of the diagrams placed, joined along the
boundaries of the holes, and its closed arcs are counted likewise: its wiring diagram is the
composition of the wiring diagrams. -/
theorem toArcDiagram_of_isSubst {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : OrientedPlanarArcDiagram ι ss s} {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)}
    {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    (h : D.IsSubst E τ F) :
    F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain rfl : (fun i => OrientedPlanarArcDiagram.mk (e i)) = E := funext he
  exact h.1

/-- Placing oriented diagrams into the holes of an oriented diagram always has exactly one
result, so that the directions of the closed curves that appear are determined. -/
theorem existsUnique_isSubst {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool}
    {s : List Bool} {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {ts : ∀ i, κ i → List Bool} {ι' : Type} [Fintype ι'] [DecidableEq ι']
    (D : OrientedPlanarArcDiagram ι ss s) (E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i))
    (τ : (Σ i, κ i) ≃ ι') :
    ∃! F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s,
      D.IsSubst E τ F :=
  D.existsUnique_isSubst E τ

/-- Placing oriented diagrams into holes is associative: if `F` is the result of placing the
oriented diagrams `E i` into the holes of `D`, every `H i` is the result of placing the oriented
diagrams `G i j` into the holes of `E i`, and `K` is the result of placing the `H i` into the
holes of `D`, then `K` is also the result of placing the `G i j` into the holes of `F`. -/
theorem isSubst_assoc {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
    {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
    {us : ∀ i j, μ i j → List Bool}
    {D : OrientedPlanarArcDiagram ι ss s} {E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)}
    {G : ∀ i j, OrientedPlanarArcDiagram (μ i j) (us i j) (ts i j)}
    {F : OrientedPlanarArcDiagram (Σ i, κ i) (fun c => ts c.1 c.2) s}
    {H : ∀ i, OrientedPlanarArcDiagram (Σ j, μ i j) (fun c => us i c.1 c.2) (ss i)}
    {K : OrientedPlanarArcDiagram (Σ i, Σ j, μ i j) (fun c => us c.1 c.2.1 c.2.2) s}
    (hF : D.IsSubst E (Equiv.refl _) F) (hH : ∀ i, (E i).IsSubst (G i) (Equiv.refl _) (H i))
    (hK : D.IsSubst H (Equiv.refl _) K) :
    F.IsSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain rfl : (fun i => OrientedPlanarArcDiagram.mk (e i)) = E := funext he
  choose g hg using fun i j => (G i j).exists_mk
  obtain rfl : (fun i j => OrientedPlanarArcDiagram.mk (g i j)) = G :=
    funext fun i => funext (hg i)
  obtain ⟨f, rfl⟩ := F.exists_mk
  choose h hh using fun i => (H i).exists_mk
  obtain rfl : (fun i => OrientedPlanarArcDiagram.mk (h i)) = H := funext hh
  obtain ⟨k', rfl⟩ := K.exists_mk
  exact OrientedPlanarArcDiagram.isSubst_mk_iff.2
    ((OrientedPlanarArcDiagram.isSubst_mk_iff.1 hF).assoc
      (fun i => OrientedPlanarArcDiagram.isSubst_mk_iff.1 (hH i))
      (OrientedPlanarArcDiagram.isSubst_mk_iff.1 hK))

end BarNatan.OrientedPlanarArcDiagramSanity

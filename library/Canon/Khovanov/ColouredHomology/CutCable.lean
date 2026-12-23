/-
The cable of a link diagram with boxes at marked points of the link.
-/
import Canon.Khovanov.ColouredHomology.CutPoints
import Canon.Lemmas.BarNatan.BandCut
import Canon.Lemmas.BarNatan.CodeRecord
import Canon.Lemmas.Diagram.CableSide
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Fintype

/-!
# Cut cables

The coloured homology and the coloured Jones polynomial of a link are computed from a diagram by
choosing marked points away from the crossings, at least one on each component, drawing the
component of colour `n` as a band of `n` parallel strands and putting a box on the band at every
marked point.  The arcs that are left form an arc diagram with a hole for each crossing of the cable
and a box for each marked point.

## Main definitions

* `FurtherNotions.CutCable.MarkedPoints`: the collections of marked points.
* `Diagram.PD.cutCable`: the cut cable.
* `FurtherNotions.CutCable.atCutPoints`: the case of one box on each component.
-/

open BarNatan

namespace Diagram

namespace PD

variable {P : PD} {k : ℕ}

/-- The numbers of parallel strands when the component `i` has the colour `n (e i)`. -/
abbrev colourMult (e : P.Component ≃ Fin k) (n : Fin k → ℕ) : P.Component → ℕ := fun i => n (e i)

/-- For positive colours every crossing is kept in the cable. -/
theorem inCable_colourMult (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (c : P.Crossing) : P.InCable (colourMult e n) c :=
  ⟨hn _, hn _⟩

/-- A dart of a cable as a marked point of the arc diagram of its code. -/
def dartEnd {Q : PD} (x : Q.Dart) : ArcEnd (Fin Q.numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨x.1, x.2⟩

/-- Different darts are different points. -/
theorem dartEnd_injective {Q : PD} : Function.Injective (dartEnd (Q := Q)) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Sum.inr_injective h)
  exact Prod.ext rfl (eq_of_heq h')

end PD

end Diagram

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {m : P.Component → ℕ} {r : ℕ} {l : Fin r → ℕ}

/-- The bands of parallel strands when the component `i` is drawn `m i` times.  A band leaves a
crossing that is kept in the cable, along a dart in the direction of the orientation, and runs to
the next such crossing; a component without a crossing in the cable is one closed band. -/
abbrev Band (o : P.Orientation) (m : P.Component → ℕ) : Type :=
  {d : P.Dart // o.out d = true ∧ P.InCable m d.1} ⊕
    {i : P.Component // ∀ d, P.componentOf d = i → ¬ P.InCable m d.1}

/-- The component that a band belongs to. -/
def bandComponent : Band o m → P.Component :=
  Sum.elim (fun d => P.componentOf d.1) Subtype.val

/-- A collection of marked points of the link, away from the crossings and at least one on each
component: the point number `j` lies on the band `b j`, where there are `l j` strands.  Several
points on a band follow each other, in the direction of the orientation, in the order of their
numbers. -/
def MarkedPoints (o : P.Orientation) (m : P.Component → ℕ) (l : Fin r → ℕ) : Type :=
  {b : Fin r → Band o m //
    (∀ j, m (bandComponent (b j)) = l j) ∧ ∀ i, ∃ j, bandComponent (b j) = i}

/-- Where strands end when all bands are cut at their marked points: `Sum.inl d` stands for the two
crossings at the ends of the band that starts along `d`, and `Sum.inr j` for the marked point
`j`. -/
abbrev Stop (o : P.Orientation) (m : P.Component → ℕ) (r : ℕ) : Type :=
  {d : P.Dart // o.out d = true ∧ P.InCable m d.1} ⊕ Fin r

/-- The band on which a stop lies. -/
def stopBand (b : Fin r → Band o m) : Stop o m r → Band o m := Sum.elim Sum.inl b

/-- The stops on a band in the order in which its strands meet them. -/
def stops (b : Fin r → Band o m) (t : Band o m) : List (Stop o m r) :=
  Sum.elim (fun d => [Sum.inl d]) (fun _ => []) t ++
    ((List.finRange r).filter fun j => b j = t).map Sum.inr

/-- The list has all stops that lie on the band. -/
theorem mem_stops {b : Fin r → Band o m} {t : Band o m} {x : Stop o m r} :
    x ∈ stops b t ↔ stopBand b x = t := by
  rcases x with d | j <;> rcases t with d' | i <;> simp [stops, stopBand, eq_comm]

/-- The next stop on the same band; the last one is followed by the first. -/
def next (b : Fin r → Band o m) : Equiv.Perm (Stop o m r) where
  toFun x := (stops b (stopBand b x)).formPerm x
  invFun x := (stops b (stopBand b x)).formPerm.symm x
  left_inv x := by
    have h : stopBand b ((stops b (stopBand b x)).formPerm x) = stopBand b x :=
      mem_stops.1 (List.formPerm_apply_mem_of_mem (mem_stops.2 rfl))
    beta_reduce
    rw [h, Equiv.symm_apply_apply]
  right_inv x := by
    have h : stopBand b ((stops b (stopBand b x)).formPerm.symm x) = stopBand b x :=
      mem_stops.1 (List.mem_of_formPerm_apply_mem
        (by rw [Equiv.apply_symm_apply]; exact mem_stops.2 rfl))
    beta_reduce
    rw [h, Equiv.apply_symm_apply]

/-- The next stop lies on the same band. -/
theorem stopBand_next (b : Fin r → Band o m) (x : Stop o m r) :
    stopBand b (next b x) = stopBand b x :=
  mem_stops.1 (List.formPerm_apply_mem_of_mem (mem_stops.2 rfl))

/-- The start of the strand `p` of a band that leaves a crossing.  The strands are counted
counterclockwise around the grid of crossings that replaces it. -/
def start (d : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}) (p : ℕ)
    (hp : p < P.strandMult m d.1) : ArcEnd (Fin (P.cable m).numCrossings) (fun _ => 4) 0 :=
  dartEnd (P.cableDart m (P.cableEntry m d.1 p) (P.cableEntry_valid m d.1 p d.2.2 hp))

/-- Different strands have different starts. -/
theorem start_inj {d d' : {d : P.Dart // o.out d = true ∧ P.InCable m d.1}} {p p' : ℕ}
    {hp : p < P.strandMult m d.1} {hp' : p' < P.strandMult m d'.1}
    (h : start d p hp = start d' p' hp') : d = d' ∧ p = p' := by
  obtain ⟨hd, hpp⟩ := cableEntry_inj hp hp' (cableDart_inj.1 (dartEnd_injective h))
  exact ⟨Subtype.ext hd, hpp⟩

/-- The point at which the strand `p` leaves a stop, along the orientation: the start of the strand
at a crossing, or the top point `p` of a box, counted counterclockwise. -/
def leaving (Ω : MarkedPoints o m l) :
    (Σ x : Stop o m r, Fin (m (bandComponent (stopBand Ω.1 x)))) ↪
      ArcEnd (Fin (P.cable m).numCrossings ⊕ₗ Fin r) (ArcDiagram.cutSizes (fun _ => 4) l) 0 where
  toFun
    | ⟨Sum.inl d, p⟩ => ArcDiagram.cutOld l (start d p p.isLt)
    | ⟨Sum.inr j, p⟩ =>
        ArcDiagram.cutBox l (fun _ => 4) 0 j (ArcDiagram.boxTop (Fin.cast (Ω.2.1 j) p))
  inj' := by
    rintro ⟨d | j, p⟩ ⟨d' | j', p'⟩ h <;> beta_reduce at h
    · obtain ⟨rfl, hp⟩ := start_inj (ArcDiagram.cutOld_injective h)
      obtain rfl : p = p' := Fin.ext hp
      rfl
    · exact absurd h (ArcDiagram.cutOld_ne_cutBox _ _ _)
    · exact absurd h.symm (ArcDiagram.cutOld_ne_cutBox _ _ _)
    · obtain ⟨hj, hp⟩ := Sigma.mk.inj (Sum.inr_injective h)
      obtain rfl : j = j' := Sum.inr_injective (toLex.injective hj)
      obtain rfl : p = p' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val (eq_of_heq hp)))
      rfl

/-- The permutation of the points that takes each strand from where it leaves a stop to where it
leaves the next one. -/
def onward (Ω : MarkedPoints o m l) : Equiv.Perm (ArcEnd (Fin (P.cable m).numCrossings ⊕ₗ Fin r)
    (ArcDiagram.cutSizes (fun _ => 4) l) 0) :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.sigmaCongr (next Ω.1) fun x =>
    finCongr (congrArg (m ∘ bandComponent) (stopBand_next Ω.1 x).symm)) (leaving Ω)

/-- Cutting no band is a cut. -/
theorem isCut_none (Q : PD) (l : Fin r → ℕ) : (ArcDiagram.ofPD Q).IsCut (n := l) fun _ => none :=
  ⟨fun _ _ _ h => by simp [ArcDiagram.cutPoint] at h,
    fun _ _ _ h => by simp [ArcDiagram.cutPoint] at h⟩

/-- A link diagram with a box of `l j + l j` points beside it for every `j`, each closed up: its
point `q` is joined to the point `q.rev`, a top point to the bottom point below it. -/
def boxesApart (Q : PD) (l : Fin r → ℕ) :
    ArcDiagram (Fin Q.numCrossings ⊕ₗ Fin r) (ArcDiagram.cutSizes (fun _ => 4) l) 0 :=
  ArcDiagram.cutBands (ArcDiagram.ofPD Q) (fun _ => none) (isCut_none Q l)

end FurtherNotions.CutCable

namespace Diagram

namespace PD

open FurtherNotions.CutCable

variable {P : PD} {o : P.Orientation} {k : ℕ}

/-- Pictures of a coloured link diagram with boxes, one for each collection of marked points.  The
first part has the arcs, which run between the holes of the crossings of the cable and the boxes;
the second tells for each crossing whether the strand through the points `1` and `3` of its hole
passes over the strand through `0` and `2`. -/
def BoxedDiagram (o : P.Orientation) (e : P.Component ≃ Fin k) (n : Fin k → ℕ) : Type :=
  (∀ ⦃r : ℕ⦄ ⦃l : Fin r → ℕ⦄, MarkedPoints o (colourMult e n) l →
    ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r)
      (ArcDiagram.cutSizes (fun _ => 4) l) 0) × ((P.cable (colourMult e n)).Crossing → Bool)

/-- **The cut cable**: the picture of a link diagram with a colour on every component and boxes at
marked points.  In the diagram `P` with orientation `o`, whose components are numbered by `e`, each
strand of the component number `i` is replaced by `n i` parallel strands, none for the colour `0`,
and at every marked point these run through a box.  With one box on each component it is the cable
with its bands cut (`FurtherNotions.CutCable.cutCable_eq`), and straight strands in the boxes, at any
marked points, give the complex of the cable back
(`FurtherNotions.CutCable.nonempty_iso_cableComplex_of_marks`).

Convention: the picture of step (2) for any link diagram: holes for boxes P_l and crossings (over/under: 2nd part). CK p.16: only links (n=0), no category or complexes of flat ones. `colouredComplex`: colours ≥ 1, one box, chosen, per component (as good as more), CK's projector (falling) or Rozansky's (rising).

For a collection `Ω` of marked points, away from the crossings and at least one on each component,
the first part is an arc diagram.  It has a hole with four points for every crossing of the cable
`P.cable`, the dart `i` being its point `i`, and for the marked point `j` a box with `l j + l j`
points, where `l j` is the colour of its component.  All arcs inside the grid of crossings that
stands for a crossing of `P` are those of the cable.  The parallel strands that leave such a grid or
a box, along the orientation, run to the next box on their way or, if there is none, to the next
grid.  The bottom points `0, …, l j - 1` of a box receive the strands that arrive, numbered from
left to right as seen along the orientation, and those that go on leave from the top points,
numbered from right to left.  A component without crossings in the cable consists of concentric
circles through its boxes: no circle is left beside them.  The strands that pass over at the
crossings are those of the cable.

For positive colours `cutCable e n hn cut` is the arc diagram with one box on each component, at its
cut point.

The boxes are to be filled, one with `n + n` points by the `n`-th projector.  `colouredComplex` does
this with the categorified projector, `kauffmanLins` with the idempotent.

See more: hogancamp-mellit-torus-link-homology p.18
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: armond-head-tail-conjecture p.4
See more: armond-head-tail-conjecture p.7 -/
def cutCable (e : P.Component ≃ Fin k) (n : Fin k → ℕ) : BoxedDiagram o e n where
  fst _ l Ω :=
    { pair := fun x => (onward Ω).symm ((boxesApart (P.cable _) l).pair (onward Ω x))
      pair_pair := fun x => by
        rw [Equiv.apply_symm_apply, ArcDiagram.pair_pair, Equiv.symm_apply_apply]
      pair_ne := fun x h => (boxesApart (P.cable _) l).pair_ne _ ((Equiv.symm_apply_eq _).1 h)
      loops := 0 }
  snd := (P.cable (colourMult e n)).oddOver

end PD

end Diagram

namespace FurtherNotions.CutCable

open Diagram Diagram.PD

variable {P : PD} {o : P.Orientation} {k : ℕ}

/-- The band on which a component is cut. -/
def cutPlace {e : P.Component ≃ Fin k} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (cut : P.CutPoints o) : P.Component → Band o (colourMult e n)
  | Sum.inl q => Sum.inl ⟨cut.dart q, cut.out_dart q, inCable_colourMult e n hn _⟩
  | Sum.inr l => Sum.inr ⟨P.loopComponent l, fun _ h => (Sum.inl_ne_inr h).elim⟩

/-- It belongs to that component. -/
theorem bandComponent_cutPlace {e : P.Component ≃ Fin k} {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (cut : P.CutPoints o) : ∀ i, bandComponent (cutPlace (e := e) hn cut i) = i
  | Sum.inl q => congrArg Sum.inl (cut.mk_dart q)
  | Sum.inr _ => rfl

variable (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- One marked point on each component, at its cut point. -/
def cutMarks : MarkedPoints o (colourMult e n) n :=
  ⟨fun j => cutPlace hn cut (e.symm j),
    fun j => by rw [bandComponent_cutPlace, colourMult, Equiv.apply_symm_apply],
    fun i => ⟨e i, by rw [bandComponent_cutPlace, Equiv.symm_apply_apply]⟩⟩

variable {e n} in
/-- For positive colours and a choice of cut points: the arc diagram with one box on each component,
at its cut point. -/
abbrev atCutPoints (D : BoxedDiagram o e n) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0 :=
  D.1 (cutMarks e n hn cut)

instance : CoeFun (BoxedDiagram o e n) fun _ => (∀ i, 0 < n i) → P.CutPoints o →
    ArcDiagram (Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k)
      (ArcDiagram.cutSizes (fun _ => 4) n) 0 :=
  ⟨atCutPoints⟩

end FurtherNotions.CutCable

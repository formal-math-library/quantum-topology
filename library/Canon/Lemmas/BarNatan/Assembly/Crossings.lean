/-
Tangle diagrams cut into their crossings.
-/
import Canon.Lemmas.BarNatan.Assembly.Record
import Canon.Lemmas.BarNatan.HoleCut

/-!
# Tangle diagrams cut into their crossings

Outside small disks around its crossings a tangle diagram is a planar arc diagram, and it is put
together from these crossings in the holes of that planar arc diagram.

## Main definitions

* `BarNatan.OrientedTangleDiagram.crossingAt`: a small disk around a crossing.
* `BarNatan.OrientedTangleDiagram.crossingAssembly`: a diagram put together from its crossings.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- A small disk around the crossing `c`. -/
noncomputable abbrev crossingAt (c : Fin T.numCrossings) :
    OrientedTangleDiagram (dartString fun p => T.start (Sum.inr ⟨c, p⟩)) :=
  crossingPiece (T.oddOver c) _ (T.start_opp c)

theorem crossingAt_pair (c : Fin T.numCrossings) (p : Fin 4) :
    (T.crossingAt c).arcs.pair (Sum.inl p) = Sum.inr ⟨(0 : Fin 1), p⟩ ∧
      (T.crossingAt c).arcs.pair (Sum.inr ⟨(0 : Fin 1), p⟩) = Sum.inl p :=
  crossingPiece_pair _ _ _ p

theorem crossingAt_region (c : Fin T.numCrossings) (p : Fin 4) :
    (T.crossingAt c).region (Sum.inl p) = p ∧
      (T.crossingAt c).region (Sum.inr ⟨(0 : Fin 1), p⟩) = (p - 1 : Fin 4) :=
  crossingPiece_region _ _ _ p

theorem region_pair_dart (c : Fin T.numCrossings) (p : Fin 4) :
    T.region (T.arcs.pair (Sum.inr ⟨c, p⟩)) = T.region (Sum.inr ⟨c, p + 1⟩) := by
  have h := T.isRegions.2.1 (T.arcs.pair (Sum.inr ⟨c, p⟩))
  rw [T.arcs.pair_pair] at h
  refine h.symm.trans (congrArg (fun q : Fin 4 => T.region (Sum.inr ⟨c, q⟩)) ?_)
  exact finRotate_apply p

/-- The dart to which a marked point of a small disk around a crossing belongs. -/
def diskDart (x : ArcEnd (Fin 1) (fun _ => 4) 4) : Fin 4 := Sum.elim id (fun y => y.2) x

theorem diskDart_pair (c : Fin T.numCrossings) (x : ArcEnd (Fin 1) (fun _ => 4) 4) :
    diskDart ((T.crossingAt c).arcs.pair x) = diskDart x := by
  rcases x with p | ⟨i, p⟩
  · exact (congrArg diskDart (T.crossingAt_pair c p).1 :)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (congrArg diskDart (T.crossingAt_pair c p).2 :)

/-- The strands at a crossing, as curves of the diagram. -/
noncomputable def crossingStrand (c : Fin T.numCrossings) : (T.crossingAt c).Strand → T.Strand :=
  Curves.lift (fun x => Curves.thru (Sum.inr ⟨c, diskDart x⟩)) (fun l => Fin.elim0 l) fun x =>
    congrArg (fun p : Fin 4 => (Curves.thru (Sum.inr ⟨c, p⟩) : T.Strand)) (T.diskDart_pair c x)

theorem exists_thru_crossingAt (c : Fin T.numCrossings) (y : (T.crossingAt c).Strand) :
    ∃ p : Fin 4, Curves.thru (Sum.inl p) = y := by
  rcases y.exists_rep with ⟨p | ⟨i, p⟩, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨p, rfl⟩
  · refine ⟨p, (Curves.thru_apply _).symm.trans (congrArg Curves.thru ?_)⟩
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (T.crossingAt_pair c p).1
  · exact Fin.elim0 l

/-- The region next to a crossing, of the diagram. -/
def crossingRegion (c : Fin T.numCrossings) (q : Fin 4) : Fin T.regions :=
  T.region (Sum.inr ⟨c, (q + 1 : Fin 4)⟩)

theorem crossingRegion_rim (c : Fin T.numCrossings) (o : Option (Fin 4)) :
    T.crossingRegion c ((T.crossingAt c).rim o) = T.outside.holeRim ⟨c, o⟩ := by
  rcases o with - | p
  · show T.region (Sum.inr ⟨c, (3 + 1 : Fin 4)⟩) = T.base (some c)
    exact T.isRegions.2.2.1.2 c (0 : Fin 4) rfl
  · show T.crossingRegion c ((T.crossingAt c).region (Sum.inl ((finRotate 4).symm p))) =
      T.region (Sum.inr ⟨c, p⟩)
    rw [(T.crossingAt_region c _).1]
    refine congrArg (fun q : Fin 4 => T.region (Sum.inr ⟨c, q⟩)) ?_
    rw [← finRotate_apply]
    exact (finRotate 4).apply_symm_apply _

theorem crossingAt_rightLeft (c : Fin T.numCrossings) (p : Fin 4) :
    (T.crossingAt c).rightLeft (Curves.thru (Sum.inl p)) =
      if T.start (Sum.inr ⟨c, p⟩) then ((p - 1 : Fin 4), p) else (p, (p - 1 : Fin 4)) := by
  have h1 : (T.crossingAt c).start (Sum.inl p) = !T.start (Sum.inr ⟨c, p⟩) :=
    (congrArg (T.crossingAt c).start (T.crossingAt_pair c p).2).symm.trans
      ((T.crossingAt c).start_pair (Sum.inr ⟨(0 : Fin 1), p⟩))
  have h2 : (T.crossingAt c).region ((T.crossingAt c).arcs.pair (Sum.inl p)) = (p - 1 : Fin 4) :=
    (congrArg (T.crossingAt c).region (T.crossingAt_pair c p).1).trans (T.crossingAt_region c p).2
  refine ((T.crossingAt c).rightLeft_thru (Sum.inl p)).trans ?_
  rw [h1, h2, (T.crossingAt_region c p).1]
  cases T.start (Sum.inr ⟨c, p⟩) <;> rfl

/-- **A tangle diagram is put together from its crossings**, in the holes of the planar arc diagram
that it is outside small disks around them. -/
noncomputable def crossingAssembly : T.outside.Assembly T.crossingAt T where
  cross := ⟨fun x => x.1, fun c => ⟨c, (0 : Fin 1)⟩,
    fun ⟨c, i⟩ => congrArg (Sigma.mk c) (Subsingleton.elim (α := Fin 1) _ _), fun _ => rfl⟩
  outer c := c
  inner y := T.crossingStrand y.1 y.2
  outerRegion a := a
  innerRegion y := T.crossingRegion y.1 y.2
  oddOver_cross _ := rfl
  start_cross _ _ := rfl
  isGlued := by
    refine ⟨fun _ => rfl, fun c => Or.inl ⟨c, rfl⟩, fun {S} f' g' h =>
      ⟨f', fun _ => rfl, fun ⟨i, y⟩ => ?_⟩⟩
    obtain ⟨p, rfl⟩ := T.exists_thru_crossingAt i y
    exact h ⟨i, p⟩
  outer_end _ := rfl
  inner_dart i c p := rfl
  isGlued_region := by
    refine ⟨fun x => (T.crossingRegion_rim x.1 x.2).symm, fun a => Or.inl ⟨a, rfl⟩,
      fun {S} f' g' h => ⟨f', fun _ => rfl, fun ⟨i, (q : Fin 4)⟩ => ?_⟩⟩
    refine (h ⟨i, some (q + 1 : Fin 4)⟩).trans (congrArg (fun r => g' ⟨i, r⟩) ?_)
    show (T.crossingAt i).region (Sum.inl ((finRotate 4).symm (q + 1 : Fin 4))) = q
    rw [(T.crossingAt_region i _).1, ← finRotate_apply, Equiv.symm_apply_apply]
  base_none := rfl
  rightLeft_outer c := rfl
  rightLeft_inner i y := by
    obtain ⟨p, rfl⟩ := T.exists_thru_crossingAt i y
    refine (T.rightLeft_thru (Sum.inr ⟨i, p⟩)).trans ?_
    refine Eq.trans ?_ (congrArg (Prod.map (T.crossingRegion i) (T.crossingRegion i))
      (T.crossingAt_rightLeft i p)).symm
    have h : T.crossingRegion i (p - 1) = T.region (Sum.inr ⟨i, p⟩) :=
      congrArg (fun q : Fin 4 => T.region (Sum.inr ⟨i, q⟩)) (sub_add_cancel p 1)
    rw [T.region_pair_dart]
    split
    · exact Prod.ext h.symm rfl
    · exact Prod.ext rfl h.symm

end OrientedTangleDiagram

end BarNatan

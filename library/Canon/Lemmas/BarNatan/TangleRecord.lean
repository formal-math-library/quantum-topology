/-
Tangle diagrams without directions: records of one diagram, composite diagrams and examples.
-/
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.CrossedStrands
import Canon.Lemmas.BarNatan.StrandPair
import Canon.Lemmas.BarNatan.TangleActUnoriented

/-!
# Records of tangle diagrams without directions, and what tells diagrams and tangles apart

A tangle diagram in a based disk is given by a record, `BarNatan.TangleDiagram k`, which the
diagram determines up to the numbering of its crossings, of the darts at each crossing, of its
closed curves and of its regions; two records of one diagram are related by
`BarNatan.TangleDiagram.Iso`.  This file has what is needed to tell diagrams and tangles apart:
how the crossings and the strands of a diagram placed into a hole of a planar arc diagram
(`BarNatan.PlanarArcCode.IsPlacement`) enter the crossings and the strands of the result, and a few
diagrams.

## Main definitions

* `BarNatan.TangleDiagram.IsOverAt`: the strand that starts at an end passes over at the first
  crossing that it meets.
* `BarNatan.TangleDiagram.parallelTurned`, `BarNatan.TangleDiagram.strandRenumbered`,
  `BarNatan.TangleDiagram.empty`, `BarNatan.TangleDiagram.circlePair`: two strands that cross once,
  the second pairing of four ends, a second record of the strand, the empty diagram, and two closed
  curves, nested or side by side.
* `BarNatan.PlanarArcCode.joinHoles`: the disk with two holes on one strand.
* `BarNatan.OrientedTangleDiagram.hopf`, `BarNatan.OrientedTangleDiagram.hopfRev`: the Hopf link
  and the Hopf link with one closed curve reversed.

## Main results

* `BarNatan.TangleDiagram.iso_equivalence`: being records of one diagram is an equivalence
  relation.
* `BarNatan.TangleDiagram.Iso.isOverAt_iff`: the ends at which a strand first passes over are the
  same for two records of one diagram.
* `BarNatan.PlanarArcCode.IsPlacement.numCrossings_add`: when the diagram in one hole changes, the
  number of crossings of the result changes as that of the diagram in the hole.
* `BarNatan.PlanarArcCode.IsPlacement.strandPair_congr`,
  `BarNatan.PlanarArcCode.IsPlacement.numClosed_congr`:
  the ends joined by the strands of the result, and the number of its closed strands, depend
  only on the strands of the diagrams in the holes.
-/

namespace BarNatan

namespace TangleDiagram

variable {k : ℕ}

/-- Being records of one tangle diagram is an equivalence relation. -/
theorem iso_equivalence : Equivalence (Iso (k := k)) :=
  ⟨Iso.refl, Iso.symm, Iso.trans⟩

/-- Two records of one tangle diagram have the same crossings, arcs and over strands. -/
theorem Iso.codeIso {T T' : TangleDiagram k} (h : T.Iso T') : T.CodeIso T' := by
  obtain ⟨e, r, eL, -, h1, h2, -⟩ := h
  exact ⟨by simpa using Fintype.card_congr eL, e, r, h1, h2⟩

/-- Whether the strand from an end passes over at its first crossing can be computed. -/
instance (T : TangleDiagram k) (q : Fin k) : Decidable (T.IsOverAt q) := by
  unfold IsOverAt
  infer_instance

/-- Whether the strand from an end first passes over is the same in a second record of the
diagram. -/
theorem Iso.isOverAt {T T' : TangleDiagram k} (h : T.Iso T') {q : Fin k}
    (hq : T.IsOverAt q) : T'.IsOverAt q := by
  obtain ⟨e, r, -, -, hpair, hodd, -⟩ := h
  obtain ⟨c, p, hcp, ho⟩ := hq
  refine ⟨e c, p + r c, ?_, ?_⟩
  · have h1 := hpair (Sum.inl q)
    rw [hcp] at h1
    exact h1
  · rw [hodd, ho]
    have key : ∀ p ρ : Fin 4, (decide (p = 1 ∨ p = 3) != decide (ρ = 1 ∨ ρ = 3)) =
        decide (p + ρ = 1 ∨ p + ρ = 3) := by decide
    exact key _ _

/-- The ends at which a strand first passes over are the same for two records of one
diagram. -/
theorem Iso.isOverAt_iff {T T' : TangleDiagram k} (h : T.Iso T') (q : Fin k) :
    T.IsOverAt q ↔ T'.IsOverAt q :=
  ⟨h.isOverAt, h.symm.isOverAt⟩

/-- The strand from the end `1` of `crossing o` passes over iff `o`, and the strand from the end
`0` iff not `o`. -/
theorem crossing_isOverAt (o : Bool) :
    ((crossing o).IsOverAt 1 ↔ o = true) ∧ ((crossing o).IsOverAt 0 ↔ o = false) := by
  have h1 : ∀ q : Fin 4, (crossing o).arcs.pair (Sum.inl q) =
      (Sum.inr ⟨(0 : Fin 1), q⟩ : ArcEnd (Fin 1) (fun _ => 4) 4) := by
    change ∀ q : Fin 4, (tableArcs 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) (by decide)).pair
      (Sum.inl q) = (Sum.inr ⟨(0 : Fin 1), q⟩ : ArcEnd (Fin 1) (fun _ => 4) 4)
    decide
  constructor
  · constructor
    · rintro ⟨c, p, hcp, ho⟩
      rw [h1] at hcp
      obtain rfl : (1 : Fin 4) = p := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hcp)).2
      have ho' : o = decide ((1 : Fin 4) = 1 ∨ (1 : Fin 4) = 3) := ho
      simpa using ho'
    · rintro rfl
      exact ⟨(0 : Fin 1), 1, h1 1, rfl⟩
  · constructor
    · rintro ⟨c, p, hcp, ho⟩
      rw [h1] at hcp
      obtain rfl : (0 : Fin 4) = p := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hcp)).2
      have ho' : o = decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) := ho
      simpa using ho'
    · rintro rfl
      exact ⟨(0 : Fin 1), 0, h1 0, rfl⟩

/-- The crossing and the crossing with the other strand on top are not records of one
diagram. -/
theorem not_iso_crossing : ¬ (crossing true).Iso (crossing false) := fun h => by
  have h1 := (h.isOverAt_iff 1).1 ((crossing_isOverAt true).1.2 rfl)
  exact absurd ((crossing_isOverAt false).1.1 h1) (by decide)

/-- The strand across a disk with two ends, with its two regions numbered the other way round:
another record of the diagram `strand`. -/
def strandRenumbered : TangleDiagram 2 := ofTable 2 0 ![1, 0] Fin.elim0 2 ![1, 0] 0

/-- The record `strandRenumbered` is a second record of the strand, different from the first. -/
theorem iso_strandRenumbered :
    strandRenumbered ≠ strand ∧ strand.Iso strandRenumbered := by
  refine ⟨fun h => ?_, Equiv.refl _, Fin.elim0, Equiv.refl _,
    (Equiv.swap 0 1 : Equiv.Perm (Fin 2)), ?_, fun c => c.elim0, ?_, ?_, fun l => l.elim0⟩
  · exact absurd (congrArg (fun T : TangleDiagram 2 => (T.base none).val) h) (by decide)
  · change ∀ x : ArcEnd (Fin 0) (fun _ => 4) 2, _
    decide
  · change ∀ x : ArcEnd (Fin 0) (fun _ => 4) 2, _
    decide
  · decide

/-- Two strands across a disk with four ends that do not cross, one joining the ends `0` and `1`
and the other the ends `2` and `3`: the picture `parallel` turned by a quarter turn.  The region
`1` lies between the strands, where the base point is. -/
def parallelTurned : TangleDiagram 4 := ofTable 4 0 ![1, 0, 3, 2] Fin.elim0 3 ![0, 1, 2, 1] 1

/-- The diagram without ends, crossings and closed curves. -/
def empty : TangleDiagram 0 := ofTable 0 0 ![] Fin.elim0 1 ![] 0

/-- Two closed curves without crossings in a disk without ends: one inside the other if `nested`,
and side by side otherwise.  The region `0` is at the base point of the disk; the first curve
separates it from the region `1`, and the second curve separates the region `2` from the
region `1` if `nested`, and from the region `0` otherwise. -/
def circlePair (nested : Bool) : TangleDiagram 0 where
  numCrossings := 0
  arcs := { pair := id, pair_pair := fun _ => rfl, pair_ne := by decide, loops := 2 }
  oddOver := Fin.elim0
  regions := 3
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := ![s(0, 1), if nested then s(1, 2) else s(0, 2)]
  isRegions := by
    unfold ArcDiagram.IsRegions
    cases nested <;> decide +kernel

/-- The ends joined by the strands and the numbers of closed strands of the pictures: the two
pairings of four ends without crossings, two strands that cross once, the two closed curves of
the Hopf link and the empty diagram. -/
theorem strandPair_values :
    parallel.strandPair = ![3, 2, 1, 0] ∧ parallel.numClosed = 0 ∧
    parallelTurned.strandPair = ![1, 0, 3, 2] ∧ parallelTurned.numClosed = 0 ∧
    (∀ o, (crossing o).strandPair = ![2, 3, 0, 1]) ∧
    empty.numClosed = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end TangleDiagram

namespace PlanarArcCode

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}

/-- When the diagram in one hole of a planar arc diagram is replaced by another and the diagrams
in the other holes are kept, the number of crossings of the result changes as the number of
crossings of the diagram in that hole does. -/
theorem IsPlacement.numCrossings_add {D : PlanarArcCode (Fin d) ks k}
    {T T' : ∀ i, TangleDiagram (ks i)}
    {i : Fin d} {U U' : TangleDiagram k} (h : D.IsPlacement T U) (h' : D.IsPlacement T' U')
    (hj : ∀ j, j ≠ i → T j = T' j) :
    U.numCrossings + (T' i).numCrossings = U'.numCrossings + (T i).numCrossings := by
  rw [h.numCrossings_eq, h'.numCrossings_eq]
  have h1 := Finset.add_sum_erase Finset.univ (fun j => (T j).numCrossings) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (fun j => (T' j).numCrossings) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, (T j).numCrossings =
      ∑ j ∈ Finset.univ.erase i, (T' j).numCrossings :=
    Finset.sum_congr rfl fun j hj' => by rw [hj j (Finset.ne_of_mem_erase hj')]
  omega

/-- The diagram in a hole has at most as many crossings as the result. -/
theorem IsPlacement.numCrossings_le {D : PlanarArcCode (Fin d) ks k} {T : ∀ i, TangleDiagram (ks i)}
    {U : TangleDiagram k} (h : D.IsPlacement T U) (i : Fin d) :
    (T i).numCrossings ≤ U.numCrossings := by
  rw [h.numCrossings_eq]
  exact Finset.single_le_sum (f := fun j => (T j).numCrossings) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- The ends joined by the strands of a result of placing tangle diagrams into the holes of a
planar arc diagram depend only on the ends joined by the strands of the diagrams placed. -/
theorem IsPlacement.strandPair_congr {D : PlanarArcCode (Fin d) ks k}
    {T T' : ∀ i, TangleDiagram (ks i)} {U U' : TangleDiagram k} (h : D.IsPlacement T U)
    (h' : D.IsPlacement T' U') (hs : ∀ i p, (T i).strandPair p = (T' i).strandPair p) :
    U.strandPair = U'.strandPair :=
  (funext h.codeIso.strandPair_eq).trans
    ((funext (D.toArcDiagram.strandPair_act_congr D.isRegions.1 T T' hs)).trans
      (funext h'.codeIso.strandPair_eq).symm)

/-- The number of closed strands of a result of placing tangle diagrams into the holes of a
planar arc diagram depends only on the strands of the diagrams placed. -/
theorem IsPlacement.numClosed_congr {D : PlanarArcCode (Fin d) ks k}
    {T T' : ∀ i, TangleDiagram (ks i)} {U U' : TangleDiagram k} (h : D.IsPlacement T U)
    (h' : D.IsPlacement T' U') (hs : ∀ i p, (T i).strandPair p = (T' i).strandPair p)
    (hl : ∀ i, (T i).numClosed = (T' i).numClosed) : U.numClosed = U'.numClosed :=
  h.codeIso.numClosed_eq.trans
    ((D.toArcDiagram.numClosed_act_congr D.isRegions.1 T T' hs hl).trans
      h'.codeIso.numClosed_eq.symm)

/-- The wiring diagram with two ends and two holes, each with two marked points, through which
one strand runs: the end `0` is joined to the marked point `0` of the hole `0`, the marked point
`1` of the hole `0` to the marked point `0` of the hole `1`, and the marked point `1` of the hole
`1` to the end `1`. -/
def joinArcs : ArcDiagram (Fin 2) (fun _ => 2) 2 where
  pair := fun x => match x with
    | Sum.inl 0 => Sum.inr ⟨0, 0⟩
    | Sum.inl 1 => Sum.inr ⟨1, 1⟩
    | Sum.inr ⟨0, 0⟩ => Sum.inl 0
    | Sum.inr ⟨0, 1⟩ => Sum.inr ⟨1, 0⟩
    | Sum.inr ⟨1, 0⟩ => Sum.inr ⟨0, 1⟩
    | Sum.inr ⟨1, 1⟩ => Sum.inl 1
  loops := 0

/-- The disk with two holes on one strand, which runs from the end `0` through the hole `0` and
then through the hole `1` to the end `1`; the base points of the two holes lie on the side of
the base point of the disk. -/
def joinHoles : PlanarArcCode (Fin 2) (fun _ => 2) 2 :=
  .mk joinArcs 2 (fun x => Sum.elim (fun q => q) (fun y => Fin.rev y.2) x) (fun _ => 1) Fin.elim0

end PlanarArcCode

namespace OrientedTangleDiagram

variable {s : List Bool}

/-- Two records of one oriented tangle diagram have the same number of crossings and the same
number of negative crossings. -/
theorem Iso.numNegative_eq {U U' : OrientedTangleDiagram s} (h : U.Iso U') :
    U.numCrossings = U'.numCrossings ∧ U.numNegative = U'.numNegative :=
  ⟨h.toTangleDiagram.numCrossings_eq, h.codeIso.numNegative_eq⟩

/-- Two closed curves that cross twice, each passing over the other once: the first curve runs
through the darts `0` and `2` of both crossings, the second through the darts `1` and `3`. -/
def hopfCode : TangleDiagram 0 :=
  TangleDiagram.ofTable 0 2 ![6, 5, 4, 7, 2, 1, 0, 3] ![false, true] 4 ![0, 1, 2, 3, 3, 2, 1, 0] 0

/-- The Hopf link: the two closed curves of `hopfCode`, directed so that both crossings are
positive. -/
def hopf : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, false, true, true], ![false, true, true, false]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The Hopf link with its second closed curve reversed: both crossings are negative. -/
def hopfRev : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, true, true, false], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The Hopf link and the Hopf link with one closed curve reversed have the same diagram without
directions and are not records of one oriented diagram: the signs of the crossings differ. -/
theorem hopf_not_iso : hopf.toTangleDiagram = hopfRev.toTangleDiagram ∧ ¬ hopf.Iso hopfRev :=
  ⟨rfl, fun h => absurd h.numNegative_eq.2 (by decide)⟩

end OrientedTangleDiagram

end BarNatan

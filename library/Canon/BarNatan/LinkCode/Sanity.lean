/-
Tests of the link diagram drawn by an oriented tangle diagram without ends.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.Movie
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents

/-!
# Tests of the code of a link diagram among tangle diagrams

The trefoils, the Hopf link and the unlinks, given as oriented tangle diagrams without ends, are
read as codes of link diagrams: their components, planarity, writhe, arcs and directions are the
expected ones, and the sign of every crossing is the same in both languages.
-/

namespace BarNatan.LinkCodeSanity

open TangleDiagram OrientedTangleDiagram

/-- The code of the trefoil: three crossings in a row, with the same strand on top at each. -/
def trefoilCode (b : Bool) : TangleDiagram 0 :=
  ofTable 0 3 ![7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4] (fun _ => b) 5
    ![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] 0

/-- The trefoil, directed along its two strands: left-handed if `b`, right-handed otherwise. -/
def trefoil (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := trefoilCode b
  start := Sum.elim (fun q => q.elim0) (fun y => ![true, true, false, false] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The arcs of the trefoil, with a closed curve without crossings. -/
def trefoilCircleArcs : ArcDiagram (Fin 3) (fun _ => 4) 0 where
  pair := (trefoilCode true).arcs.pair
  pair_pair := (trefoilCode true).arcs.pair_pair
  pair_ne := (trefoilCode true).arcs.pair_ne
  loops := 1

/-- The code of the trefoil with a closed curve without crossings beside it. -/
def trefoilCircleCode (b : Bool) : TangleDiagram 0 where
  numCrossings := 3
  arcs := trefoilCircleArcs
  oddOver := fun _ => b
  regions := 6
  region := fun x => (![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] : Fin 12 → Fin 6) (pointEquiv 0 3 x)
  base := tableBase 0 3 ![0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] 0
  sides := fun _ => s(0, 5)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel

/-- The trefoil and a closed curve beside it, run through counterclockwise. -/
def trefoilCircle (b : Bool) : OrientedTangleDiagram [] where
  toTangleDiagram := trefoilCircleCode b
  start := (trefoil true).start
  start_pair := (trefoil true).start_pair
  start_opp := (trefoil true).start_opp
  start_outer := (trefoil true).start_outer
  left := fun _ => (5 : Fin 6)
  left_mem := fun _ => Sym2.mem_mk_right _ _

/-- The code of two closed curves that cross twice. -/
def hopfCode : TangleDiagram 0 :=
  ofTable 0 2 ![6, 5, 4, 7, 2, 1, 0, 3] ![false, true] 4 ![0, 1, 2, 3, 3, 2, 1, 0] 0

/-- The two closed curves, directed so that both crossings are positive. -/
def hopf : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, false, true, true], ![false, true, true, false]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The same two closed curves with the second one reversed: both crossings are negative. -/
def hopfRev : OrientedTangleDiagram [] where
  toTangleDiagram := hopfCode
  start := Sum.elim (fun q => q.elim0)
    (fun y => ![![false, true, true, false], ![false, false, true, true]] y.1 y.2)
  start_pair := by decide
  start_opp := by decide
  start_outer := by decide
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The diagram made of `n` closed curves without crossings, none of them inside another, all
run through counterclockwise. -/
def unlink (n : ℕ) : OrientedTangleDiagram [] :=
  OrientedTangleDiagram.circles n fun _ => true

/-- The sign of a crossing of an oriented tangle diagram without ends is the local writhe of the
same crossing in its link diagram. -/
theorem sign_toCode (T : OrientedTangleDiagram []) (c : Fin T.numCrossings) :
    (toCode T).1.sign (toCode T).2 c = T.sign c := by
  unfold Diagram.PD.sign OrientedTangleDiagram.sign
  have h : (toCode T).1.oddOver c = T.oddOver c := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == T.oddOver c) = T.oddOver c
    cases T.oddOver c <;> rfl
  rw [h]
  rfl

/-- The writhe of the link diagram of an oriented tangle diagram without ends is the number of
its positive crossings minus the number of its negative crossings. -/
theorem writhe_toCode (T : OrientedTangleDiagram []) :
    (toCode T).1.writhe (toCode T).2 = (T.numPositive : ℤ) - T.numNegative := by
  have h : ∑ c, T.sign c = (T.numPositive : ℤ) - T.numNegative := by
    unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
    have h1 : ∀ c, T.sign c = (if T.sign c = 1 then (1 : ℤ) else 0) -
        (if T.sign c = -1 then (1 : ℤ) else 0) := by
      intro c
      unfold OrientedTangleDiagram.sign
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib]
    simp [Finset.sum_boole]
  rw [← h]
  exact Finset.sum_congr rfl fun c _ => sign_toCode T c

/-- The trefoil as a link diagram: three crossings, planar, one component; its writhe is `-3`
for the left-handed and `3` for the right-handed trefoil. -/
theorem toCode_trefoil : (∀ b, (toCode (trefoil b)).1.numCrossings = 3) ∧
    (∀ b, (toCode (trefoil b)).1.IsPlanar) ∧
    (∀ b, (toCode (trefoil b)).1.numComponentsB = 1) ∧
    (toCode (trefoil true)).1.writhe (toCode (trefoil true)).2 = -3 ∧
    (toCode (trefoil false)).1.writhe (toCode (trefoil false)).2 = 3 := by
  decide +kernel

/-- The arcs and the directions of the trefoil as a link diagram: the arc that leaves the first
crossing at its dart `0` arrives at the dart `3` of the second crossing, the arc at the dart `2`
of the last crossing arrives at the dart `1` of the second; the strands leave every crossing at
its darts `0` and `1` and arrive at its darts `2` and `3`. -/
theorem toCode_trefoil_arcs :
    (∀ b, (toCode (trefoil b)).1.edge ((0 : Fin 3), 0) = ((1 : Fin 3), (3 : ZMod 4))) ∧
    (∀ b, (toCode (trefoil b)).1.edge ((2 : Fin 3), 2) = ((1 : Fin 3), (1 : ZMod 4))) ∧
    (∀ (b : Bool) (c : Fin 3), (toCode (trefoil b)).2.out (c, 0) = true ∧
      (toCode (trefoil b)).2.out (c, 1) = true ∧ (toCode (trefoil b)).2.out (c, 2) = false ∧
      (toCode (trefoil b)).2.out (c, 3) = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> rfl
  · intro b
    cases b <;> rfl
  · decide +kernel

/-- The over strand is kept: in the left-handed trefoil the strand through the darts `1` and
`3` is on top at every crossing, in the right-handed one the strand through `0` and `2`. -/
theorem toCode_trefoil_isOver :
    (∀ c : Fin 3, (toCode (trefoil true)).1.isOver (c, 1) = true) ∧
    (∀ c : Fin 3, (toCode (trefoil false)).1.isOver (c, 0) = true) := by
  decide +kernel

/-- The two closed curves that cross twice as a link diagram: planar, two components, writhe
`2`; with one curve reversed the writhe is `-2`. -/
theorem toCode_hopf : (toCode hopf).1.IsPlanar ∧ (toCode hopf).1.numComponentsB = 2 ∧
    (toCode hopf).1.writhe (toCode hopf).2 = 2 ∧
    (toCode hopfRev).1.writhe (toCode hopfRev).2 = -2 := by
  decide +kernel

/-- The `n` closed curves without crossings as a link diagram: no crossing, `n` loops and `n`
components. -/
theorem toCode_unlink (n : ℕ) : (toCode (unlink n)).1.numCrossings = 0 ∧
    (toCode (unlink n)).1.loops = n ∧ (toCode (unlink n)).1.numComponentsB = n := by
  refine ⟨rfl, rfl, ?_⟩
  unfold Diagram.PD.numComponentsB
  have h : Diagram.numCycles
      ((toCode (unlink n)).1.oppPerm * (toCode (unlink n)).1.edgePerm) = 0 := by
    unfold Diagram.numCycles
    have hq : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid
        ((toCode (unlink n)).1.oppPerm * (toCode (unlink n)).1.edgePerm))) :=
      ⟨fun q => Quotient.inductionOn q fun d => d.1.elim0⟩
    exact @Fintype.card_eq_zero _ (_) hq
  rw [h]
  change 0 / 2 + n = n
  simp

/-- A closed curve beside the trefoil is kept as a loop: with it the link diagram has three
crossings and two components. -/
theorem toCode_trefoilCircle : ∀ b, (toCode (trefoilCircle b)).1.numCrossings = 3 ∧
    (toCode (trefoilCircle b)).1.loops = 1 ∧ (toCode (trefoilCircle b)).1.numComponentsB = 2 := by
  decide +kernel

/-- The closed curves without crossings all get the direction `false`. -/
theorem toCode_loopDir (T : OrientedTangleDiagram []) (j : Fin (toCode T).1.loops) :
    (toCode T).2.loopDir j = false :=
  rfl

/-- The code of a link diagram has no regions, so it does not tell the two directions of a closed
curve without crossings apart: circles run through counterclockwise and circles run through
clockwise have the same oriented code. -/
theorem toCode_circles (n : ℕ) (ccw ccw' : Fin n → Bool) :
    toCode (OrientedTangleDiagram.circles n ccw) =
      toCode (OrientedTangleDiagram.circles n ccw') :=
  rfl

open scoped Manifold in
/-- The choice of the direction bit `false` is harmless: an orientation of the code with the
same directions at the darts makes the code a diagram of the same links of `ℝ³` as the
orientation of `toCode`, whatever direction bits it gives to the closed curves without
crossings. -/
theorem isDiagramOf_toCode_iff (T : OrientedTangleDiagram []) (o : (toCode T).1.Orientation)
    (h : o.out = (toCode T).2.out) {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    (toCode T).1.IsDiagramOf o L ↔ (toCode T).1.IsDiagramOf (toCode T).2 L := by
  simp only [Diagram.PD.IsDiagramOf, Diagram.PD.Presents, Diagram.PD.IsMarking, h]

open scoped Manifold in
/-- The reason: if the oriented code of a tangle diagram without ends is the code of a plane
diagram `D` of a link `L`, then `L` with any of its components that pass through no crossing of
`D` reversed is isotopic to `L`, and the oriented code is a diagram of that link as well. -/
theorem isDiagramOf_toCode_reorient (T : OrientedTangleDiagram []) {k : ℕ}
    (D : Diagram.PlaneDiagram k)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : (toCode T).1.Presents (toCode T).2 D) (hD : D.IsDiagramOf L) (ε : Fin k → Bool)
    (hε : ∀ i, ε i = true → ∀ t, D i t ∉ D.crossings) :
    (L.reorient ε).IsotopicB L ∧ (toCode T).1.IsDiagramOf (toCode T).2 (L.reorient ε) :=
  ⟨hD.reorient_isotopic_of_loops ε hε,
    D, h, hD.of_isotopic (hD.reorient_isotopic_of_loops ε hε).symm⟩

/-- The closed curve without crossings: its oriented code is a diagram of the unknot and of the
unknot run backwards, which are isotopic, and so is its code with the other direction bit. -/
theorem toCode_unlink_one_isDiagramOf (o : (toCode (unlink 1)).1.Orientation) :
    (toCode (unlink 1)).1.IsDiagramOf (toCode (unlink 1)).2 Knot.unknot ∧
      (toCode (unlink 1)).1.IsDiagramOf o Knot.unknot ∧
      (toCode (unlink 1)).1.IsDiagramOf o Knot.unknot.reverse ∧
      Knot.unknot.IsotopicB Knot.unknot.reverse := by
  have hp : ∀ o' : (toCode (unlink 1)).1.Orientation,
      (toCode (unlink 1)).1.Presents o' Diagram.Example.roundPlane := by
    intro o'
    refine ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun c => c.elim0,
      fun c => c.elim0, fun c => c.elim0, ?_, fun d => d.1.elim0, ?_⟩
    · rw [Diagram.Example.roundPlane_crossings]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show 1 = Nat.card {i : Fin 1 // ∀ t, Diagram.Example.roundPlane i t ∉
        Diagram.Example.roundPlane.crossings}
      rw [Diagram.Example.roundPlane_crossings]
      simp
  have h := fun o' => (hp o').isDiagramOf Diagram.Example.roundPlane_isProjectionOf_unknot
  exact ⟨h _, h o, (h o).of_isotopic Knot.unknot_isotopic_reverse,
    Knot.unknot_isotopic_reverse⟩

/-- The number of circles of a state is the same in both languages for the trefoil: the link
diagram in the all-zero state and in the state with one crossing smoothed the other way. -/
theorem numCircles_toCode_trefoil :
    (∀ b, (toCode (trefoil b)).1.numCircles (fun _ => false) +
      (toCode (trefoil b)).1.numCircles (fun _ => true) = 5) := by
  decide +kernel

end BarNatan.LinkCodeSanity

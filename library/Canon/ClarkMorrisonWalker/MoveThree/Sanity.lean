/-
Tests of the chain maps of the third Reidemeister move.
-/
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.ClarkMorrisonWalker.StepSurface.Sanity
import Canon.Lemmas.BarNatan.ReidemeisterThreeReduction
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveDiscs
import Canon.Lemmas.ClarkMorrisonWalker.ThirdMoveNonzero
import Canon.Lemmas.ClarkMorrisonWalker.ThirdMoveSimplification
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CyclicMoveEquivalence
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.FaithfulSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.IdentityCylinder
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MoveSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SaddleCount
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveUnique

/-!
# Tests of the third move

* The apex is the crossing that the lowest strand does not meet, and the sliding pairs states of
  one homological height that show the same picture, with the arcs at the six ends the same.
* On the two sides each strand meets the others in opposite orders, over or under by the heights,
  and the source's table of the eight variations is computed for all heights and directions.
* A state is extreme exactly if it is the lowest or the highest of its layer, and the differentials
  lead out of the layer that comes first.  In the parallel layers the straight state alone appears
  on both sides.
* The initial tangle, the order of its crossings and the coefficients at the ends of the layers
  are those of the source.
* The normal state is an end of a disoriented layer, and the oriented state of an oriented one;
  the coefficient there does not depend on the numbers of the crossings, and is `1` or `ω ^ 2`.
* The sides of the move are the triangles, and the crossings have the signs of the directions.
* The lowest coefficient `κ` is `-1` or `ω ^ 2` by the variation, for every unit `ω`.
* Products consist of annuli; a tube between two circles of one end does not, nor do an annulus with
  a handle and a sphere, though the Euler characteristic is zero.  The disc on a circle is a disc on
  a circle, also with a closed seam in it; the tube, the sphere and products are none.  With a
  handle an annulus is no annulus any more and a disc no disc, though the boundary is the same.
* From a state to itself the identity is the cylinder with minimal seams.  The cylinder is an
  isomorphism and consists of annuli, each from a circle to its copy.
* States that differ outside the hole, states that differ at one crossing, as for a saddle, and
  states with a circle in the hole have no cylinder, so not even zero is a multiple of one.
* States that differ outside the hole have no surface with a disc either, even where a circle is
  born in the hole.
* In every third move, whatever is outside, there is exactly one cylinder from a state without a
  circle in the hole to the one with the same picture.
* A disc that is born on a circle is a surface with a disc, and each such surface from nothing to a
  circle is killed by the disc that closes the circle.  In every third move one leads from the
  straight state to the state with the circle, and each has a state with a circle in the hole at one
  end.
* For a braid-like move the seams from the apex to the corner of the sliding strand stay on the
  strands, and vertical seams at the apex leave them.  A seam ends at a mark that is present.
* The maps of a move are one homotopy class, for every ring, and homotopy equivalences.  It is the
  class of the source's composite, which simplifies one side and unsimplifies to the other.  Between
  states that differ outside the hole zero is the only entry.
* With the middle strand turned against the others, closed up by three nested arcs, the entries are
  listed at all 64 pairs of states, and the move has a map wherever `ω ^ 2 = -1`.  With three
  strands in one direction, closed up by three arcs, no null-homotopic map is one of the move.
-/

namespace ClarkMorrisonWalker.MoveThreeSanity

open BarNatan CategoryTheory Sum
open BarNatan.OrientedTangleDiagram (triangle triangle')

open Triangle
open FurtherNotions.ClarkMorrisonWalker (ConsistsOfAnnuli)

variable (h : Equiv.Perm (Fin 3)) (a b c : Bool)

/-- The number of crossings with their `1`-smoothing. -/
def ones (v : Fin 3 → Bool) : ℕ := (Finset.univ.filter fun k => v k = true).card

/-- Both strands of the apex are above the lowest one. -/
theorem apex_above :
    0 < h ((![0, 0, 1] : Fin 3 → Fin 3) (apex h)) ∧
      0 < h ((![1, 2, 2] : Fin 3 → Fin 3) (apex h)) := by
  revert h; unfold apex; decide +kernel

/-- Half of the states lie in the orthogonal layer. -/
theorem orthogonal_states :
    Fintype.card {v // IsOrthogonal h v} * 2 = 2 ^ (triangle h a b c).numCrossings := by
  revert h a b c; decide +kernel

/-- **A state is extreme exactly if it is the lowest or the highest of its layer.** -/
theorem isExtreme_iff (v : Fin 3 → Bool) :
    IsExtreme h v ↔ (∀ w : Fin 3 → Bool, w (apex h) = v (apex h) → ones v ≤ ones w) ∨
      ∀ w : Fin 3 → Bool, w (apex h) = v (apex h) → ones w ≤ ones v := by
  revert h v; unfold IsExtreme ones; decide +kernel

set_option maxRecDepth 100000 in
/-- A state of the retract and the state to which it slides show the same arcs at the six ends. -/
theorem slide_picture (v : Fin 3 → Bool) (hv : IsRetractState h v) :
    ((triangle h a b c).smoothing v).pair =
      ((triangle' h a b c).smoothing (slideState h v)).pair := by
  have key : ∀ h (v : Fin 3 → Bool), IsRetractState h v →
      ((TangleDiagram.triangle h).smoothing v).pair =
        ((TangleDiagram.triangle' h).smoothing (slideState h v)).pair := by
    unfold IsRetractState IsOrthogonal slideState straightState apex
    decide +kernel
  exact key h v hv

/-- The slide keeps the homological height. -/
theorem height_eq (v : Fin 3 → Bool) : ones (slideState h v) = ones v := by
  revert h v
  unfold slideState ones
  decide +kernel

/-- The normal state lies in the isotopy layer; in a disoriented layer the sliding crossings are
both at one end there, in an oriented layer no crossing is resolved against the strands. -/
theorem normal_state :
    IsOrthogonal h (normalState h a b c) ∧
      if IsDisorientedLayer h a b c then
        ∀ k, k ≠ apex h → normalState h a b c k ≠ normalState h a b c (apex h)
      else ∀ k, normalState h a b c k ≠ decide ((triangle h a b c).sign k = 1) := by
  revert h a b c
  decide +kernel

/-- The coefficient is one for three strands in the same direction with rising heights, and
`ω ^ 2` when the third strand is turned round, and for the first two with exchanged heights. -/
theorem coefficient_values {R : Type} [CommRing R] (ω : Rˣ) :
    normalCoefficient 1 true true true ω = 1 ∧
      normalCoefficient 1 true true false ω = (ω : R) ^ 2 ∧
      normalCoefficient (Equiv.swap 0 1) true true true ω = (ω : R) ^ 2 :=
  ⟨(normalCoefficient_eq ..).trans (if_neg (by decide +kernel)),
    (normalCoefficient_eq ..).trans (if_pos (by decide +kernel)),
    (normalCoefficient_eq ..).trans (if_pos (by decide +kernel))⟩

/-- With rising heights and the third strand turned round the apex is a positive crossing and its
layer disoriented: at `ω = i` the coefficient is `-1`, at `ω = 1` it is `1`. -/
theorem coefficient_gaussianI :
    normalCoefficient 1 true true false gaussianI = -1 ∧
      normalCoefficient 1 true true false (1 : ℤˣ) = 1 ∧
      (triangle 1 true true false).sign (apex 1) = 1 := by
  decide +kernel

/-- The two diagrams of the move differ by a third Reidemeister move. -/
theorem triangle_rMove :
    OrientedTangleDiagram.RMove (triangle h a b c)
      (triangle' h a b c) :=
  OrientedTangleDiagram.RMove.r3 h a b c

set_option synthInstance.maxSize 4000 in
/-- Both sides have three crossings, with the same signs: turning one strand round changes exactly
the signs at its two crossings, and exchanging all heights changes all signs. -/
theorem triangle_signs (k : Fin 3) :
    (triangle' h a b c).sign k = (triangle h a b c).sign k ∧
      (triangle h (!a) b c).sign k =
        (if k = 2 then 1 else -1) * (triangle h a b c).sign k ∧
      (triangle (Fin.revPerm * h) a b c).sign k = -(triangle h a b c).sign k := by
  have key : ∀ h a b c, (List.finRange 3).all (fun k : Fin 3 => decide (
      (OrientedTangleDiagram.triangle' h a b c).sign k =
          (OrientedTangleDiagram.triangle h a b c).sign k ∧
        (OrientedTangleDiagram.triangle h (!a) b c).sign k = (if k = 2 then 1 else -1) *
          (OrientedTangleDiagram.triangle h a b c).sign k ∧
        (OrientedTangleDiagram.triangle (Fin.revPerm * h) a b c).sign k =
          -(OrientedTangleDiagram.triangle h a b c).sign k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (key h a b c) k (List.mem_finRange k))

/-- On the way from its first end the first strand meets the third before the second, and after
the slide the second first. -/
theorem triangle_order :
    (∃ p, (triangle h a b c).arcs.pair (inl (0 : Fin 6)) = inr ⟨(1 : Fin 3), p⟩) ∧
      ∃ p, (triangle' h a b c).arcs.pair (inl (0 : Fin 6)) = inr ⟨(0 : Fin 3), p⟩ := by
  revert h a b c; decide +kernel

set_option synthInstance.maxSize 4000 in
/-- With the three strands in one direction a crossing is positive exactly if the strand with the
smaller number is the higher one there, before and after the slide. -/
theorem triangle_signs_braid (k : Fin 3) :
    (triangle h true true true).sign k =
        (if h ((![1, 2, 2] : Fin 3 → Fin 3) k) < h ((![0, 0, 1] : Fin 3 → Fin 3) k)
          then 1 else -1) ∧
      (triangle' h true true true).sign k =
        (if h ((![1, 2, 2] : Fin 3 → Fin 3) k) < h ((![0, 0, 1] : Fin 3 → Fin 3) k)
          then 1 else -1) := by
  have key : ∀ h : Equiv.Perm (Fin 3), (List.finRange 3).all (fun k : Fin 3 => decide (
      (OrientedTangleDiagram.triangle h true true true).sign k =
          (if h ((![1, 2, 2] : Fin 3 → Fin 3) k) < h ((![0, 0, 1] : Fin 3 → Fin 3) k)
            then 1 else -1) ∧
        (OrientedTangleDiagram.triangle' h true true true).sign k =
          (if h ((![1, 2, 2] : Fin 3 → Fin 3) k) < h ((![0, 0, 1] : Fin 3 → Fin 3) k)
            then 1 else -1))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (key h) k (List.mem_finRange k))

/-- On the way from their first ends each of the three strands meets the other two in opposite
orders on the two sides. -/
theorem triangle_orders :
    ((∃ p, (triangle h a b c).arcs.pair (inl (1 : Fin 6)) = inr ⟨(2 : Fin 3), p⟩) ∧
        ∃ p, (triangle h a b c).arcs.pair (inl (2 : Fin 6)) = inr ⟨(2 : Fin 3), p⟩) ∧
      (∃ p, (triangle' h a b c).arcs.pair (inl (1 : Fin 6)) = inr ⟨(0 : Fin 3), p⟩) ∧
        ∃ p, (triangle' h a b c).arcs.pair (inl (2 : Fin 6)) = inr ⟨(1 : Fin 3), p⟩ := by
  revert h a b c; decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The rows of the table of the variations with three strands in one direction, named by their
heights from the first strand to the third: the sign of the apex is `+` for `hml`, `hlm`, `lhm`,
the isotopies come first for `hml`, `lhm`, `mlh`, and their layer is disoriented for `hlm` and
`mlh`.  For the two with cyclic directions that layer is disoriented at every height, and the
isotopies come first exactly if the apex is negative. -/
theorem figure15_rows :
    let v : List ℕ := [(h 0).val, (h 1).val, (h 2).val]
    ((triangle h true true true).sign (apex h) = 1 ↔
        v ∈ [[2, 1, 0], [2, 0, 1], [0, 2, 1]]) ∧
      (triangleCircle (heights h) (apex h) = true ↔ v ∈ [[2, 1, 0], [0, 2, 1], [1, 0, 2]]) ∧
      (IsDisorientedLayer h true true true ↔ v ∈ [[2, 0, 1], [1, 0, 2]]) ∧
      IsDisorientedLayer h true false true ∧
      (triangleCircle (heights h) (apex h) = true ↔
        (triangle h true false true).sign (apex h) = -1) := by
  revert h; decide +kernel

/-- The crossings that a strand meets from a point on, each with the dart by which it comes in. -/
def passages {st : List Bool} (T : OrientedTangleDiagram st) :
    ℕ → ArcEnd (Fin T.numCrossings) (fun _ => 4) st.length → List (Fin T.numCrossings × Fin 4)
  | 0, _ => []
  | n + 1, x =>
    match T.arcs.pair x with
    | inl _ => []
    | inr ⟨k, p⟩ => (k, p) :: passages T n (inr ⟨k, p + 2⟩)

/-- The strand comes in over the other at the crossing. -/
def passesOver {st : List Bool} (T : OrientedTangleDiagram st)
    (x : Fin T.numCrossings × Fin 4) : Bool :=
  decide (x.2.val % 2 = 1) == T.oddOver x.1

/-- **The second tangle is the first after a third move**: on both sides each strand meets the other
two once each, in opposite orders on the two sides, and passes over a strand at their crossing
exactly if it is the higher one, on both sides. -/
theorem moveSide_strands (s : Bool) (i : Fin 3) :
    let met := passages (moveSide h a b c s).1 4 (inl (Fin.castAdd 3 i : Fin 6))
    met.length = 2 ∧ (met.map Prod.fst).Nodup ∧
      (met.map fun x => (x.1.val, passesOver _ x)) =
        ((passages (moveSide h a b c (!s)).1 4 (inl (Fin.castAdd 3 i : Fin 6))).map
          fun x => (x.1.val, passesOver _ x)).reverse ∧
      ∀ x ∈ met, ∀ j : Fin 3, x.1.val ≠ 2 - i.val ∧
        (j ≠ i → j.val + x.1.val ≠ 2 → (passesOver _ x = true ↔ h j < h i)) := by
  revert h a b c s i
  decide +kernel

/-- On both sides each strand has its direction and joins opposite ends. -/
theorem moveSide_ends (i : Fin 3) (s : Bool) :
    let T := (moveSide h a b c s).1
    T.start (inl (Fin.castAdd 3 i : Fin 6)) = ![a, b, c] i ∧
      ∀ x ∈ (passages T 4 (inl (Fin.castAdd 3 i : Fin 6))).getLast?,
        T.arcs.pair (inr ⟨x.1, x.2 + 2⟩) = inl (Fin.natAdd 3 i : Fin 6) := by
  revert h a b c s i
  decide +kernel

/-- The strand at an end is directed out of the disk there. -/
def isOutgoing (e : Fin 6) : Bool := ![!a, !b, !c, a, b, c] e

/-- The heights of the outgoing strands round the disk. -/
def outgoingHeights : List ℕ :=
  (((List.finRange 6).filter fun e => isOutgoing a b c e && isOutgoing a b c (e + 1) &&
    isOutgoing a b c (e + 2)).map fun e =>
      [e, e + 1, e + 2].map fun q : Fin 6 => (h (Fin.ofNat 3 q.val)).val).flatten

/-- **The table of the variations of the move**, for all heights and directions: the three
variations `hml`, `hlm`, `lhm`, named by the heights of the outgoing strands round the disk, have a
positive highest crossing, the orthogonal layer comes first for `hml`, `lhm`, `mlh` and is
disoriented for `hlm`, `mlh`; where the outgoing ends alternate it is disoriented and comes first
exactly if that crossing is negative. -/
theorem figure15 :
    let v := outgoingHeights h a b c
    let sign := (moveSide h a b c false).1.sign (apex h)
    (moveSide h a b c true).1.sign (apex h) = sign ∧
    if v = [] then
      IsDisorientedLayer h a b c ∧ (triangleCircle (heights h) (apex h) = true ↔ sign = -1)
    else v.length = 3 ∧ v.Nodup ∧ (sign = 1 ↔ v ∈ [[2, 1, 0], [2, 0, 1], [0, 2, 1]]) ∧
      (triangleCircle (heights h) (apex h) = true ↔ v ∈ [[2, 1, 0], [0, 2, 1], [1, 0, 2]]) ∧
      (IsDisorientedLayer h a b c ↔ v ∈ [[2, 0, 1], [1, 0, 2]]) := by
  revert h a b c
  decide +kernel

/-- The end at which the strand of a height leaves the disk. -/
def outgoingEnd (n : Fin 3) : Fin 6 :=
  if isOutgoing a b c (Fin.castAdd 3 (h.symm n)) then Fin.castAdd 3 (h.symm n)
  else Fin.natAdd 3 (h.symm n)

/-- The two variations with alternating ends are told apart by the sense in which low, middle and
high follow each other: it is clockwise exactly if the highest crossing is positive. -/
theorem starlike_turn :
    outgoingHeights h a b c = [] →
      ((moveSide h a b c false).1.sign (apex h) = 1 ↔
        outgoingEnd h a b c 1 = outgoingEnd h a b c 0 + 4) := by
  revert h a b c
  decide +kernel

/-- The eight variations of the move all occur: six orders of heights and two senses. -/
theorem variations_occur :
    (∀ g : Equiv.Perm (Fin 3),
      outgoingHeights g true true true = [(g 0).val, (g 1).val, (g 2).val] ∧
        outgoingHeights g true false true = []) ∧
      ∀ s : Bool, ∃ g : Equiv.Perm (Fin 3),
        (decide ((moveSide g true false true false).1.sign (apex g) = 1)) = s := by
  decide +kernel

/-- In the orthogonal layer each arc at the highest crossing joins a dart towards the lowest strand
to one away from it; in the parallel layer the two darts towards that strand are joined. -/
theorem orthogonal_iff (v : Fin 3 → Bool) :
    IsOrthogonal h v ↔ ∀ p : Fin 4, 
      ((moveSide h a b c false).1.arcs.pair (inr ⟨apex h, p⟩)).isRight →
      ((moveSide h a b c false).1.arcs.pair
        (inr ⟨apex h, (crossingSmoothing ((moveSide h a b c false).1.oddOver (apex h))
          (v (apex h))).pair p⟩)).isLeft := by
  revert h a b c v
  decide +kernel

/-- The normal state is fixed by the slide and resolves one crossing of the lowest strand at most
against the directions, exactly one in a disoriented layer: so exchanging the numbers of these
two crossings changes no sign of the tensor product there. -/
theorem normal_fixed :
    let w := normalState h a b c
    slideState h w = w ∧ (Finset.univ.filter fun k => k ≠ apex h ∧
        w k = decide ((triangle h a b c).sign k = 1)).card =
      if IsDisorientedLayer h a b c then 1 else 0 := by
  revert h a b c; decide +kernel

/-- **The differentials lead out of the layer that comes first**: a further `1`-smoothing does not
leave the orthogonal layer if it is last, and does not enter it if it is first. -/
theorem layer_order (v : Fin 3 → Bool) (k : Fin 3) :
    (¬IsOrthogonalFirst h → IsOrthogonal h v → IsOrthogonal h (Function.update v k true)) ∧
    (IsOrthogonalFirst h → IsOrthogonal h (Function.update v k true) → IsOrthogonal h v) := by
  revert h v k; unfold IsOrthogonalFirst; decide +kernel

/-- Both orders of the layers occur. -/
theorem configurations : ¬IsOrthogonalFirst 1 ∧ IsOrthogonalFirst (Equiv.swap 0 1) := by
  unfold IsOrthogonalFirst; decide +kernel

/-- The first triangle is initial exactly if, for the lowest strand `0`, `1`, `2`, that strand is
directed towards the end `0`, away from the end `1`, towards the end `2`. -/
theorem isInitial_iff :
    IsInitial h a b c ↔ (![!a, b, !c] : Fin 3 → Bool) (h.symm 0) = true := by
  revert h a b c; decide +kernel

/-- Of the two triangles exactly one is initial: in the other the triangle is on the right. -/
theorem isInitial_triangle' :
    IsInitial h a b c ↔ ¬ ∃ (k : Fin 3) (p : Fin 4), k ≠ apex h ∧
      decide (p.val % 2 = 1) = !heights h k ∧ (triangle' h a b c).start (inr ⟨k, p⟩) = false ∧
        ((triangle' h a b c).region (inr ⟨k, p⟩)).val = 6 := by
  revert h a b c; decide +kernel

/-- For strands of heights high, middle, low the crossings of the pairs are, in this order, the
high, the middle and the low one: the source numbers them third, first, second in the initial
tangle and third, second, first in the final one; the apex is always third. -/
theorem sourcePosition_values :
    (List.finRange 3).map (sourcePosition (Equiv.swap 0 2) true) = [2, 0, 1] ∧
      (List.finRange 3).map (sourcePosition (Equiv.swap 0 2) false) = [2, 1, 0] ∧
      ∀ i, sourcePosition h i (apex h) = 2 := by
  revert h; decide +kernel

set_option maxRecDepth 100000 in
/-- The extra sign of Corollary 2.11 of the source: between the orders of the initial and of the
final tangle it is `-1` exactly where both the crossings of the lowest strand with the other two
are resolved against the directions. -/
theorem orderSign_exchange (dis : Fin 3 → Bool) :
    orderSign (moveSide h a b c false).2 dis * orderSign (moveSide h a b c true).2 dis =
      if dis (Fin.rev (h.symm 1)) && dis (Fin.rev (h.symm 2)) then -1 else 1 := by
  revert h a b c dis; decide +kernel

/-- With all three crossings resolved against the directions and heights high, middle, low the
orders of the source reverse two pairs in the initial tangle and three in the final one. -/
theorem orderSign_values :
    orderSign (sourcePosition (Equiv.swap 0 2) true) (fun _ => true) = 1 ∧
      orderSign (sourcePosition (Equiv.swap 0 2) false) (fun _ => true) = -1 := by
  decide +kernel

/-- With heights high, middle, low and the three strands in one direction the first triangle is
the final tangle, numbered low, middle, high, and the second the initial one: high, middle and low
crossing are the pairs `0`, `1`, `2`. -/
theorem moveSide_sourceOrder :
    (List.finRange 3).map (moveSide (Equiv.swap 0 2) true true true false).2 = [2, 1, 0] ∧
      (List.finRange 3).map (moveSide (Equiv.swap 0 2) true true true true).2 = [2, 0, 1] ∧
      (moveSide h a b c false).2 = sourcePosition h (decide (![!a, b, !c] (h.symm 0) = true)) := by
  revert h a b c; decide +kernel

/-- The table of the coefficients at the two ends of the orthogonal layer, at `ω = 1`, where
`κ` and `λ` differ: for the variations of heights high-low-middle, middle-low-high, high-middle-low
and the two with cyclic directions at positive and at negative apex; at `ω = i` the lowest height of
the braid-like disoriented layers has `-1`. -/
theorem endCoefficient_values :
    let hlm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    let mlh : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    ([endCoefficient hlm true true true false (1 : ℤˣ),
        endCoefficient hlm true true true true (1 : ℤˣ),
        endCoefficient mlh true true true false (1 : ℤˣ),
        endCoefficient mlh true true true true (1 : ℤˣ),
        endCoefficient (Equiv.swap 0 2) true true true false (1 : ℤˣ),
        endCoefficient (Equiv.swap 0 2) true true true true (1 : ℤˣ)] : List ℤ) =
        [1, -1, -1, 1, 1, 1] ∧
      endCoefficient h true false true false (1 : ℤˣ) =
        (triangle h true false true).sign (apex h) ∧
      [(hlm 0).val, (hlm 1).val, (hlm 2).val] = [2, 0, 1] ∧
      (endCoefficient hlm true true true false gaussianI,
        endCoefficient mlh true true true false gaussianI) = (-1, -1) := by
  revert h; decide +kernel

/-- **The source's `κ` for the four disoriented variations, for every unit `ω`**: `-1` at the lowest
height for middle-low-high and for the cyclic variation with negative apex, `ω ^ 2` for
high-low-middle and for the one with positive apex.  Where it is `-1` the coefficient at the normal
state is the one of the highest height, `-ω ^ 2 * κ`. -/
theorem lowestCoefficient_variations {R : Type} [CommRing R] (ω : Rˣ) :
    lowestCoefficient (Equiv.swap 0 1 * Equiv.swap 0 2) ω = (ω : R) ^ 2 ∧
      lowestCoefficient (Equiv.swap 0 1) ω = (-1 : R) ∧
      (lowestCoefficient h ω =
        if (triangle h true false true).sign (apex h) = -1 then (-1 : R) else (ω : R) ^ 2) ∧
      (IsDisorientedLayer h a b c → endCoefficient h a b c false ω = (lowestCoefficient h ω : R)) ∧
      normalCoefficient (Equiv.swap 0 1) true true true ω =
        -(ω : R) ^ 2 * lowestCoefficient (Equiv.swap 0 1) ω := by
  have key : triangleCircle (heights (Equiv.swap 0 1 * Equiv.swap 0 2))
      (apex (Equiv.swap 0 1 * Equiv.swap 0 2)) = false ∧
      triangleCircle (heights (Equiv.swap 0 1)) (apex (Equiv.swap 0 1)) = true ∧
      IsDisorientedLayer (Equiv.swap 0 1) true true true ∧
      ∀ g : Equiv.Perm (Fin 3), (triangleCircle (heights g) (apex g) = true ↔
        (triangle g true false true).sign (apex g) = -1) := by
    decide +kernel
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key
  refine ⟨if_neg (by simp [k₁]), if_pos k₂, if_congr (k₄ h) rfl rfl,
    fun hd => (if_pos hd).trans (if_neg Bool.false_ne_true), ?_⟩
  rw [normalCoefficient_eq, if_pos k₃, lowestCoefficient, if_pos k₂]
  ring

/-- At `ω = i` the highest height of a disoriented layer has `-1` for three strands in one
direction with heights high-low-middle and with heights middle-low-high, as the lowest has. -/
theorem endCoefficient_top_gaussianI :
    endCoefficient (Equiv.swap 0 1 * Equiv.swap 0 2) true true true true gaussianI = -1 ∧
      endCoefficient (Equiv.swap 0 1) true true true true gaussianI = -1 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- The states of the retract and those to which they slide show one picture, and the straight
state and the state with the circle do not. -/
theorem slide_samePicture (v : Fin 3 → Bool) (hv : IsRetractState h v) :
    ShowsSamePicture (triangle h a b c) (triangle' h a b c) v (slideState h v) ∧
      ¬ShowsSamePicture (triangle h a b c) (triangle' h a b c) (straightState h)
        (triangleCircle (heights h)) := by
  have key : ∀ h : Equiv.Perm (Fin 3),
      (∀ v : Fin 3 → Bool, IsRetractState h v →
        Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop = 0 ∧
          Fintype.card
            (triModelR ((TangleDiagram.triangle' h).overState (slideState h v))).Loop = 0) ∧
      Fintype.card (triModelR
        ((TangleDiagram.triangle' h).overState (triangleCircle (heights h)))).Loop ≠ 0 := by
    unfold IsRetractState IsOrthogonal slideState straightState apex
    decide +kernel
  have model : ∀ (T : TangleDiagram 6) (V : T.State → Smoothing 6), T.IsModel V → ∀ s : T.State,
      Fintype.card (T.smoothing s).Loop = Fintype.card (V (T.overState s)).Loop := fun T V hV s =>
    (Fintype.card_congr (Equiv.cast (congrArg Smoothing.Loop (T.smoothing_eq_overState s)))).trans
      (hV (T.overState s)).2
  refine ⟨⟨slide_picture h a b c v hv, ?_, ?_⟩, fun hs => (key h).2 ?_⟩
  · exact Fintype.card_eq_zero_iff.1
      ((model _ _ (triangle_isModel h) v).trans ((key h).1 v hv).1)
  · exact Fintype.card_eq_zero_iff.1
      ((model _ _ (triangle'_isModel h) (slideState h v)).trans ((key h).1 v hv).2)
  · exact (model _ _ (triangle'_isModel h) _).symm.trans (Fintype.card_eq_zero_iff.2 hs.2.2)

/-- **A picture that appears on both sides of a third move has no circle**: the state with the small
circle joins other ends before the move than after it.  So two states show one picture exactly if
they have the same arcs and as many circles: the clause on circles excludes nothing. -/
theorem samePicture_iff_card_eq (v w : Fin 3 → Bool) :
    ShowsSamePicture (triangle h a b c) (triangle' h a b c) v w ↔
      ((triangle h a b c).smoothing v).pair = ((triangle' h a b c).smoothing w).pair ∧
        Fintype.card ((triangle h a b c).smoothing v).Loop =
          Fintype.card ((triangle' h a b c).smoothing w).Loop := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v w : Fin 3 → Bool,
      ((TangleDiagram.triangle h).smoothing v).pair =
        ((TangleDiagram.triangle' h).smoothing w).pair →
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop =
        Fintype.card (triModelR ((TangleDiagram.triangle' h).overState w)).Loop →
      Fintype.card (triModelL ((TangleDiagram.triangle h).overState v)).Loop = 0 := by
    decide +kernel
  refine ⟨fun hs => ⟨hs.1, ?_⟩, fun hs => ?_⟩
  · exact (Fintype.card_eq_zero_iff.2 hs.2.1).trans (Fintype.card_eq_zero_iff.2 hs.2.2).symm
  · have h0 := (card_loop_triangle h a b c v).trans (key h v w hs.1
      ((card_loop_triangle h a b c v).symm.trans (hs.2.trans (card_loop_triangle' h a b c w))))
    exact ⟨hs.1, Fintype.card_eq_zero_iff.1 h0, Fintype.card_eq_zero_iff.1 (hs.2.symm.trans h0)⟩

/-- **In the parallel layers exactly one resolution appears for both tangles**, the straight state:
between its two copies runs the surface `1` of Corollary A.5. -/
theorem parallel_samePicture_iff (v w : Fin 3 → Bool) (hv : ¬IsOrthogonal h v)
    (hw : ¬IsOrthogonal h w) :
    ShowsSamePicture (triangle h a b c) (triangle' h a b c) v w ↔
      v = straightState h ∧ w = straightState h := by
  have key : ∀ h : Equiv.Perm (Fin 3), ∀ v w : Fin 3 → Bool,
      ((TangleDiagram.triangle h).smoothing v).pair =
        ((TangleDiagram.triangle' h).smoothing w).pair → ¬IsOrthogonal h v → ¬IsOrthogonal h w →
      v = straightState h ∧ w = straightState h := by
    decide +kernel
  refine ⟨fun hs => key h v w hs.1 hv hw, ?_⟩
  rintro ⟨rfl, rfl⟩
  have hs := (slide_samePicture h a b c (straightState h) (.inr rfl)).1
  rwa [show slideState h (straightState h) = straightState h from if_pos (not_not.1 hv)] at hs

/-- A change of the tangle `L` in one hole of a closed diagram into `L'`: what surrounds the hole,
and a numbering of the diagram before and after the change. -/
structure LocalChange {s₀ : List Bool} (L L' : OrientedTangleDiagram s₀) where
  /-- The number of the other holes. -/
  {d : ℕ}
  /-- The directions at their ends. -/
  {ss : Fin d → List Bool}
  /-- The arcs between the holes. -/
  code : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []
  /-- The tangles in the other holes. -/
  others : ∀ j, OrientedTangleDiagram (ss j)
  /-- The diagram before the change. -/
  before : MovieSanity.Numbering code (withActive L others)
  /-- The diagram after the change. -/
  after : MovieSanity.Numbering code (withActive L' others)

namespace LocalChange

variable {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} (C : LocalChange L L')

/-- The states of the diagram before the change. -/
abbrev State : Type := Fin C.before.frame.numCrossings → Bool

/-- The states of the diagram after the change. -/
abbrev State' : Type := Fin C.after.frame.numCrossings → Bool

/-- The state of the hole before the change. -/
abbrev hole (u : C.State) : L.State := holeState L C.others u

/-- The state of the hole after the change. -/
abbrev hole' (w : C.State') : L'.State := holeState L' C.others w

/-- One of the two states has a circle in the hole. -/
abbrev HasCircle (u : C.State) (w : C.State') : Prop :=
  Nonempty (L.smoothing (C.hole u)).Loop ∨ Nonempty (L'.smoothing (C.hole' w)).Loop

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The maps from the complex before the change to the complex after it. -/
abbrev Map := recordComplex R ω C.before.frame ⟶ recordComplex R ω C.after.frame

/-- The cobordisms from a state before the change to a state after it. -/
abbrev Hom (u : C.State) (w : C.State') :=
  stateObject R ω C.before.frame u ⟶ stateObject R ω C.after.frame w

/-- The cobordisms from a state after the change to a state before it. -/
abbrev Hom' (w : C.State') (u : C.State) :=
  stateObject R ω C.after.frame w ⟶ stateObject R ω C.before.frame u

variable {C} {R} {ω} {u : C.State} {w : C.State'}

/-- The surface that the two states span with minimal seams, with or without circles in the
hole. -/
abbrev IsSpanned (y : C.Hom R ω u w) : Prop :=
  IsSpannedWithMinimalSeams C.code C.others C.before.region C.before.seam C.before.isRegionGluing
    C.after.region C.after.seam C.after.isRegionGluing u w y

/-- The cylinder with minimal seams. -/
abbrev IsCylinder (y : C.Hom R ω u w) : Prop :=
  IsSeamSurface C.code C.others C.before.region C.before.seam C.before.isRegionGluing
    C.after.region C.after.seam C.after.isRegionGluing u w y

/-- The cylinder with minimal seams back. -/
abbrev IsCylinder' (y : C.Hom' R ω w u) : Prop :=
  IsSeamSurface C.code C.others C.after.region C.after.seam C.after.isRegionGluing
    C.before.region C.before.seam C.before.isRegionGluing w u y

/-- The surface with a disc on a circle of the hole. -/
abbrev IsDisc (y : C.Hom R ω u w) : Prop :=
  IsDiscSurface C.code C.others C.before.region C.before.seam C.before.isRegionGluing
    C.after.region C.after.seam C.after.isRegionGluing u w y

/-- The minimal multiple with the coefficient `k`. -/
abbrev IsMultiple (k : R) (x : C.Hom R ω u w) : Prop :=
  IsMinimalMultiple C.code C.others C.before.region C.before.seam C.before.isRegionGluing
    C.after.region C.after.seam C.after.isRegionGluing k u w x

end LocalChange

section Change

variable {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} {C : LocalChange L L'}
  {R : Type} [CommRing R] {ω : Rˣ} {u : C.State} {w : C.State'}

/-- **Between states without a cylinder there is no multiple of it**, not even zero. -/
theorem not_isMinimalMultiple {k : R} (hno : ∀ y : C.Hom R ω u w, ¬C.IsCylinder y)
    (x : C.Hom R ω u w) : ¬C.IsMultiple k x :=
  fun ⟨y, hy, _⟩ => hno y hy

/-- A multiple of the cylinder needs seams that stay on the strands, and states that agree outside
the hole. -/
theorem stays_of_isMinimalMultiple {x : C.Hom R ω u w} {k : R} (hx : C.IsMultiple k x) :
    AgreesOutside L L' C.others u w ∧ ∃ mate, StaysOnStrands L L' (C.hole u) (C.hole' w) mate :=
  let ⟨_, ⟨ho, _, mate, hs, _⟩, _⟩ := hx
  ⟨ho, mate, hs⟩

/-- **Between states that show one picture the surface that they span is the cylinder.** -/
theorem isSeamSurface_iff_isSpanned {y : C.Hom R ω u w}
    (h : ShowsSamePicture L L' (C.hole u) (C.hole' w)) : C.IsCylinder y ↔ C.IsSpanned y :=
  FurtherTheory.isSeamSurface_iff.trans (and_iff_right h)

/-- **States with different unoriented diagrams have no cylinder**: no saddle is one, with a disc
beside it or without. -/
theorem not_isSeamSurface_of_pair_ne {y : C.Hom R ω u w}
    (hne : (L.smoothing (C.hole u)).pair ≠ (L'.smoothing (C.hole' w)).pair) : ¬C.IsCylinder y :=
  fun h => hne h.2.1.1

/-- A circle in the hole of either state leaves no cylinder, so no multiple of it. -/
theorem not_isMinimalMultiple_of_circle {k : R} {x : C.Hom R ω u w} (h : C.HasCircle u w) :
    ¬C.IsMultiple k x :=
  not_isMinimalMultiple (fun _ hy => h.elim (fun ⟨l⟩ => hy.2.1.2.1.elim l)
    fun ⟨l⟩ => hy.2.1.2.2.elim l) x

/-- Two points of the diagram before and after the change are one point outside the hole. -/
abbrev LocalChange.IsSamePoint (C : LocalChange L L') (p : CodePoint C.before.frame.toCode)
    (q : CodePoint C.after.frame.toCode) : Prop :=
  ActJoin C.code C.others C.before.region C.before.seam C.before.isRegionGluing C.after.region
    C.after.seam C.after.isRegionGluing (fun _ _ => False) (inl p) (inr q)

/-- **From a state to itself the identity is the cylinder with minimal seams**, in every diagram, if
the state has no circle in the hole. -/
theorem isSeamSurface_id {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} (N : MovieSanity.Numbering D (withActive L T))
    {u : Fin N.frame.numCrossings → Bool} (hu : IsEmpty (L.smoothing (holeState L T u)).Loop) :
    IsSeamSurface D T N.region N.seam N.isRegionGluing N.region N.seam N.isRegionGluing u u
      (𝟙 (stateObject R ω N.frame u)) :=
  FurtherTheory.isSeamSurface_id hu

/-- **From a state to itself the cylinder with minimal seams is the identity alone**, in every
diagram, if the hole has no crossing and the state no circle in it. -/
theorem isSeamSurface_self_iff {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} (N : MovieSanity.Numbering D (withActive L T))
    (h0 : IsEmpty (Fin L.numCrossings)) {u : Fin N.frame.numCrossings → Bool}
    (hu : IsEmpty (L.smoothing (holeState L T u)).Loop)
    {y : stateObject R ω N.frame u ⟶ stateObject R ω N.frame u} :
    IsSeamSurface D T N.region N.seam N.isRegionGluing N.region N.seam N.isRegionGluing u u y ↔
      y = 𝟙 _ := by
  have hid := isSeamSurface_id (ω := ω) N hu
  refine ⟨fun ⟨_, _, mate, _, hm, _, hy⟩ => ?_, fun h => h ▸ hid⟩
  obtain ⟨-, -, mate', -, hm', -, hid⟩ := hid
  obtain rfl : mate = mate' := funext fun m => m.elim (fun z => h0.elim z.1) fun z => h0.elim z.1
  exact hy.trans hid.symm

/-- A surface between states that differ at one crossing has an odd Euler characteristic. -/
theorem eulerChar_ne_zero_of_saddle {P : Diagram.PD} {o : P.Orientation} {s s' : P.State}
    {i : P.Crossing} (h : ∀ k, s' k ≠ s k ↔ k = i)
    (Y : DisorientedSurface (P.disorientedSmoothing o s) (P.disorientedSmoothing o s')) :
    Y.eulerChar ≠ 0 := by
  obtain rfl : s' = Function.update s i (!s i) := by
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      exact Bool.eq_not_of_ne ((h k).2 rfl)
    · rw [Function.update_of_ne hk]
      exact not_not.1 fun e => hk ((h k).1 e)
  intro hY
  obtain ⟨n, hn⟩ := Y.even_eulerChar_add (FurtherTheory.exists_markPotential _ _ _)
    (FurtherTheory.exists_markPotential _ _ _)
  obtain ⟨m, hm⟩ := FurtherTheory.odd_card_circle_add P s i
  rw [hY, FurtherTheory.natCard_endCycle, FurtherTheory.natCard_endCycle] at hn
  omega

/-- **No saddle is a surface with minimal seams**: between states of one diagram that differ just at
one crossing of the hole there is no cylinder, so not even zero is a multiple of one. -/
theorem not_isSeamSurface_saddle {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} (N : MovieSanity.Numbering D (withActive L T))
    {u v : Fin N.frame.numCrossings → Bool} {c : Fin L.numCrossings}
    (huv : ∀ k, holeState L T v k ≠ holeState L T u k ↔ k = c)
    (y : stateObject R ω N.frame u ⟶ stateObject R ω N.frame v) :
    ¬IsSeamSurface D T N.region N.seam N.isRegionGluing N.region N.seam N.isRegionGluing
      u v y := by
  have key : AgreesOutside L L T u v →
      ∀ k, v k ≠ u k ↔ k = (holeCrossing L T).symm (inl c) := fun ho k => by
    obtain ⟨k | k, rfl⟩ := (holeCrossing L T).symm.surjective k
    · exact (huv k).trans (inl_injective.eq_iff.symm.trans
        (holeCrossing L T).symm.injective.eq_iff.symm)
    · exact iff_of_false (fun e => e (ho k).symm)
        fun e => inr_ne_inl ((holeCrossing L T).symm.injective e)
  exact fun ⟨ho, _, _, _, _, hY, _⟩ =>
    eulerChar_ne_zero_of_saddle (key ho) _ hY.eulerChar_eq_zero

/-- **The surface with minimal seams is a cylinder**: its components are annuli without dots, one
from each circle of the source to its copy, the circle with the same points outside the hole. -/
theorem exists_annuli_of_isSeamSurface {y : C.Hom R ω u w} (hy : C.IsCylinder y) :
    ∃ Y, y = DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ (∀ k, Y.componentEuler k = 0) ∧
      Function.Bijective Y.lowerComp ∧ Function.Bijective Y.upperComp ∧
      ∀ p q, C.IsSamePoint p q → Y.lowerComp (FurtherTheory.cycleAt _ _ u p) =
        Y.upperComp (FurtherTheory.cycleAt _ _ w q) := by
  obtain ⟨-, -, mate, -, hm, hY, rfl⟩ := hy
  exact ⟨_, rfl, fun _ => rfl, fun k => (hY k).1,
    Function.bijective_iff_existsUnique _ |>.2 fun k => (hY k).2.1,
    Function.bijective_iff_existsUnique _ |>.2 fun k => (hY k).2.2, fun p q h =>
    (FurtherTheory.endComp_cycleAt hm (inl p)).trans ((Diagram.PD.pointComponent_step hm
      (.inr (.inr (.inr h)))).trans (FurtherTheory.endComp_cycleAt hm (inr q)).symm)⟩

/-- **The surface with minimal seams is an isomorphism**, for every ring and every unit `ω`. -/
theorem isIso_of_isSeamSurface {y : C.Hom R ω u w} (hy : C.IsCylinder y) : IsIso y :=
  FurtherTheory.isIso_of_isSpannedWithMinimalSeams hy.2.1.2.1 hy.2.1.2.2
    (FurtherTheory.isSeamSurface_iff.1 hy).2

/-- **Where `ω ^ 2 = -1` a multiple of the cylinder has one coefficient.** -/
theorem coefficient_of_isMinimalMultiple (hω : (ω : R) ^ 2 = -1)
    {y : C.Hom R ω u w} (hy : C.IsCylinder y) {k k' : R} (h : k • y = k' • y) : k = k' := by
  obtain ⟨-, hp, mate, -, hm, hY, rfl⟩ := hy
  have := hp.2.1
  have := hp.2.2
  exact sub_eq_zero.1 ((FurtherTheory.isSpherical_actSurface hm hY.eulerChar_eq_zero
    (by rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]; exact Nat.zero_le _)).eq_zero_of_smul hω
    (FurtherTheory.exists_markPotential _ C.before.frame.toCode.2 u)
    (FurtherTheory.exists_markPotential _ C.after.frame.toCode.2 w)
    ((sub_smul k k' _).trans (sub_eq_zero.2 h)))

end Change

section Homotopy

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1))
    (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (OrientedTangleDiagram.triangle h a b c) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.triangle h a b c) T)}
  {hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle h a b c) T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (OrientedTangleDiagram.triangle' h a b c) T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.triangle' h a b c) T)}
  {hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.triangle' h a b c) T) J'}
  {φ ψ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
    recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}

/-- The maps of a move are closed under homotopy, whichever way they go. -/
theorem isThirdMoveMap_of_homotopy (hφ : IsThirdMoveMap h a b c φ) (H : Homotopy ψ φ) :
    IsThirdMoveMap h a b c ψ := by
  obtain ⟨hω, φ₀, ⟨H₀⟩, hc⟩ := hφ
  exact ⟨hω, φ₀, ⟨H.trans H₀⟩, hc⟩

/-- **Two maps of a third move are homotopic**, for all heights and directions, inside every closed
diagram and over every ring. -/
theorem homotopic_of_isThirdMoveMap (hφ : IsThirdMoveMap h a b c φ)
    (hψ : IsThirdMoveMap h a b c ψ) : Nonempty (Homotopy φ ψ) :=
  hφ.homotopic hψ

/-- In the source's setting, over the Gaussian integers with `ω = i`, they are one morphism of the
homotopy category. -/
theorem homotopic_of_isThirdMoveMap_gaussian
    {φ ψ : recordComplex GaussianInt gaussianI (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex GaussianInt gaussianI (D.composite (withActive _ T) J' ν' hJ')}
    (hφ : IsThirdMoveMap h a b c φ) (hψ : IsThirdMoveMap h a b c ψ) : Nonempty (Homotopy φ ψ) :=
  homotopic_of_isThirdMoveMap hφ hψ

/-- **A map of a third move is the identity outside the hole**: zero is the only entry between
states that differ there. -/
theorem isThirdMoveEntry_outside_iff
    {s : Fin (D.composite (withActive (triangle h a b c) T) J ν hJ).numCrossings → Bool}
    {t : Fin (D.composite (withActive (triangle' h a b c) T) J' ν' hJ').numCrossings → Bool}
    (hst : ¬AgreesOutside (triangle h a b c) (triangle' h a b c) T s t)
    (x : stateObject R ω (D.composite (withActive _ T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive _ T) J' ν' hJ') t) :
    IsThirdMoveEntry h a b c D T J ν hJ J' ν' hJ' s t x ↔ x = 0 :=
  iff_of_eq (if_pos hst)

end Homotopy

section ThirdMove

variable {h : Equiv.Perm (Fin 3)} {a b c : Bool} {R : Type} [CommRing R] {ω : Rˣ}
  {C : LocalChange (triangle h a b c) (triangle' h a b c)} {φ : C.Map R ω}

/-- **Every map of a third move is a homotopy equivalence**, for all heights and directions, inside
every closed diagram and over every ring. -/
theorem exists_homotopyEquiv (hφ : IsThirdMoveMap h a b c φ) :
    ∃ e : HomotopyEquiv (recordComplex R ω C.before.frame) (recordComplex R ω C.after.frame),
      e.hom = φ :=
  hφ.exists_homotopyEquiv

/-- **The maps of a third move are one homotopy class**: no choice of the surfaces, the units, the
corrections or the inverses matters. -/
theorem isThirdMoveMap_iff_homotopic (hφ : IsThirdMoveMap h a b c φ) {ψ : C.Map R ω} :
    IsThirdMoveMap h a b c ψ ↔ Nonempty (Homotopy ψ φ) :=
  ⟨fun hψ => homotopic_of_isThirdMoveMap hψ hφ, fun ⟨H⟩ => isThirdMoveMap_of_homotopy hφ H⟩

/-- **The maps of a third move are those homotopic to the source's**, the composite of Proposition
2.4 that simplifies the complex of one side and unsimplifies to that of the other. -/
theorem isThirdMoveMap_iff_homotopic_simplifying (hω : (ω : R) ^ 2 = -1) {φ₀ : C.Map R ω}
    (hφ₀ : IsSimplifyingMap h a b c φ₀) : IsThirdMoveMap h a b c φ ↔ Nonempty (Homotopy φ φ₀) :=
  isThirdMoveMap_iff_homotopy hω hφ₀

end ThirdMove

section Ring

open BarNatan.MovieSanity StepSurfaceSanity

variable {R : Type} [CommRing R] {ω : Rˣ}

set_option synthInstance.maxSize 1024

variable (a : Bool) (v : (ringFlat a).frame.toCode.1.State)

/-- The disk with two flat arcs shows one picture. -/
theorem flat_samePicture (a : Bool) (v : (OrientedTangleDiagram.flat a).State) :
    ShowsSamePicture (OrientedTangleDiagram.flat a) (OrientedTangleDiagram.flat a) v v := by
  have key : ∀ a (v : (OrientedTangleDiagram.flat a).State),
      Fintype.card ((OrientedTangleDiagram.flat a).smoothing v).Loop = 0 := by
    intro a
    cases a <;> decide +kernel
  exact ⟨rfl, Fintype.card_eq_zero_iff.1 (key a v), Fintype.card_eq_zero_iff.1 (key a v)⟩

/-- **Between equal pictures of the circle through the hole the cylinder with minimal seams is the
identity.** -/
theorem isSeamSurface_cylinder_iff
    (y : stateObject R ω (ringFlat a).frame v ⟶ stateObject R ω (ringFlat a).frame v) :
    IsSeamSurface (ring a) noPieces (ringFlat a).region (ringFlat a).seam
      (ringFlat a).isRegionGluing (ringFlat a).region (ringFlat a).seam
      (ringFlat a).isRegionGluing v v y ↔ y = 𝟙 _ :=
  isSeamSurface_self_iff (ringFlat a) ⟨fun c => c.elim0⟩ (flat_samePicture a _).2.2

/-- The multiples of the cylinder over the circle through the hole are those of the identity. -/
theorem isMinimalMultiple_cylinder_iff (k : R)
    (x : stateObject R ω (ringFlat a).frame v ⟶ stateObject R ω (ringFlat a).frame v) :
    IsMinimalMultiple (ring a) noPieces (ringFlat a).region (ringFlat a).seam
      (ringFlat a).isRegionGluing (ringFlat a).region (ringFlat a).seam
      (ringFlat a).isRegionGluing k v v x ↔ x = k • 𝟙 _ := by
  simp only [IsMinimalMultiple, isSeamSurface_cylinder_iff, exists_eq_left]

end Ring

open IslandExample in
/-- The island has no circle in its hole. -/
theorem no_loops_empty (v : empty.State) : IsEmpty (empty.smoothing v).Loop := by
  obtain rfl : v = fun _ => false := funext fun c => c.elim0
  rw [← Fintype.card_eq_zero_iff]
  decide +kernel

section Pictures

open DisorientedSurface DisorientedSmoothing LocalPicture

/-- **A product consists of annuli**, whatever seams there are, so none of its components is a
disc. -/
theorem consistsOfAnnuli_product (S : DisorientedSmoothing) :
    ConsistsOfAnnuli (product S) ∧ ¬HasDiscOnCircle (product S) := by
  have h : ConsistsOfAnnuli (product S) := by
    refine IsCylinders.consistsOfAnnuli ⟨⟨?_, ?_⟩, fun _ => rfl, eulerChar_product S⟩
    all_goals
      intro k
      induction k using Quot.ind with | mk r
      rcases r with c | ⟨m, b⟩
      · exact ⟨Quot.mk _ (inl c), rfl⟩
      · exact ⟨Quot.mk _ (inr (inl m)), ((product S).compOf_side (inl m) b).symm⟩
  exact ⟨h, fun ⟨k, hk, _⟩ => zero_ne_one ((h k).1.symm.trans hk)⟩

/-- A connected surface has the Euler characteristic of its one component. -/
theorem componentEuler_eq {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)
    [Subsingleton Y.Component] (k : Y.Component) : Y.componentEuler k = Y.eulerChar := by
  let _ : Unique Y.Component := uniqueOfSubsingleton k
  rw [← Y.sum_componentEuler, Fintype.sum_unique]
  exact congrArg _ (Subsingleton.elim _ _)

instance (Y : Type) [Finite Y] : IsEmpty (EndMark (ofCircles Unit) (ofCircles Y)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- An annulus with a handle, which leads from a circle to its copy, beside a sphere. -/
noncomputable def annulusWithHandle : DisorientedSurface (ofCircles Unit) (ofCircles Unit) where
  Seam := PEmpty
  Region := Bool
  seamOf := isEmptyElim
  regionOf _ := true
  regionOf_step _ _ _ := rfl
  euler r := if r then -2 else 2
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨if r then 1 else 0, ?_⟩
    rw [natCard_boundaryCurve_of_isEmpty]
    cases r
    · simp
    · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)]
      simp [BoundaryPiece, ofCircles]

/-- **Euler characteristic zero is not enough for annuli**: a tube between two circles of one end
has it, and so have an annulus with a handle and a sphere together. -/
theorem not_consistsOfAnnuli_of_eulerChar_eq_zero :
    tube.eulerChar = 0 ∧ ¬ConsistsOfAnnuli tube ∧
      annulusWithHandle.eulerChar = 0 ∧ ¬ConsistsOfAnnuli annulusWithHandle := by
  refine ⟨by simp [eulerChar, tube], fun h => ?_, ?_, fun h => ?_⟩
  · obtain ⟨c, -⟩ := (h (Quot.mk _ ())).2.2
    induction c using Quot.ind with | mk c
    rcases c with c | c | c <;> exact c.elim
  · let _ : Fintype annulusWithHandle.Region := inferInstanceAs (Fintype Bool)
    rw [eulerChar, finsum_eq_sum_of_fintype, Nat.card_of_isEmpty]
    exact (sub_zero _).trans (Fintype.sum_bool _)
  · let region : annulusWithHandle.Component → Bool := Quot.lift id fun _ _ ⟨z, _⟩ => z.elim
    obtain ⟨c, hc, -⟩ := (h (Quot.mk _ false)).2.1
    induction c using Quot.ind with | mk c
    rcases c with c | c | c
    exacts [Bool.noConfusion (congrArg region hc), c.elim, c.elim]

/-- A connected surface with one handle and no seams from a circle to the circles `Y`. -/
noncomputable def handle (Y : Type) [Finite Y] :
    DisorientedSurface (ofCircles Unit) (ofCircles Y) where
  Seam := PEmpty
  Region := Unit
  seamOf := isEmptyElim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := -1 - Nat.card Y
  dots _ := 0
  seam_ends z := z.elim
  exists_genus _ := by
    refine ⟨1, ?_⟩
    rw [natCard_boundaryCurve_of_isEmpty, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)]
    simp [BoundaryPiece, ofCircles]
    ring

/-- **A handle spoils an annulus and a disc**: an annulus with a handle is connected and leads from
a circle to its copy, and a disc with a handle has one circle on its boundary. -/
theorem not_consistsOfAnnuli_handle :
    ((∀ k, (∃! c, (handle Unit).lowerComp c = k) ∧ ∃! c, (handle Unit).upperComp c = k) ∧
        ¬ConsistsOfAnnuli (handle Unit)) ∧
      (∀ k, ∃! c, Sum.elim (handle PEmpty).lowerComp (handle PEmpty).upperComp c = k) ∧
        ¬HasDiscOnCircle (handle PEmpty) := by
  have h (Y : Type) [Finite Y] : Subsingleton (handle Y).Component := Quot.Subsingleton (α := Unit)
  have hχ (Y : Type) [Finite Y] (k) : (handle Y).componentEuler k = -1 - Nat.card Y := by
    rw [componentEuler_eq, eulerChar, Nat.card_of_isEmpty]
    exact (sub_zero _).trans (finsum_unique (α := Unit) _)
  have hc : Subsingleton (EndCycle (ofCircles Unit)) := ⟨by
    rintro ⟨c | c | c⟩ ⟨c' | c' | c'⟩
    exacts [rfl, c'.elim, c'.elim, c.elim, c.elim, c.elim, c.elim, c.elim, c.elim]⟩
  refine ⟨⟨fun k => ⟨⟨Quot.mk _ (inl ()), Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
    ⟨Quot.mk _ (inl ()), Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩, fun ha => ?_⟩,
    fun k => ⟨inl (Quot.mk _ (inl ())), Subsingleton.elim _ _, ?_⟩, fun ⟨k, hk, _⟩ => ?_⟩
  · have := (hχ Unit (Quot.mk _ ())).symm.trans (ha _).1
    simp at this
  · rintro (c | c) -
    · exact congrArg inl (Subsingleton.elim _ _)
    · induction c using Quot.ind with | mk c
      rcases c with c | c | c <;> exact c.elim
  · have := (hχ PEmpty k).symm.trans hk
    simp at this

/-- **The disc on a circle is a disc on a circle**, also with a closed seam in it; the tube between
two circles and the sphere are none. -/
theorem hasDiscOnCircle_pictures :
    HasDiscOnCircle disc ∧ (∀ i, HasDiscOnCircle (seamDisc i)) ∧ ¬HasDiscOnCircle tube ∧
      ¬HasDiscOnCircle sphere := by
  have h₁ : Subsingleton disc.Component := Quot.Subsingleton (α := Unit)
  have h₂ : Subsingleton tube.Component := Quot.Subsingleton (α := Unit)
  have h₃ : ∀ i, Subsingleton (seamDisc i).Component := fun i => ⟨by
    have key : ∀ b : Bool, (seamDisc i).compOf b = (seamDisc i).seamComp () := fun b => by
      refine Eq.trans (congrArg _ ?_) ((seamDisc i).compOf_side () (b == i))
      cases b <;> cases i <;> rfl
    exact Quot.ind fun b => Quot.ind fun b' => (key b).trans (key b').symm⟩
  refine ⟨?_, fun i => ?_, fun ⟨k, hk, _⟩ => ?_, fun ⟨_, _, c, _⟩ => ?_⟩
  · refine hasDiscOnCircle_of_componentEuler (c := inl (Quot.mk _ (inl ()))) ?_
    let _ : Unique disc.Region := inferInstanceAs (Unique Unit)
    rw [componentEuler_eq, eulerChar, Nat.card_of_isEmpty]
    exact (sub_zero _).trans (finsum_unique _)
  · refine hasDiscOnCircle_of_componentEuler (c := inl (Quot.mk _ (inl ()))) ?_
    rw [componentEuler_eq]
    let _ : Fintype (seamDisc i).Region := inferInstanceAs (Fintype Bool)
    rw [eulerChar, finsum_eq_sum_of_fintype, Nat.card_of_isEmpty]
    exact (sub_zero _).trans (Fintype.sum_bool _)
  · rw [componentEuler_eq] at hk
    simp [eulerChar, tube] at hk
  · rcases c with c | c <;> induction c using Quot.ind with | mk c
    all_goals rcases c with c | c | c <;> exact c.elim

end Pictures

open IslandExample in
/-- On the island, which has no circle at all, no morphism is a surface with a disc on a circle,
though the empty surface is a cylinder. -/
theorem not_isDiscSurface_island {R : Type} [CommRing R] {ω : Rˣ} (u w : frame.toCode.1.State)
    (y : stateObject R ω frame u ⟶ stateObject R ω frame w) :
    ¬IsDiscSurface code others region seam isRegionGluing region seam isRegionGluing u w y := by
  rintro ⟨-, Y, -, -, ⟨_, -, c, -⟩, -⟩
  rcases c with c | c <;> induction c using Quot.ind with | mk c
  all_goals rcases c with c | c | c <;> exact isEmptyElim c

open IslandExample in
/-- On the island the cylinder over two elements is not zero, so zero is its multiple by zero
alone. -/
theorem isMinimalMultiple_island (u : frame.toCode.1.State) (k : ZMod 2) :
    IsMinimalMultiple code others region seam isRegionGluing region seam isRegionGluing k u u
      (0 : stateObject (ZMod 2) 1 frame u ⟶ stateObject (ZMod 2) 1 frame u) ↔ k = 0 := by
  constructor
  · rintro ⟨y, ⟨-, -, mate, -, hm, -, rfl⟩, hy⟩
    by_contra hk
    obtain rfl : k = 1 := (by decide : ∀ k : ZMod 2, k ≠ 0 → k = 1) k hk
    exact IslandExample.ofSurface_ne_zero _ hm _ ((one_smul _ _).symm.trans hy.symm)
  · rintro rfl
    exact ⟨_, FurtherTheory.isSeamSurface_id (no_loops_empty _), (zero_smul _ _).symm⟩

section Island

open IslandExample DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {u : frame.toCode.1.State}
  {w : circleFrame.toCode.1.State}

/-- The surfaces with a disc from the island without curves to the circle on it. -/
abbrev IsBirth (y : stateObject R ω frame u ⟶ stateObject R ω circleFrame w) : Prop :=
  IsDiscSurface code others region seam isRegionGluing circleRegion circleSeam isRegionGluing_circle
    u w y

/-- **The disc that is born on a circle is such a surface**, and not zero. -/
theorem exists_isBirth :
    ∃ y : stateObject (ZMod 2) 1 frame u ⟶ stateObject (ZMod 2) 1 circleFrame w,
      IsBirth y ∧ y ≠ 0 := by
  have hm := isSeamPairing_circle (actMate code others region seam isRegionGluing circleRegion
    circleSeam isRegionGluing_circle id (a := u) (a' := w))
  obtain ⟨C, -⟩ := Fintype.card_eq_one_iff.1 (card_circle_circle w)
  refine ⟨_, ⟨fun y => y.1.elim0, _, fun _ => rfl, joinsCopies_actSurface hm,
    hasDiscOnCircle_ofJoins_circle hm (inr C) ?_, rfl⟩, ofSurface_circle_ne_zero 1 hm _⟩
  rintro _ _ ⟨_, _, (⟨_, _, z, -⟩ | ⟨x, -⟩ | ⟨_, _, h, -⟩), -⟩
  · rcases z with q | ⟨⟨_ | n, h⟩, p⟩
    exacts [q.elim0, p.elim0, absurd h (by omega)]
  · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
    exacts [j.elim0, l.elim0, j.elim0]
  · exact h.elim

/-- **A surface with a disc on a circle without dots is killed by the disc that closes the circle**:
together they are a sphere. -/
theorem comp_caps_of_isBirth {y : stateObject R ω frame u ⟶ stateObject R ω circleFrame w}
    (hy : IsBirth y) : y ≫ (DisCob.ofSurface (DottedDiscs.caps fun _ => 0) :
      stateObject R ω circleFrame w ⟶ DisCob.of .empty) = 0 := by
  obtain ⟨-, Y, hd, -, ⟨k, hk, c, hc, huniq⟩, rfl⟩ := hy
  rcases c with c | c <;> induction c using Quot.ind with | mk c
  · rcases c with c | c | c <;> exact isEmptyElim c
  rcases c with C | c | c
  · have h₁ : Y.HasDiscAt (inr (Quot.mk _ (inl C))) :=
      ⟨(congrArg Y.componentEuler hc).trans hk, dotsOn_eq_zero hd _,
        fun c' e => huniq c' (e.trans hc)⟩
    let P := DottedDiscs.caps
      (S := circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 w) fun _ => 0
    have : IsEmpty P.Seam := inferInstanceAs (IsEmpty PEmpty)
    have h₂ : P.HasDiscAt (inl (Quot.mk _ (inl C))) := by
      refine hasDiscAt_inl (fun p hp => ?_) rfl rfl
      rcases p with p | p | z
      exacts [congrArg inl hp, p.elim, z.1.elim]
    exact (SplitSlide.ofSurface_comp (.rfl' _)).trans
      ((h₁.hasNullBubble h₂).ofSurface_eq_zero (CircleSplit.hasPotential_of_isEmpty _)
        (CircleSplit.hasPotential_of_isEmpty _))
  · exact isEmptyElim c
  · exact isEmptyElim c

end Island

section Beside

open BesideExample

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The trefoil beside an empty hole. -/
abbrev beside : OrientedTangleDiagram [] :=
  code.composite (withActive BesideExample.empty others) region seam isRegionGluing

/-- **Beside an empty hole the cylinder with minimal seams is the identity**, with vertical seams at
the three crossings outside. -/
theorem isSeamSurface_beside_iff (a : Fin beside.numCrossings → Bool)
    (y : stateObject R ω beside a ⟶ stateObject R ω beside a) :
    IsSeamSurface code others region seam isRegionGluing region seam isRegionGluing a a y ↔
      y = 𝟙 _ :=
  isSeamSurface_self_iff (.mk _ region seam isRegionGluing) ⟨fun c => c.elim0⟩ (no_loops_empty _)

/-- **States that differ at a crossing outside the hole have no surface with minimal seams**,
though their pictures in the hole agree. -/
theorem not_isSeamSurface_beside {a b : Fin beside.numCrossings → Bool} (hab : a ≠ b)
    (y : stateObject R ω beside a ⟶ stateObject R ω beside b) :
    ¬IsSeamSurface code others region seam isRegionGluing region seam isRegionGluing a b y ∧
      ¬IsDiscSurface code others region seam isRegionGluing region seam isRegionGluing a b y := by
  have key : ¬AgreesOutside BesideExample.empty BesideExample.empty others a b := fun h =>
    hab (eq_of_agreesOutside h (funext fun c => c.elim0)).symm
  exact ⟨fun h => key h.1, fun h => key h.1⟩

/-- **At both ends of a surface with a disc a crossing outside the hole has one smoothing**, also
where a circle is born in the hole: no saddle lies beside the disc. -/
theorem eq_outside_of_isDiscSurface {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {L L' : OrientedTangleDiagram s₀}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {m m' : ℕ}
    {J : D.PieceRegion (withActive L T) → Fin m} {J' : D.PieceRegion (withActive L' T) → Fin m'}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
    {hJ : D.IsRegionGluing (withActive L T) J} {hJ' : D.IsRegionGluing (withActive L' T) J'}
    {u : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    {w : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) u ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') w}
    (hy : IsDiscSurface D T J ν hJ J' ν' hJ' u w y) (k : Σ j, Fin (T j).numCrossings) :
    u ((holeCrossing L T).symm (inr k)) = w ((holeCrossing L' T).symm (inr k)) :=
  hy.1 k

/-- Two such states exist: the trefoil has crossings outside the hole. -/
theorem exists_ne_beside : ∃ a b : Fin beside.numCrossings → Bool, a ≠ b :=
  ⟨fun _ => false, fun _ => true, fun h => Bool.noConfusion (congrFun h
    ((holeCrossing BesideExample.empty others).symm (inr ⟨(0 : Fin 1), ⟨0, Nat.succ_pos 2⟩⟩)))⟩

end Beside

instance {s : List Bool} {L L' : OrientedTangleDiagram s} (v : L.State) (w : L'.State)
    (m : HoleMark L L') (x : DiskPoint L L') : Decidable (LiesAtDart L L' v w m x) :=
  match m with
  | inl (_, _) => inferInstanceAs (Decidable (_ ∧ _))
  | inr (_, _) => inferInstanceAs (Decidable (_ ∧ _))

section Strands

variable {st : List Bool} {L L' : OrientedTangleDiagram st} (v : L.State) (w : L'.State)

/-- Along the arcs of the two pictures. -/
def arcStep : DiskPoint L L' → DiskPoint L L'
  | inl x => inl (L.arcs.pair x)
  | inr x => inr (L'.arcs.pair x)

/-- Along the smoothing at a crossing, and across the boundary at an end. -/
def turnStep : DiskPoint L L' → DiskPoint L L'
  | inl (inl e) => inr (inl e)
  | inl (inr ⟨c, i⟩) => inl (inr ⟨c, (crossingSmoothing (L.oddOver c) (v c)).pair i⟩)
  | inr (inl e) => inl (inl e)
  | inr (inr ⟨c, i⟩) => inr (inr ⟨c, (crossingSmoothing (L'.oddOver c) (w c)).pair i⟩)

/-- The point after so many steps along a strand. -/
def strandWalk (x : DiskPoint L L') : ℕ → DiskPoint L L'
  | 0 => x
  | n + 1 => if n % 2 = 0 then arcStep (strandWalk x n) else turnStep v w (strandWalk x n)

/-- The walk stays on the strand. -/
theorem eqvGen_strandWalk (x : DiskPoint L L') :
    ∀ n, Relation.EqvGen (StrandStep L L' v w) x (strandWalk v w x n)
  | 0 => .refl _
  | n + 1 => by
    refine (eqvGen_strandWalk x n).trans _ _ _ ?_
    simp only [strandWalk]
    generalize strandWalk v w x n = y
    split
    · rcases y with y | y
      exacts [.rel _ _ (.arc y), .rel _ _ (.arc' y)]
    · rcases y with (e | ⟨c, i⟩) | (e | ⟨c, i⟩)
      exacts [.rel _ _ (.glue e), .rel _ _ (.smooth c i), .symm _ _ (.rel _ _ (.glue e)),
        .rel _ _ (.smooth' c i)]

/-- Seams stay on the strands if the walks from their ends reach their other ends. -/
theorem staysOnStrands_of_walk (mate : HoleMark L L' → HoleMark L L')
    (h : ∀ m x, LiesAtDart L L' v w m x →
      ∃ i : Fin 40, LiesAtDart L L' v w (mate m) (strandWalk v w x i.val)) :
    StaysOnStrands L L' v w mate := fun m x hx =>
  let ⟨i, hi⟩ := h m x hx
  ⟨_, hi, eqvGen_strandWalk v w x i.val⟩

end Strands

/-- The first triangle of a braid-like move: heights rising, the third strand turned round. -/
abbrev T₀ := triangle 1 true true false

/-- The triangle after the slide. -/
abbrev T₁ := triangle' 1 true true false

/-- The normal state: only the apex has its `1`-smoothing. -/
abbrev v₀ : T₀.State := fun k => decide (k.1 = 2)

/-- The same state after the slide. -/
abbrev v₁ : T₁.State := fun k => decide (k.1 = 2)

/-- The seams of the braid-like move: the apex and the corner of the lowest strand change places,
and each mark keeps its kind. -/
def braidMate : HoleMark T₀ T₁ → HoleMark T₀ T₁
  | inl (k, t) => inr (Equiv.swap (α := Fin 3) 0 2 k, t)
  | inr (k, t) => inl (Equiv.swap (α := Fin 3) 0 2 k, t)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
/-- These seams stay on the strands. -/
theorem braidMate_stays : StaysOnStrands T₀ T₁ v₀ v₁ braidMate :=
  staysOnStrands_of_walk _ _ _ (by decide +kernel)

/-- Vertical seams at the apex of that move leave the strands: colour the strand from the end
`2` to the end `5`. -/
theorem verticalMate_leaves :
    ¬StaysOnStrands T₀ T₁ v₀ v₁ (Sum.elim (fun x => inr (Equiv.refl (Fin 3) x.1, x.2))
      (fun x => inl (Equiv.refl (Fin 3) x.1, x.2))) := by
  intro hstay
  obtain ⟨y, hy, hxy⟩ := hstay (inl ((2 : Fin 3), true)) (inl (inr ⟨(2 : Fin 3), 3⟩))
    ⟨by unfold IsDisorientedIn; decide +kernel, 3, rfl, by decide +kernel⟩
  let col : DiskPoint T₀ T₁ → Bool := Sum.elim
    (Sum.elim (fun q => decide (q.1 = 2 ∨ q.1 = 5)) fun z =>
      decide ((z.1.1 = 0 ∧ z.2.1 < 2) ∨ (z.1.1 = 1 ∧ 2 ≤ z.2.1) ∨
        (z.1.1 = 2 ∧ (z.2.1 = 1 ∨ z.2.1 = 2))))
    (Sum.elim (fun q => decide (q.1 = 2 ∨ q.1 = 5)) fun z =>
      decide ((z.1.1 = 0 ∧ 2 ≤ z.2.1) ∨ (z.1.1 = 1 ∧ z.2.1 < 2) ∨
        (z.1.1 = 2 ∧ (z.2.1 = 0 ∨ z.2.1 = 3))))
  have inv : ∀ p q, Relation.EqvGen (StrandStep T₀ T₁ v₀ v₁) p q → col p = col q := by
    intro p q hpq
    induction hpq with
    | rel p q hs =>
      rcases hs with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨k, p, rfl, rfl⟩ | ⟨k, p, rfl, rfl⟩ |
        ⟨q, rfl, rfl⟩
      · revert x; decide +kernel
      · revert x; decide +kernel
      · revert k p; decide +kernel
      · revert k p; decide +kernel
      · revert q; decide +kernel
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have := inv _ _ hxy
  obtain ⟨-, p, rfl, hp⟩ := hy
  revert this hp
  fin_cases p <;> decide +kernel

/-- A seam ends at a mark that is present: where the state after the slide is smoothed along the
directions it has no marks, and the seams from those of the normal state lead nowhere. -/
theorem braidMate_absent :
    ¬StaysOnStrands T₀ T₁ v₀ (fun k => !decide (T₁.sign k = 1)) braidMate := by
  intro hstay
  obtain ⟨k, hk, p, hp⟩ : ∃ k : Fin 3, v₀ k = decide (T₀.sign k = 1) ∧
      ∃ p : Fin 4, T₀.start (inr ⟨k, p⟩) = true := by decide
  obtain ⟨y, hy, -⟩ := hstay (inl (k, false)) _ ⟨hk, p, rfl, hp⟩
  exact absurd hy.1 (by simp [IsDisorientedIn])

/-- The same before the slide: where the state there has no marks, the seams from those of the
normal state after it lead nowhere. -/
theorem braidMate_absent_before :
    ¬StaysOnStrands T₀ T₁ (fun k => !decide (T₀.sign k = 1)) v₁ braidMate := by
  intro hstay
  obtain ⟨k, hk, p, hp⟩ : ∃ k : Fin 3, v₁ k = decide (T₁.sign k = 1) ∧
      ∃ p : Fin 4, T₁.start (inr ⟨k, p⟩) = true := by decide
  obtain ⟨y, hy, -⟩ := hstay (inr (k, false)) _ ⟨hk, p, rfl, hp⟩
  exact absurd hy.1 (by simp [IsDisorientedIn])

/-- Other seams of that move: a sink and a source of one picture that are next to each other on a
strand are joined, and the marks that are left change pictures. -/
def capMate : HoleMark T₀ T₁ → HoleMark T₀ T₁
  | inl (k, t) => if (k.1 == 0) == t then inl (Equiv.swap (α := Fin 3) 0 2 k, !t)
      else inr (Equiv.swap (α := Fin 3) 0 2 k, t)
  | inr (k, t) => if (k.1 == 2) == t then inr (Equiv.swap (α := Fin 3) 0 2 k, !t)
      else inl (Equiv.swap (α := Fin 3) 0 2 k, t)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4000 in
/-- These seams stay on the strands, too. -/
theorem capMate_stays : StaysOnStrands T₀ T₁ v₀ v₁ capMate :=
  staysOnStrands_of_walk _ _ _ (by decide +kernel)

section Witness

open BarNatan CyclicClosure Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- A slide of table joins with seams on the strands and the Euler characteristic of a product is
spanned with minimal seams. -/
theorem isSpanned_table₀₁ {R : Type} [CommRing R] {ω : Rˣ} {a : frame₀.toCode.1.State}
    {b : frame₁.toCode.1.State} {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate a b)))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0)
    (hwalk : StaysOnStrands L₀ L₁ (holeState L₀ others a) (holeState L₁ others b) mate) :
    IsSpannedWithMinimalSeams code others region₀ seam₀ isRegionGluing₀ region₁ seam₁
      isRegionGluing₁ (R := R) (ω := ω) a b
      (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₁))) := by
  refine ⟨fun y => y.1.elim0, mate, ⟨hwalk, hm, ?_⟩, hm, ?_⟩
  · rw [actJoin₀₁]; exact hχ
  · rw [actJoin₀₁]

/-- Such a slide between states with one picture is a cylinder with minimal seams. -/
theorem isSeamSurface_table₀₁ {R : Type} [CommRing R] {ω : Rˣ} {a : frame₀.toCode.1.State}
    {b : frame₁.toCode.1.State} {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hpic : (L₀.smoothing (holeState L₀ others a)).pair =
        (L₁.smoothing (holeState L₁ others b)).pair ∧
      Fintype.card (L₀.smoothing (holeState L₀ others a)).Loop = 0 ∧
      Fintype.card (L₁.smoothing (holeState L₁ others b)).Loop = 0)
    (hm : IsSeamPairing (stateMate (seams₀₁ mate a b)))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0)
    (hwalk : StaysOnStrands L₀ L₁ (holeState L₀ others a) (holeState L₁ others b) mate) :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) a b (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₁))) :=
  FurtherTheory.isSeamSurface_iff.2 ⟨⟨hpic.1, Fintype.card_eq_zero_iff.1 hpic.2.1,
    Fintype.card_eq_zero_iff.1 hpic.2.2⟩, isSpanned_table₀₁ hm hχ hwalk⟩

/-- **The inclusion of the straight state into the state with the circle is a surface with a disc
component on that circle**, so no cylinder. -/
theorem isDiscSurface_inclusion {R : Type} [CommRing R] {ω : Rˣ} :
    IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₀ seam₀ isRegionGluing₀
      (R := R) (ω := ω) straight₀ circ₀ incl ∧
      ∀ y : stateObject R ω frame₀ straight₀ ⟶ stateObject R ω frame₀ circ₀,
        ¬IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₀ seam₀ isRegionGluing₀
          straight₀ circ₀ y := by
  have hc : 0 < Fintype.card (L₀.smoothing (holeState L₀ others circ₀)).Loop := by decide +kernel
  refine ⟨isDiscSurface_of_circle (.inr (isSimpleRing_moveSide 1 true false true false
    (Fintype.card_pos_iff.1 hc))) ⟨fun y => y.1.elim0, inclusionMate,
      ⟨staysOnStrands_of_walk _ _ _ (by decide +kernel), isSeamPairing_inclusion, ?_⟩,
      isSeamPairing_inclusion, ?_⟩, fun y hs => hc.ne' (Fintype.card_eq_zero_iff.2 hs.2.1.2.2)⟩
  · rw [actJoin₀₀]; exact eulerChar_inclusion
  · rw [actJoin₀₀]; rfl

/-- The inclusion onto the circle is not zero over the Gaussian integers: followed by the saddle
after the circle it is a saddle that no scalar kills. -/
theorem incl_ne_zero : (incl : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) ≠ 0 :=
  fun h0 => gaussianI.isUnit.ne_zero (eq_zero_of_smul_saddle_straight (by decide +kernel)
    (((inclusion_saddle (R := GaussianInt) (ω := gaussianI)).symm.trans
      (congrArg (· ≫ _) h0)).trans Limits.zero_comp))

/-- The slide `slideP` is a surface with minimal seams. -/
theorem isSeamSurface_slideP {R : Type} [CommRing R] {ω : Rˣ} :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) iso₀ iso₁ (DisCob.ofSurface slideP) :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_slideP eulerChar_slideP
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- The slide `slideU` is a surface with minimal seams. -/
theorem isSeamSurface_slideU {R : Type} [CommRing R] {ω : Rˣ} :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) isoU₀ isoV₁ (DisCob.ofSurface slideU) :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_slideU eulerChar_slideU
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- The slide `slideV` is a surface with minimal seams. -/
theorem isSeamSurface_slideV {R : Type} [CommRing R] {ω : Rˣ} :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) isoV₀ isoU₁ (DisCob.ofSurface slideV) :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_slideV eulerChar_slideV
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- The slide `slideT` is a surface with minimal seams. -/
theorem isSeamSurface_slideT {R : Type} [CommRing R] {ω : Rˣ} :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) isoT₀ isoT₁ (DisCob.ofSurface slideT) :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_slideT eulerChar_slideT
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- The slide `slideS` is a surface with minimal seams. -/
theorem isSeamSurface_slideS {R : Type} [CommRing R] {ω : Rˣ} :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) straight₀ straight₁ (DisCob.ofSurface slideS) :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_slideS eulerChar_slideS
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- **The slide onto the state with the circle is a surface with a disc on that circle.** -/
theorem isDiscSurface_slideCircle {R : Type} [CommRing R] {ω : Rˣ} :
    IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) straight₀ circ₁ (DisCob.ofSurface slideCircle) :=
  isDiscSurface_of_circle (.inr (isSimpleRing_moveSide 1 true false true true
      (Fintype.card_pos_iff.1 (by decide +kernel))))
    (isSpanned_table₀₁ isSeamPairing_slideCircle eulerChar_slideCircle
      (staysOnStrands_of_walk _ _ _ (by decide +kernel)))

/-- **From the state with the circle before the slide to the one after it there is a surface with a
disc on either circle**: two of its regions are discs, and it has no seams. -/
theorem isDiscSurface_circles {R : Type} [CommRing R] {ω : Rˣ} :
    ∃ Y : DisorientedSurface (S₀ circ₀) (S₁ circ₁),
      IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
        (R := R) (ω := ω) circ₀ circ₁ (DisCob.ofSurface Y) ∧
      Nat.card {r // Y.euler r = 1} = 2 := by
  have hm : IsSeamPairing (stateMate (seams₀₁ id circ₀ circ₁)) :=
    isSeamPairing_of_startsAt (by decide +kernel)
  let L : PointLabelling (seams₀₁ id circ₀ circ₁) (dartJoin sameArc₀₁) (Fin 3) :=
    regionTable ![0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1]
      ![0, 2, 0, 2, 4, 2, 1, 1, 1, 1, 1, 1, 2, 4, 0, 2, 1, 4, 4, 2, 1, 1, 1, 1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let M : PointLabelling (seams₀₁ id circ₀ circ₁) (fun _ _ => False) (Fin 6) :=
    curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 4, 5, 5, 4, 4, 4, 3, 3]
      ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hρ : ∀ p, (![0, 1, 1, 1, 2, 1] : Fin 6 → Fin 3) (M.label p) = L.label p := by
    decide +kernel
  refine ⟨stateSurface hm (dartJoin sameArc₀₁), isDiscSurface_of_circle
    (.inr (isSimpleRing_moveSide 1 true false true true
      (Fintype.card_pos_iff.1 (by decide +kernel))))
    (isSpanned_table₀₁ hm ((eulerChar_stateSurface_eq hm L M _ hρ).trans (by decide +kernel))
      (staysOnStrands_of_walk _ _ _ (by decide +kernel))), ?_⟩
  refine (Nat.card_congr ((regionLabelEquiv hm _ L).subtypeEquiv (q := fun i =>
    Fintype.card {k // (![0, 1, 1, 1, 2, 1] : Fin 6 → Fin 3) k = i} = 1) fun r => ?_)).trans
      ((Nat.card_eq_fintype_card (α := {i : Fin 3 // _})).trans (by decide +kernel))
  rw [euler_stateSurface hm _ L M _ hρ r, Nat.card_eq_fintype_card]
  exact (by omega : ∀ n : ℕ, (2 : ℤ) - n = 1 ↔ n = 1) _

/-- In the order of the source the map of the cyclic move, whose first triangle is the final tangle,
is the inverse map as the proof of Corollary 2.11 describes it: `-1` at the ends of the orthogonal
layer, with the extra sign at the two states between, where both crossings of the lowest strand are
against the directions on one side alone, and `p = -ω ^ 2 = 1` at the straight state. -/
theorem moveEntry_sourceOrder :
    ¬IsInitial 1 true false true ∧
      ∀ x ∈ [((4 : Fin 8), (4 : Fin 8), (-1 : ℤ)), (5, 6, -1), (6, 5, 1), (7, 7, -1), (3, 3, -1)],
        orderSign (moveSide 1 true false true false).2
            (fun k => localState x.1 k == decide ((triangle 1 true false true).sign k = 1)) *
          orderSign (moveSide 1 true false true true).2
            (fun k => localState x.2.1 k == decide ((triangle' 1 true false true).sign k = 1)) *
            x.2.2 =
            if x.1 = 4 ∨ x.1 = 7 then -1 else 1 := by
  decide +kernel

/-- A glued surface without dots below and above has none. -/
theorem dots_comp {S T U : DisorientedSmoothing} (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) (hf : ∀ r, f.dots r = 0) (hg : ∀ r, g.dots r = 0) (r) :
    (f.comp g).dots r = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun x => by
    split_ifs
    · rcases x with x | x
      exacts [hf x, hg x]
    · rfl

/-- **The cap of the small circle, followed by a saddle and a slide, is a surface with a disc on
that circle.** -/
theorem isDiscSurface_capCircle {R : Type} [CommRing R] {ω : Rˣ} {a : frame₀.toCode.1.State}
    {b : frame₁.toCode.1.State} {mate : HoleMark L₀ L₁ → HoleMark L₀ L₁}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate a b))) :
    IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) circ₀ b (capHom ≫ sad₀ low₀ a ≫
        DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₁))) := by
  refine ⟨fun y => y.1.elim0, capCircle.comp ((frame₀.toCode.1.saddleSurface _ low₀ a).comp
    (stateSurface hm (dartJoin sameArc₀₁))), dots_comp _ _ (fun _ => rfl) (dots_comp _ _
      (fun _ => rfl) fun _ => rfl), fun u v p q huv hp hq => ?_, ?_, ?_⟩
  · rw [actJoin₀₁] at huv
    rw [DisorientedSurface.lowerPoint_piece, DisorientedSurface.upperPoint_piece]
    exact compOf_capCircle hm huv (.inl hp) (.inr hq)
  · obtain ⟨c, hc⟩ := exists_componentEuler_capCircle
      ((frame₀.toCode.1.saddleSurface _ low₀ a).comp (stateSurface hm (dartJoin sameArc₀₁)))
    exact DisorientedSurface.hasDiscOnCircle_of_componentEuler hc
  · exact (congrArg (_ ≫ ·) (SplitSlide.ofSurface_comp (.rfl' _))).trans
      (SplitSlide.ofSurface_comp (.rfl' _))

section Entries

variable {R : Type} [CommRing R] {ω : Rˣ} (i j : Fin 8)
  (x : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j))

/-- The morphism is an entry of a map of the cyclic move. -/
abbrev IsEntry : Prop :=
  IsThirdMoveEntry 1 true false true code others region₀ seam₀ isRegionGluing₀ region₁ seam₁
    isRegionGluing₁ (num₀ i) (num₁ j) x

/-- The morphism is the multiple by `k` of the cylinder with minimal seams. -/
abbrev IsMultiple (k : R) : Prop :=
  IsMinimalMultiple code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁ k
    (num₀ i) (num₁ j) x

/-- The morphism is a multiple of a surface with a disc. -/
abbrev IsDiscMultiple : Prop :=
  ∃ (k : R) (y : _), IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁
    isRegionGluing₁ (num₀ i) (num₁ j) y ∧ x = k • y

/-- The pairs of states without the circle that show one picture, in the orthogonal layers and in
the parallel ones. -/
def slides : List (Fin 8 × Fin 8) := [(3, 3), (4, 4), (5, 6), (6, 5), (7, 7)]

variable {i j} in
/-- These states show one picture, and no others in the retract. -/
theorem samePicture_num (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) :
    ShowsSamePicture L₀ L₁ (holeState L₀ others (num₀ i)) (holeState L₁ others (num₁ j)) ↔
      slides.contains (i, j) = true := by
  have key : ∀ i : Fin 8, (3 ≤ i.val → IsRetractState 1 (localState i)) ∧
      ∀ j, 3 ≤ i.val → 3 ≤ j.val →
        (localState j = slideState 1 (localState i) ↔ slides.contains (i, j) = true) := by
    decide +kernel
  rw [holeState_num₀, holeState_num₁, ← (key i).2 j hi hj]
  exact ⟨eq_slideState_of_showsSamePicture ((key i).1 hi) ((key j).1 hj),
    fun e => e ▸ showsSamePicture_slideState _ _ _ ((key i).1 hi)⟩

/-- **The table of the entries of the cyclic move.**  The states `4` to `7` make the orthogonal
layer, which is last; the states `0` and `2` are the ends of the parallel layer, `1` is that with
the small circle and `3` the straight one.  The coefficient at the state `4` is `ω ^ 2`. -/
theorem isEntry_iff : IsEntry i j x ↔
    if 4 ≤ i ∧ 4 ≤ j then
      if slides.contains (i, j) then
        ∃ k, IsUnit k ∧ (i = 4 → k = (ω : R) ^ 2) ∧ IsMultiple i j x k
      else x = 0
    else if 4 ≤ i then x = 0
    else if 4 ≤ j then x = 0 ∨ (∃ k, IsMultiple i j x k) ∨ IsDiscMultiple i j x
    else if i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2 then x = 0
    else if i = 3 ∧ j = 3 then ∃ k, IsUnit k ∧ IsMultiple i j x k
    else IsDiscMultiple i j x := by
  have key : ∀ i : Fin 8, (IsOrthogonal 1 (localState i) ↔ 4 ≤ i) ∧
      (i < 4 → (IsExtreme 1 (localState i) ↔ i = 0 ∨ i = 2)) ∧
      (localState i = normalState 1 true false true ↔ i = 4) ∧
      (localState i = straightState 1 ↔ i = 3) := by
    unfold IsExtreme; decide +kernel
  have hc : normalCoefficient (1 : Equiv.Perm (Fin 3)) true false true ω = (ω : R) ^ 2 :=
    (normalCoefficient_eq ..).trans (if_pos (by unfold IsDisorientedLayer; decide +kernel))
  have last : ¬IsOrthogonalFirst 1 := configurations.1
  have ho : ¬¬AgreesOutside (moveSide 1 true false true false).1 (moveSide 1 true false true true).1
    others (num₀ i) (num₁ j) := not_not_intro fun y => y.1.elim0
  have hv : ∀ P : (Fin 3 → Bool) → Prop,
      P (holeState (moveSide 1 true false true false).1 others (num₀ i)) ↔ P (localState i) :=
    fun P => iff_of_eq (congrArg P (holeState_num₀ i))
  have hw : ∀ P : (Fin 3 → Bool) → Prop,
      P (holeState (moveSide 1 true false true true).1 others (num₁ j)) ↔ P (localState j) :=
    fun P => iff_of_eq (congrArg P (holeState_num₁ j))
  have hv₁ := (hv _).trans (key i).1
  have hw₁ := (hw _).trans (key j).1
  refine (iff_of_eq (if_neg ho)).trans ?_
  by_cases hi : 4 ≤ i <;> by_cases hj : 4 ≤ j
  · refine (iff_of_eq ((if_pos (hv₁.2 hi)).trans (if_pos (hw₁.2 hj)))).trans
      (Iff.trans ?_ (iff_of_eq (if_pos ⟨hi, hj⟩)).symm)
    have hp := samePicture_num (i := i) (j := j) (by omega) (by omega)
    by_cases h : slides.contains (i, j) = true
    · refine (iff_of_eq (if_pos (hp.2 h))).trans (Iff.trans ?_ (iff_of_eq (if_pos h)).symm)
      refine exists_congr fun k => and_congr_right' (and_congr_left'
        (imp_congr ((hv (· = _)).trans (key i).2.2.1) ?_))
      rw [hc]
    · exact iff_of_eq ((if_neg (hp.not.2 h)).trans (if_neg h).symm)
  · refine (iff_of_eq ((if_pos (hv₁.2 hi)).trans
      ((if_neg (hw₁.not.2 hj)).trans (if_neg last)))).trans ?_
    rw [if_neg (fun h : 4 ≤ i ∧ 4 ≤ j => hj h.2), if_pos hi]
  · refine (iff_of_eq ((if_neg (hv₁.not.2 hi)).trans
      ((if_pos (hw₁.2 hj)).trans (if_neg last)))).trans ?_
    rw [if_neg (fun h : 4 ≤ i ∧ 4 ≤ j => hi h.1), if_neg hi, if_pos hj]
  · refine (iff_of_eq ((if_neg (hv₁.not.2 hi)).trans (if_neg (hw₁.not.2 hj)))).trans ?_
    refine Iff.trans ?_ (iff_of_eq ((if_neg (fun h : 4 ≤ i ∧ 4 ≤ j => hi h.1)).trans
      ((if_neg hi).trans (if_neg hj)))).symm
    have he : IsExtreme 1 (holeState (moveSide 1 true false true false).1 others (num₀ i)) ∨
        IsExtreme 1 (holeState (moveSide 1 true false true true).1 others (num₁ j)) ↔
          i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2 := by
      rw [← or_assoc]
      exact or_congr ((hv _).trans ((key i).2.1 (by omega))) ((hw _).trans ((key j).2.1 (by omega)))
    by_cases h : i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2
    · rw [if_pos h]; exact iff_of_eq (if_pos (he.2 h))
    · rw [if_neg h]; refine (iff_of_eq (if_neg (he.not.2 h))).trans ?_
      have hp := (parallel_samePicture_iff 1 true false true _ _ (hv₁.not.2 hi)
        (hw₁.not.2 hj)).trans (and_congr ((hv (· = _)).trans (key i).2.2.2)
          ((hw (· = _)).trans (key j).2.2.2))
      by_cases h' : i = 3 ∧ j = 3
      · rw [if_pos h']
        exact iff_of_eq (if_pos (hp.2 h'))
      · rw [if_neg h']
        exact iff_of_eq (if_neg (hp.not.2 h'))

/-- From the state after the small circle a cylinder leads to the orthogonal layer. -/
theorem isSeamSurface_birth :
    IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (R := R) (ω := ω) high₀ isoV₁ birth :=
  isSeamSurface_table₀₁ (by decide +kernel) isSeamPairing_birthEdge
    ((eulerChar_stateSurface_eq _ Circle.birthEdgeRegions Circle.birthEdgeCurves
      ![0, 1, 2, 2, 1, 3, 4, 5] (by decide +kernel)).trans (by decide +kernel))
    (staysOnStrands_of_walk _ _ _ (by decide +kernel))

/-- **The chain map of the cyclic move has the entries of a third move**, at all states. -/
theorem isEntry_moveEntry (hω : (ω : R) ^ 2 = -1) :
    IsEntry (R := R) (ω := ω) i j (moveEntry i j) := by
  rw [isEntry_iff]
  by_cases h : support.contains (i, j) = true
  · simp only [support, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    · exact ⟨-ω, _, isDiscSurface_capCircle isSeamPairing_slideCircle, rfl⟩
    · exact ⟨ω, _, isDiscSurface_capCircle isSeamPairing_slideS, rfl⟩
    · exact .inr (.inr ⟨-ω, _, isDiscSurface_capCircle isSeamPairing_slideP, rfl⟩)
    · exact .inr (.inl ⟨1, _, isSeamSurface_birth, rfl⟩)
    · exact ⟨1, _, isDiscSurface_slideCircle, rfl⟩
    · exact ⟨-1, isUnit_one.neg, _, isSeamSurface_slideS, rfl⟩
    · exact ⟨-1, isUnit_one.neg, fun _ => hω.symm, _, isSeamSurface_slideP, rfl⟩
    · exact ⟨-1, isUnit_one.neg, fun _ => hω.symm, _, isSeamSurface_slideU, rfl⟩
    · exact ⟨1, isUnit_one, fun e => absurd e (by decide), _, isSeamSurface_slideV, rfl⟩
    · exact ⟨-1, isUnit_one.neg, fun _ => hω.symm, _, isSeamSurface_slideT, rfl⟩
  · have key : ∀ i j : Fin 8, (slides.contains (i, j) = true → support.contains (i, j) = true) ∧
        (¬(i = 0 ∨ i = 2 ∨ j = 0 ∨ j = 2) → ¬4 ≤ i → ¬4 ≤ j → support.contains (i, j) = true) := by
      decide
    rw [moveEntry_eq_zero (Bool.eq_false_iff.2 h)]
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
    · exact absurd ((key i j).1 h₂) h
    · rfl
    · rfl
    · exact .inl rfl
    · rfl
    · exact absurd ((key i j).2 h₅ h₃ h₄) h
    · exact absurd ((key i j).2 h₅ h₃ h₄) h

end Entries

/-- **A map of a third move exists.** -/
theorem isThirdMoveMap_moveMap {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1) :
    IsThirdMoveMap (D := code) (T := others) (J := region₀) (ν := seam₀) (hJ := isRegionGluing₀)
      (J' := region₁) (ν' := seam₁) (hJ' := isRegionGluing₁) (1 : Equiv.Perm (Fin 3))
      true false true (moveMap hω) := by
  refine ⟨hω, _, ⟨.refl _⟩, fun s t => ?_⟩
  obtain ⟨i, rfl⟩ := num₀_bijective.2 s
  obtain ⟨j, rfl⟩ := num₁_bijective.2 t
  rw [chainEntry_moveMap, entry_num]
  exact isEntry_moveEntry i j hω

/-- **The maps of this move are the class of that map**, which is a homotopy equivalence. -/
theorem isThirdMoveMap_iff_moveMap {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1) {φ} :
    IsThirdMoveMap (D := code) (T := others) (J := region₀) (ν := seam₀) (hJ := isRegionGluing₀)
      (J' := region₁) (ν' := seam₁) (hJ' := isRegionGluing₁) (1 : Equiv.Perm (Fin 3))
      true false true φ ↔ Nonempty (Homotopy φ (moveMap hω)) :=
  ⟨fun hφ => hφ.homotopic (isThirdMoveMap_moveMap hω),
    fun ⟨H⟩ => isThirdMoveMap_of_homotopy (isThirdMoveMap_moveMap hω) H⟩

section Values

variable {R : Type} [CommRing R] {ω : Rˣ} {i j : Fin 8}

/-- Between states with one picture the multiples of the cylinder are those of one slide. -/
theorem isMinimalMultiple_num
    {y : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)}
    (hy : IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      (num₀ i) (num₁ j) y) (k : R) (x) :
    IsMinimalMultiple code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁ k
      (num₀ i) (num₁ j) x ↔ x = k • y := by
  refine ⟨?_, fun hx => ⟨y, hy, hx⟩⟩
  rintro ⟨y', hy', rfl⟩
  exact congrArg (k • ·) (FurtherTheory.eq_of_isSpanned_moveSide Bool.false_ne_true (.inl hy.2.1)
    ⟨(0 : Fin 6), congrFun hy.2.1.1 _⟩ (FurtherTheory.isSeamSurface_iff.1 hy').2
      (FurtherTheory.isSeamSurface_iff.1 hy).2)

/-- **At the end of the orthogonal layer one entry is allowed**, the slide times `ω ^ 2`: neither
zero nor the slide itself. -/
theorem isEntry_normal (x : stateObject R ω frame₀ (num₀ 4) ⟶ stateObject R ω frame₁ (num₁ 4)) :
    IsEntry 4 4 x ↔ x = (ω : R) ^ 2 • homP := by
  rw [isEntry_iff]
  refine ⟨fun ⟨k, _, hk, hx⟩ => ?_, fun hx => ⟨_, ω.isUnit.pow 2, fun _ => rfl, ?_⟩⟩
  · exact hk rfl ▸ (isMinimalMultiple_num (i := 4) (j := 4) isSeamSurface_slideP k x).1 hx
  · exact (isMinimalMultiple_num (i := 4) (j := 4) isSeamSurface_slideP _ x).2 hx

/-- **At the other states of the orthogonal layer and at the straight state the entries are the unit
multiples of the slide.** -/
theorem isEntry_slide :
    (∀ x, IsEntry 5 6 x ↔ ∃ k : Rˣ, x = (k : R) • (homU : stateObject R ω frame₀ (num₀ 5) ⟶ _)) ∧
    (∀ x, IsEntry 6 5 x ↔ ∃ k : Rˣ, x = (k : R) • (homV : stateObject R ω frame₀ (num₀ 6) ⟶ _)) ∧
    (∀ x, IsEntry 7 7 x ↔ ∃ k : Rˣ, x = (k : R) • (homT : stateObject R ω frame₀ (num₀ 7) ⟶ _)) ∧
    ∀ x, IsEntry 3 3 x ↔ ∃ k : Rˣ, x = (k : R) • (homS : stateObject R ω frame₀ (num₀ 3) ⟶ _) := by
  have key : ∀ (i j : Fin 8)
      {x y : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)},
      IsSeamSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
        (num₀ i) (num₁ j) y → ∀ {P : R → Prop}, (∀ k, P k) →
      ((∃ k, IsUnit k ∧ P k ∧ IsMinimalMultiple code others region₀ seam₀ isRegionGluing₀ region₁
        seam₁ isRegionGluing₁ k (num₀ i) (num₁ j) x) ↔ ∃ k : Rˣ, x = (k : R) • y) :=
    fun _ _ _ _ hy _ hP => ⟨fun ⟨_, hk, _, hx⟩ => ⟨hk.unit, (isMinimalMultiple_num hy _ _).1 hx⟩,
      fun ⟨k, hx⟩ => ⟨k, k.isUnit, hP k, (isMinimalMultiple_num hy _ _).2 hx⟩⟩
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> rw [isEntry_iff]
  · exact key 5 6 isSeamSurface_slideU fun _ e => absurd e (by decide)
  · exact key 6 5 isSeamSurface_slideV fun _ e => absurd e (by decide)
  · exact key 7 7 isSeamSurface_slideT fun _ e => absurd e (by decide)
  · refine Iff.trans ?_ (key 3 3 isSeamSurface_slideS (P := fun _ => True) fun _ => trivial)
    exact exists_congr fun k => and_congr_right' (iff_of_eq (true_and _)).symm

/-- **Against the differentials, at the ends of the parallel layer and between different pictures of
the orthogonal layer zero alone is allowed.** -/
theorem isEntry_zero (h : 4 ≤ i ∧ slides.contains (i, j) = false ∨
    j < 4 ∧ (i = 0 ∨ i = 2 ∨ i < 4 ∧ (j = 0 ∨ j = 2)))
    (x : stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j)) :
    IsEntry i j x ↔ x = 0 := by
  rw [isEntry_iff]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆
  all_goals first
    | exact Iff.rfl
    | exfalso; clear x; revert i j; decide

end Values

/-- **No null-homotopic map is a map of a third move** of three strands in one direction, closed up
by three arcs. -/
theorem not_isThirdMoveMap_of_null {φ : recordComplex (ZMod 2) 1 NestedClosure.frame₀ ⟶
      recordComplex (ZMod 2) 1 NestedClosure.frame₁} (H : Homotopy φ 0) :
    ¬IsThirdMoveMap (D := NestedClosure.code) (T := NestedClosure.others)
      (J := NestedClosure.region₀) (ν := NestedClosure.seam₀) (hJ := NestedClosure.isRegionGluing₀)
      (J' := NestedClosure.region₁) (ν' := NestedClosure.seam₁)
      (hJ' := NestedClosure.isRegionGluing₁) (1 : Equiv.Perm (Fin 3)) true true true φ := fun hφ =>
  NestedClosure.not_isThirdMoveMap_zero (isThirdMoveMap_of_homotopy hφ H.symm)

end Witness

section Slide

variable {h a b c} {R : Type} [CommRing R] {ω : Rˣ}
  {C : LocalChange (moveSide h a b c false).1 (moveSide h a b c true).1} {u : C.State}
  {w : C.State'}

/-- **In every third move there is exactly one cylinder with minimal seams** from each state of the
retract to the state to which it slides, whatever is outside; so the multiples by `k` are one
morphism, too. -/
theorem existsUnique_isSeamSurface (hu : IsRetractState h (C.hole u))
    (hw : C.hole' w = slideState h (C.hole u)) (ho : AgreesOutside _ _ C.others u w) :
    ∃ y : C.Hom R ω u w, (∀ y', C.IsCylinder y' ↔ y' = y) ∧
      ∀ k x, C.IsMultiple k x ↔ x = k • y := by
  obtain ⟨y, hy⟩ := exists_isSpannedWithMinimalSeams_slide (ω := ω) (J := C.before.region)
    (ν := C.before.seam) (hJ := C.before.isRegionGluing) (J' := C.after.region)
    (ν' := C.after.seam) (hJ' := C.after.isRegionGluing) ho hu hw
  have hp := showsSamePicture_slideState a b c hu
  rw [← hw] at hp
  have key : ∀ y', C.IsCylinder y' ↔ y' = y := fun y' =>
    ⟨fun hy' => FurtherTheory.eq_of_isSpanned_moveSide Bool.false_ne_true (.inl hp)
      ⟨0, congrFun hp.1 0⟩ (FurtherTheory.isSeamSurface_iff.1 hy').2 hy,
      fun e => e ▸ FurtherTheory.isSeamSurface_iff.2 ⟨hp, hy⟩⟩
  exact ⟨y, key, fun k x => (exists_congr fun y' => and_congr_left' (key y')).trans exists_eq_left⟩

/-- **In every third move a surface with a disc on the circle leads from the straight state to the
state with the circle** after the slide, whatever is outside, and no cylinder. -/
theorem exists_isDiscSurface (hu : C.hole u = straightState h)
    (hw : C.hole' w = triangleCircle (heights h)) (ho : AgreesOutside _ _ C.others u w) :
    (∃ y : C.Hom R ω u w, C.IsDisc y) ∧ ∀ y : C.Hom R ω u w, ¬C.IsCylinder y := by
  obtain ⟨⟨y, hy⟩, -⟩ := FurtherTheory.exists_isSpannedWithMinimalSeams_slidesTo (R := R) (ω := ω)
    (J := C.before.region) (ν := C.before.seam) (hJ := C.before.isRegionGluing)
    (J' := C.after.region) (ν' := C.after.seam) (hJ' := C.after.isRegionGluing) ho (.inr hu)
    (.inr ⟨hu, hw⟩)
  have hl : Nonempty ((moveSide h a b c true).1.smoothing (C.hole' w)).Loop :=
    hw ▸ (loop_triangle h a b c).2.1
  exact ⟨⟨y, isDiscSurface_of_circle (.inr (isSimpleRing_moveSide h a b c true hl)) hy⟩,
    fun _ hy => hl.elim hy.2.1.2.2.elim⟩

/-- **The disc lies on a circle in the hole**: in every third move one of the two states of a
surface with a disc on a circle has a circle there, whatever circles lie outside. -/
theorem hasCircle_of_isDisc {y : C.Hom R ω u w} (hy : C.IsDisc y) : C.HasCircle u w := by
  obtain ⟨h₁, h₂⟩ := isCircleTriple_cancelledState h a b c
  obtain ⟨_, hv, _⟩ := h₁.circle.2.1
  obtain ⟨_, hv', _⟩ := h₂.circle.2.1
  obtain ⟨_, _, hl | hl⟩ := FurtherTheory.exists_hasDiscAt_of_isDiscSurface hv hv'
    (isInnerCircle_moveSide h a b c false) (card_loop_moveSide_le h a b c false _)
    (isInnerCircle_moveSide h a b c true) (card_loop_moveSide_le h a b c true _) hy
  exacts [.inl hl.1, .inr hl.1]

open NestedClosure in
/-- **No circle that runs through the hole has a disc**: between the last states of three strands in
one direction, closed by nested arcs, three circles run through it and none lies in it. -/
theorem not_isDiscSurface_nested
    (y : stateObject (ZMod 2) 1 frame₀ top₀ ⟶ stateObject (ZMod 2) 1 frame₁ top₁) :
    ¬IsDiscSurface code others region₀ seam₀ isRegionGluing₀ region₁ seam₁ isRegionGluing₁
      top₀ top₁ y := fun hy => by
  have key : Fintype.card (L₀.smoothing (holeState L₀ others top₀)).Loop = 0 ∧
      Fintype.card (L₁.smoothing (holeState L₁ others top₁)).Loop = 0 := by decide +kernel
  have h := hasCircle_of_isDisc (h := 1) (a := true) (b := true) (c := true)
    (C := ⟨code, others, .mk _ region₀ seam₀ isRegionGluing₀,
      .mk _ region₁ seam₁ isRegionGluing₁⟩) hy
  exact h.elim (fun ⟨l⟩ => (Fintype.card_eq_zero_iff.1 key.1).elim l)
      fun ⟨l⟩ => (Fintype.card_eq_zero_iff.1 key.2).elim l

/-- **On one side of a move the straight state and the state with the circle span surfaces with a
disc on it**, one in each direction: the circle may be of the source or of the target. -/
theorem exists_isDiscSurface_include {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString _ ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)}
    (N : MovieSanity.Numbering D (withActive (moveSide h a b c false).1 T))
    {u v : Fin N.frame.numCrossings → Bool} (hu : holeState _ T u = straightState h)
    (hv : holeState _ T v = triangleCircle (heights h)) (ho : AgreesOutside _ _ T u v) :
    let C : LocalChange _ _ := ⟨D, T, N, N⟩
    (∃ y : C.Hom R ω u v, C.IsDisc y) ∧ ∃ y : C.Hom R ω v u, C.IsDisc y := by
  have hl : Nonempty ((moveSide h a b c false).1.smoothing (holeState _ T v)).Loop :=
    hv ▸ (loop_triangle h a b c).1
  exact (FurtherTheory.exists_isSpannedWithMinimalSeams_circle ho hu hv).imp
    (fun ⟨y, hy⟩ => ⟨y, isDiscSurface_of_circle (.inr (isSimpleRing_moveSide h a b c false hl)) hy⟩)
    fun ⟨y, hy⟩ => ⟨y, isDiscSurface_of_circle (.inl (isSimpleRing_moveSide h a b c false hl)) hy⟩

end Slide

end ClarkMorrisonWalker.MoveThreeSanity

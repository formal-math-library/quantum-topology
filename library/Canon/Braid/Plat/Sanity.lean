import Canon.Braid.Plat
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Reidemeister
import Canon.Diagram.Sliced
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Braid.PlatMoves.Descent
import Canon.Lemmas.Braid.StrandWalk
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for the plat closure of a braid word

* Plat closures of short words are computed and compared with the standard diagrams: unlinks,
  the two unknot diagrams with one crossing, the Hopf link, the two trefoils, the figure-eight
  knot and the Whitehead link as closures of words on four strands. The powers of the middle
  generator close to a knot or to a link of two components according to the parity of the
  exponent.
* The plat closure is compared with the closure of a braid that joins each upper end to the lower
  end below it: the two agree for powers of the middle generator on four strands and of the
  generator on two strands, and differ on the same word.
* The relations of the braid group are checked on words with four strands: a letter next to its
  inverse is removed by a second Reidemeister move, the two sides of the relation between
  neighbouring generators differ by a third move, and distant generators commute.
* The plat closure is compared with the picture: the code of the sliced diagram made of a row of
  caps, the rows of the word and a row of cups. The same closure of a tangle that is not a braid
  is computed.
* The Jones polynomials of plat closures are computed: powers of `-t ^ (1 / 2) - t ^ (-1 / 2)`
  for words without letters, `1` for an unknot diagram, and the polynomials of the two Hopf
  links and of the two trefoils, which tell a generator from its inverse.
* The rule that follows the strands is shown to pair the ends of the crossings for every word, so
  that the arcs of the plat closure are always given by it.
-/

namespace Braid

namespace PlatSanity

open Diagram

/-- The arcs of a diagram as a table: for each crossing, the crossing and the number of the end
joined to each of its four ends `0`, `1`, `2`, `3`. -/
def arcTable (D : PD) : List (List (ℕ × ℕ)) :=
  (List.finRange D.numCrossings).map fun c =>
    [0, 1, 2, 3].map fun i : ZMod 4 => ((D.edge (c, i)).1.val, (D.edge (c, i)).2.val)

/-! ### Words without letters, and components without crossings -/

/-- The plat closure of the empty word on `2n` strands has no crossing and consists of `n`
circles, one for each pair of strands. -/
theorem platClosure_nil (n : ℕ) :
    (platClosure n []).numCrossings = 0 ∧ (platClosure n []).loops = n ∧
      (platClosure n []).numComponentsB = n := by
  refine ⟨rfl, by simp [platClosure], ?_⟩
  have hl : (platClosure n []).loops = n := by simp [platClosure]
  have : IsEmpty (platClosure n []).Dart := inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst h => @Fintype.card_eq_zero β inst h
  have hc : numCycles ((platClosure n []).oppPerm * (platClosure n []).edgePerm) = 0 :=
    key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
  rw [PD.numComponentsB, hc, hl]
  simp

/-- On six strands, one letter leaves two pairs of strands free if it crosses the two strands of
one pair, and one pair if it crosses strands of two neighbouring pairs. -/
theorem platClosure_loops :
    (List.finRange 5).map (fun i => (platClosure 3 [(i, true)]).loops) = [2, 1, 2, 1, 2] ∧
      (List.finRange 5).map (fun i => (platClosure 3 [(i, true)]).numComponentsB) =
        [3, 2, 3, 2, 3] := by
  decide

/-! ### One crossing -/

/-- The generator on two strands: its two upper ends are joined by the cap and its two lower
ends by the cup. The middle generator on four strands joins two circles into one: on each side
the lower end of the crossing is joined to the upper end through a cup and a cap. An outer
generator on four strands leaves the other pair of strands as a free circle. -/
theorem platClosure_one_crossing :
    arcTable (platClosure 1 [(0, true)]) = [[(0, 3), (0, 2), (0, 1), (0, 0)]] ∧
      arcTable (platClosure 2 [(1, true)]) = [[(0, 1), (0, 0), (0, 3), (0, 2)]] ∧
      arcTable (platClosure 2 [(0, true)]) = [[(0, 3), (0, 2), (0, 1), (0, 0)]] ∧
      arcTable (platClosure 2 [(2, true)]) = [[(0, 3), (0, 2), (0, 1), (0, 0)]] ∧
      (platClosure 1 [(0, true)]).numComponentsB = 1 ∧
      (platClosure 2 [(1, true)]).numComponentsB = 1 ∧
      (platClosure 2 [(0, true)]).numComponentsB = 2 ∧
      (platClosure 2 [(2, true)]).numComponentsB = 2 ∧
      (platClosure 2 [(1, true)]).loops = 0 ∧ (platClosure 2 [(0, true)]).loops = 1 ∧
      (platClosure 2 [(2, true)]).loops = 1 ∧
      (platClosure 1 [(0, true)]).IsPlanar ∧ (platClosure 2 [(1, true)]).IsPlanar := by
  decide

/-! ### The Hopf link, the trefoils and the figure-eight knot on four strands -/

/-- The square and the cube of the middle generator on four strands, and the word
`σ₁ σ₀⁻¹ σ₁ σ₁`: planar diagrams with two, three and four crossings, of two components, of a
knot and of a knot. In the cube the first crossing is joined to the second below it and, around
the caps and cups, to the third. -/
theorem platClosure_arcs :
    arcTable (platClosure 2 [(1, true), (1, true)]) =
        [[(1, 1), (1, 0), (1, 3), (1, 2)], [(0, 1), (0, 0), (0, 3), (0, 2)]] ∧
      arcTable (platClosure 2 [(1, true), (1, true), (1, true)]) =
        [[(1, 1), (2, 0), (2, 3), (1, 2)], [(2, 1), (0, 0), (0, 3), (2, 2)],
          [(0, 1), (1, 0), (1, 3), (0, 2)]] ∧
      arcTable (platClosure 2 [(1, true), (0, false), (1, true), (1, true)]) =
        [[(2, 1), (3, 0), (1, 2), (1, 1)], [(2, 2), (0, 3), (0, 2), (3, 3)],
          [(3, 1), (0, 0), (1, 0), (3, 2)], [(0, 1), (2, 0), (2, 3), (1, 3)]] ∧
      (platClosure 2 [(1, true), (1, true)]).numComponentsB = 2 ∧
      (platClosure 2 [(1, true), (1, true), (1, true)]).numComponentsB = 1 ∧
      (platClosure 2 [(1, true), (0, false), (1, true), (1, true)]).numComponentsB = 1 ∧
      (platClosure 2 [(1, true), (1, true)]).IsPlanar ∧
      (platClosure 2 [(1, true), (1, true), (1, true)]).IsPlanar ∧
      (platClosure 2 [(1, true), (0, false), (1, true), (1, true)]).IsPlanar := by
  decide

/-- A word on six strands that uses all three pairs: a planar diagram with six crossings and two
components. -/
theorem platClosure_six_strands :
    (platClosure 3 [(1, true), (3, true), (2, false), (1, true), (3, true), (2, false)]).IsPlanar ∧
      (platClosure 3
        [(1, true), (3, true), (2, false), (1, true), (3, true), (2, false)]).numComponentsB = 2 ∧
      (platClosure 3 [(1, true), (3, true), (2, false), (1, true), (3, true), (2, false)]).loops =
        0 := by
  decide +kernel

/-- Plat closures that are standard diagrams. The generator on two strands gives the unknot
diagram with one negative crossing, since the strand comes back up through the crossing, and its
inverse the one with one positive crossing. On four strands both strands run down through the
crossings of the middle generator: it gives the unknot diagram with one positive crossing, its
square the Hopf link, its cube the right-handed trefoil, the cube of its inverse the left-handed
trefoil, and `σ₁ σ₀⁻¹ σ₁ σ₁` the figure-eight knot. -/
theorem platClosure_iso :
    (platClosure 1 [(0, true)]).Iso Example.kinkNeg ∧
      (platClosure 1 [(0, false)]).Iso Example.kink ∧
      (platClosure 2 [(1, true)]).Iso Example.kink ∧
      (platClosure 2 [(1, true), (1, true)]).Iso Example.hopf ∧
      (platClosure 2 [(1, true), (1, true), (1, true)]).Iso Example.trefoilRight ∧
      (platClosure 2 [(1, false), (1, false), (1, false)]).Iso Example.trefoilLeft ∧
      (platClosure 2 [(1, true), (0, false), (1, true), (1, true)]).Iso Example.figureEight :=
  ⟨⟨by decide, Equiv.refl (Fin 1), fun _ => 1, by decide, by decide⟩,
    ⟨by decide, Equiv.refl (Fin 1), fun _ => 1, by decide, by decide⟩,
    ⟨by decide, Equiv.refl (Fin 1), fun _ => 0, by decide, by decide⟩,
    ⟨by decide, Equiv.refl (Fin 2), ![2, 0], by decide, by decide⟩,
    ⟨by decide, Equiv.refl (Fin 3), fun _ => 1, by decide, by decide⟩,
    ⟨by decide, Equiv.refl (Fin 3), fun _ => 1, by decide, by decide⟩,
    ⟨by decide, (⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ : Fin 4 ≃ Fin 4),
      ![0, 1, 2, 0], by decide, by decide⟩⟩

/-- The plat closure of the cube of the middle generator is not the diagram of the left-handed
trefoil: smoothing every crossing in the first way leaves two circles in the one and three in
the other. -/
theorem platClosure_trefoil_not_iso :
    ¬ (platClosure 2 [(1, true), (1, true), (1, true)]).Iso Example.trefoilLeft := by
  intro h
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 h
  have h1 := h.numCircles_eq fun _ => false
  revert h1
  decide

/-! ### The Whitehead link, and twists of two strands -/

/-- The Whitehead link is a plat closure on four strands. The word `σ₁⁻¹ σ₁⁻¹ σ₀ σ₁⁻¹ σ₁⁻¹` closes
to its standard diagram, with five crossings and two components. Inverting every letter gives
the mirror image of that diagram, which is not the standard diagram: smoothing every crossing in
the first way leaves three circles in the one and four in the other. -/
theorem platClosure_whitehead :
    (platClosure 2 [(1, false), (1, false), (0, true), (1, false), (1, false)]).Iso
        Example.whitehead ∧
      (platClosure 2 [(1, true), (1, true), (0, false), (1, true), (1, true)]).Iso
        Example.whitehead.mirror ∧
      ¬ (platClosure 2 [(1, true), (1, true), (0, false), (1, true), (1, true)]).Iso
        Example.whitehead ∧
      (platClosure 2 [(1, false), (1, false), (0, true), (1, false), (1, false)]).numCrossings =
        5 ∧
      (platClosure 2 [(1, false), (1, false), (0, true), (1, false), (1, false)]).numComponentsB =
        2 ∧
      (platClosure 2 [(1, false), (1, false), (0, true), (1, false), (1, false)]).loops = 0 := by
  refine ⟨⟨by decide, (⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5),
      ![3, 3, 0, 3, 1], by decide, by decide⟩,
    ⟨by decide, (⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩ : Fin 5 ≃ Fin 5),
      ![3, 3, 0, 3, 1], by decide, by decide⟩, fun h => ?_, by decide, by decide, by decide⟩
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 h
  have h1 := h.numCircles_eq fun _ => false
  revert h1
  decide

/-- The `k`-th power of the middle generator on four strands twists the two middle strands `k`
times. Its plat closure has `k` crossings, for every `k`, and for `k = 0, …, 5` it has two
components if `k` is even and one if `k` is odd, as the torus link of type `(2, k)` has. -/
theorem platClosure_twist :
    (∀ k, (platClosure 2 (List.replicate k (1, true))).numCrossings = k) ∧
      (List.range 6).map (fun k => (platClosure 2 (List.replicate k (1, true))).numComponentsB) =
        [2, 1, 2, 1, 2, 1] :=
  ⟨fun k => List.length_replicate, by decide⟩

/-! ### Comparison with the closure that joins each upper end to the lower end below it -/

/-- For the cube of the middle generator on four strands the caps and cups lead each end of
the twist around to the end below it, so the plat closure is the same diagram as the closure of
the cube of the generator on two strands. The two closures of the same word on four strands
differ: the cube of the middle generator closes to a knot as a plat, and to a knot together with
two free circles when each upper end is joined to the lower end below it. -/
theorem platClosure_closureDiagram :
    (platClosure 2 [(1, true), (1, true), (1, true)]).Iso
        (closureDiagram (n := 2) [(0, true), (0, true), (0, true)]) ∧
      (platClosure 2 [(1, true), (1, true), (1, true)]).numComponentsB = 1 ∧
      (closureDiagram (n := 2 * 2) [(1, true), (1, true), (1, true)]).numComponentsB = 3 :=
  ⟨⟨by decide, Equiv.refl (Fin 3), fun _ => 0, by decide, by decide⟩, by decide, by decide⟩

/-! ### Inverse letters and the relations of the braid group -/

/-- Inverting every letter of the cube of the middle generator gives the mirror image of its
plat closure. The two outer generators on four strands commute, and the plat closures of their
two products are the same diagram, with the two crossings exchanged. -/
theorem platClosure_mirror_comm :
    (platClosure 2 [(1, true), (1, true), (1, true)]).mirror.Iso
        (platClosure 2 [(1, false), (1, false), (1, false)]) ∧
      (platClosure 2 [(0, true), (2, false)]).Iso (platClosure 2 [(2, false), (0, true)]) :=
  ⟨⟨by decide, Equiv.refl (Fin 3), fun _ => 0, by decide, by decide⟩,
    ⟨by decide, (Equiv.swap 0 1 : Equiv.Perm (Fin 2)), fun _ => 0, by decide, by decide⟩⟩

/-- A letter followed by its inverse is removed by a second Reidemeister move: the two crossings
bound a face with two sides and the same strand is on top at both. A letter followed by itself
is not removed. The two sides of the relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` between the first two
generators on four strands, and of the relation `σ₁ σ₂⁻¹ σ₁⁻¹ = σ₂⁻¹ σ₁⁻¹ σ₂` that follows from
it, have plat closures that differ by a third Reidemeister move. So on these words the relations
of the braid group change the diagram by moves that keep the link. -/
theorem platClosure_braid_relations :
    (platClosure 2 []).IsOmega2 (platClosure 2 [(1, true), (1, false)]) ∧
      (platClosure 2 [(1, true)]).IsOmega2 (platClosure 2 [(1, true), (0, false), (0, true)]) ∧
      ¬ (platClosure 2 []).IsOmega2 (platClosure 2 [(1, true), (1, true)]) ∧
      (platClosure 2 [(0, true), (1, true), (0, true)]).IsOmega3
        (platClosure 2 [(1, true), (0, true), (1, true)]) ∧
      (platClosure 2 [(0, true), (1, false), (0, false)]).IsOmega3
        (platClosure 2 [(1, false), (0, false), (1, true)]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    Or.inl ⟨((0 : Fin 3), 3), ((1 : Fin 3), 2), ((2 : Fin 3), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, rfl, (Fin.revPerm : Equiv.Perm (Fin 3)),
      fun _ => 0, by decide +kernel, by decide +kernel⟩,
    Or.inl ⟨((0 : Fin 3), 3), ((1 : Fin 3), 2), ((2 : Fin 3), 1), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, rfl, (Fin.revPerm : Equiv.Perm (Fin 3)),
      fun _ => 0, by decide +kernel, by decide +kernel⟩⟩

/-! ### The plat closure as a sliced diagram, and the plat closure of a tangle -/

/-- The plat closure of a sliced tangle diagram with `2 * n` ends above and `2 * n` ends below: a
row of `n` caps is put on top of it and a row of `n` cups below it. -/
def slicedPlat (n : ℕ) (T : List (List Elementary)) : List (List Elementary) :=
  List.replicate n .max :: T ++ [List.replicate n .min]

/-- The sliced diagram of a braid word on `2 * n` strands: one row for each letter `(j, b)`, with
a crossing between the strands `j` and `j + 1` and vertical strands elsewhere. -/
def braidRows (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) : List (List Elementary) :=
  w.map fun x => List.replicate x.1 .id ++
    (if x.2 then Elementary.crossPos else Elementary.crossNeg) ::
      List.replicate (2 * n - 2 - x.1) .id

/-- The plat closure agrees with the picture: for the cube of the middle generator, for a word
with all three generators on four strands and for a word on six strands, the code of the sliced
diagram made of a row of caps, the rows of the word and a row of cups is the plat closure of
the word, crossing by crossing. The same closure is defined for tangles that are not braids: for
a crossing followed by a cup and a cap it gives the diagram of an unknot with one crossing and a
free circle, which is the plat closure of the inverse of the first generator and not of the
generator. -/
theorem platClosure_sliced :
    (Sliced.toPD (slicedPlat 2 (braidRows 2 [(1, true), (1, true), (1, true)]))).Iso
        (platClosure 2 [(1, true), (1, true), (1, true)]) ∧
      (Sliced.toPD (slicedPlat 2 (braidRows 2 [(0, true), (1, false), (2, true), (1, false)]))).Iso
        (platClosure 2 [(0, true), (1, false), (2, true), (1, false)]) ∧
      (Sliced.toPD (slicedPlat 3 (braidRows 3 [(1, true), (3, false), (2, true), (4, true)]))).Iso
        (platClosure 3 [(1, true), (3, false), (2, true), (4, true)]) ∧
      (Sliced.toPD (slicedPlat 2 [[.id, .crossPos, .id], [.min, .id, .id], [.max, .id, .id]])).Iso
        (platClosure 2 [(0, false)]) ∧
      ¬ (Sliced.toPD (slicedPlat 2 [[.id, .crossPos, .id], [.min, .id, .id], [.max, .id, .id]])).Iso
        (platClosure 2 [(0, true)]) :=
  ⟨⟨by decide, (Equiv.refl (Fin 3) : _ ≃ _), fun _ => 3, by decide, by decide⟩,
    ⟨by decide, (Equiv.refl (Fin 4) : _ ≃ _), fun _ => 3, by decide, by decide⟩,
    ⟨by decide, (Equiv.refl (Fin 4) : _ ≃ _), fun _ => 3, by decide, by decide⟩,
    by decide, by decide⟩

/-! ### Orientations and signs of the crossings -/

/-- The orientation of the plat closure of the cube of the middle generator in which both
strands run down through every crossing. -/
def trefoilDown : (platClosure 2 [(1, true), (1, true), (1, true)]).Orientation where
  out d := d.2 == 0 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- The orientation of the plat closure of the cube of the inverse of the middle generator in
which both strands run down through every crossing. -/
def trefoilInvDown : (platClosure 2 [(1, false), (1, false), (1, false)]).Orientation where
  out d := d.2 == 0 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- The orientation of the plat closure of the square of the middle generator in which both
components run down through the crossings. -/
def hopfDown : (platClosure 2 [(1, true), (1, true)]).Orientation where
  out d := d.2 == 0 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- The orientation of the plat closure of the square of the middle generator in which the
component entering the first crossing from the upper left runs down and the other one runs
up. -/
def hopfOpposite : (platClosure 2 [(1, true), (1, true)]).Orientation where
  out d := if d.1.val = 0 then d.2 == 0 || d.2 == 1 else d.2 == 2 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- The orientation of the plat closure of the generator on two strands that runs down from the
upper right to the lower left of the crossing. -/
def kinkOrientation : (platClosure 1 [(0, true)]).Orientation where
  out d := d.2 == 2 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- The orientation of the plat closure of the first generator on four strands: the component
through the crossing runs down from the upper right to the lower left, and the free circle has
the direction `c`. -/
def kinkLoopOrientation (c : Bool) : (platClosure 2 [(0, true)]).Orientation where
  out d := d.2 == 2 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir _ := c

/-- A generator is a positive crossing when both strands run down through it: the three
crossings of the trefoil are positive, and the two crossings of the Hopf link are positive when
both components run down and negative when one of them is reversed. On two strands the strand
comes back up through the crossing, which is therefore negative. -/
theorem platClosure_writhe :
    (platClosure 2 [(1, true), (1, true), (1, true)]).writhe trefoilDown = 3 ∧
      (platClosure 2 [(1, false), (1, false), (1, false)]).writhe trefoilInvDown = -3 ∧
      (platClosure 2 [(1, true), (1, true)]).writhe hopfDown = 2 ∧
      (platClosure 2 [(1, true), (1, true)]).writhe hopfOpposite = -2 ∧
      (platClosure 1 [(0, true)]).writhe kinkOrientation = -1 := by
  decide

/-! ### Jones polynomials of plat closures -/

section Jones

open LaurentPolynomial LinkPoly

/-- The Jones polynomial of an oriented diagram with `p` positive and `m` negative crossings,
from the list `P` of the pairs (number of crossings with the second smoothing, number of
circles) of its states. -/
theorem jones_eq_of_states (D : PD) (o : D.Orientation) (p m : ℕ) (P : Multiset (ℕ × ℕ))
    (hn : D.numCrossings = p + m)
    (hp : (Finset.univ.filter fun c => D.sign o c = 1).card = p)
    (hm : (Finset.univ.filter fun c => D.sign o c = -1).card = m)
    (hP : (Finset.univ.val.map fun s : D.State =>
      ((Finset.univ.filter fun c => s c = true).card, D.numCircles s)) = P) :
    jones D o = (-1) ^ (p + m) * T ((p : ℤ) - 2 * m) *
      (P.map fun q : ℕ × ℕ => (T (q.1 : ℤ) : ℤ[T;T⁻¹]) * (-T 1 - T (-1)) ^ (q.2 - 1)).sum := by
  have hu : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  have hn' : (-1 : ℤ[T;T⁻¹]) ^ D.numCrossings = (-1) ^ (p + m) := by rw [hn]
  rw [jones, jonesAt, hu, IsUnit.unit_spec, hp, hm, hn', ← hP, Multiset.map_map]
  simp only [T_pow, mul_one]
  rw [mul_assoc ((-1) ^ _), ← T_add]
  congr 3
  push_cast
  ring

/-- The plat closure of the empty word on `2(n + 1)` strands is the unlink of `n + 1` components:
its Jones polynomial is `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ n`, whatever the directions of the
circles. For `n = 0` this is the unknot, with Jones polynomial `1`. -/
theorem jones_platClosure_nil (n : ℕ) (o : (platClosure (n + 1) []).Orientation) :
    jones (platClosure (n + 1) []) o = (-T 1 - T (-1)) ^ n := by
  have hl : (platClosure (n + 1) []).loops = n + 1 := by simp [platClosure]
  have : IsEmpty (platClosure (n + 1) []).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have key : ∀ (β : Type) (inst : Fintype β), IsEmpty β → @Fintype.card β inst = 0 :=
    fun β inst h => @Fintype.card_eq_zero β inst h
  have hc : ∀ s : (platClosure (n + 1) []).State,
      (platClosure (n + 1) []).numCircles s = n + 1 := by
    intro s
    have h0 : numCycles ((platClosure (n + 1) []).smoothPerm s * (platClosure (n + 1) []).edgePerm)
        = 0 := key _ _ ⟨fun q => q.inductionOn fun a => isEmptyElim a⟩
    rw [PD.numCircles, h0, hl]
    simp
  have hu : (Finset.univ : Finset (platClosure (n + 1) []).State) = {fun _ => false} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_univ _, fun s _ => funext fun c => isEmptyElim c⟩
  rw [jones_eq_of_states _ o 0 0 {(0, n + 1)} rfl
    (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _))
    (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _))
    (by rw [hu, Finset.singleton_val, Multiset.map_singleton, hc,
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)])]
  simp

/-- Jones polynomials of plat closures, in the variable `t ^ (1 / 2)`. The generator on two
strands closes to a diagram of the unknot, with polynomial `1`; the first generator on four
strands to the unlink of two components, an unknot diagram and a circle without crossings, with
polynomial `-t ^ (1 / 2) - t ^ (-1 / 2)` whatever the direction of the circle. The square of the
middle generator closes to the Hopf link: `-t ^ (1 / 2) - t ^ (5 / 2)` when both components run
down through the crossings, which are then positive, and `-t ^ (-5 / 2) - t ^ (-1 / 2)` when one
component is reversed. The cube of the middle generator closes to the right-handed trefoil, with
polynomial `t + t ^ 3 - t ^ 4`, and the cube of its inverse to the left-handed trefoil, with
polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)`. -/
theorem jones_platClosure :
    jones (platClosure 1 [(0, true)]) kinkOrientation = 1 ∧
      (∀ c, jones (platClosure 2 [(0, true)]) (kinkLoopOrientation c) = -T 1 - T (-1)) ∧
      jones (platClosure 2 [(1, true), (1, true)]) hopfDown = -T 1 - T 5 ∧
      jones (platClosure 2 [(1, true), (1, true)]) hopfOpposite = -T (-5) - T (-1) ∧
      jones (platClosure 2 [(1, true), (1, true), (1, true)]) trefoilDown = T 2 + T 6 - T 8 ∧
      jones (platClosure 2 [(1, false), (1, false), (1, false)]) trefoilInvDown =
        -T (-8) + T (-6) + T (-2) := by
  refine ⟨?_, fun c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [jones_eq_of_states _ _ 0 1 {(0, 1), (1, 2)} rfl (by decide) (by decide) (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [jones_eq_of_states _ _ 0 1 {(0, 2), (1, 3)} rfl (by cases c <;> decide)
      (by cases c <;> decide) (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [jones_eq_of_states _ _ 2 0 {(0, 2), (1, 1), (1, 1), (2, 2)} rfl (by decide) (by decide)
      (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [jones_eq_of_states _ _ 0 2 {(0, 2), (1, 1), (1, 1), (2, 2)} rfl (by decide) (by decide)
      (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [jones_eq_of_states _ _ 3 0 {(0, 2), (1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (2, 2), (3, 3)}
      rfl (by decide) (by decide) (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel
  · rw [jones_eq_of_states _ _ 0 3 {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)}
      rfl (by decide) (by decide) (by decide)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
      mul_neg, ← T_add, mul_one, neg_neg, T_zero]
    abel

end Jones

/-! ### The arcs pair the ends of the crossings, for every word -/

section Strands

variable {n : ℕ} (w : List (Fin (2 * n - 1) × Bool))

/-- The finite set of half-edges of the plat closure of `w`: lines `0, …, w.length`, positions
`0, …, 2n - 1`, and the two sides of each line. -/
def platHalfEdges : Finset (ℕ × ℕ × Bool) :=
  Finset.range (w.length + 1) ×ˢ Finset.range (2 * n) ×ˢ Finset.univ

/-- For every word and every end `e` of a crossing, the strand that leaves `e` arrives at an
end of a crossing of the word, different from `e`, and the strand that leaves that end arrives
at `e`: following the strands exchanges the ends of the crossings in pairs. This is the
condition tested in `Braid.platEdge`.

The proof walks through the half-edges of the plat closure, of which there are
`4n (w.length + 1)`, the number of steps allowed in `Braid.platStrand`: passing to the other
side of a line and running along a vertical segment, a cap or a cup are involutions of the
half-edges without fixed points, a piece of strand that does not begin at an end of a crossing
does not end at one, and the four ends of the crossing of a letter are recovered from their
half-edges by `Braid.platSlot`. -/
theorem platStrand_spec (e : Fin w.length × ZMod 4) :
    ∃ h : (platStrand w e).1 < w.length,
      platStrand w (⟨(platStrand w e).1, h⟩, (platStrand w e).2) = (e.1.val, e.2) ∧
        platStrand w e ≠ (e.1.val, e.2) := by
  -- the half-edges
  have hmem : ∀ x : ℕ × ℕ × Bool, x ∈ platHalfEdges w ↔ x.1 ≤ w.length ∧ x.2.1 < 2 * n :=
    fun x => by simp [platHalfEdges]
  have hcard : (platHalfEdges w).card = 4 * n * (w.length + 1) := by
    simp [platHalfEdges]
    ring
  -- the partner of a position
  have hmate : ∀ p : ℕ,
      platMate (platMate p) = p ∧ platMate p ≠ p ∧ (p < 2 * n → platMate p < 2 * n) := by
    intro p
    unfold platMate
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  -- the other side of a line
  have hflip : ∀ x : ℕ × ℕ × Bool,
      (x ∈ platHalfEdges w → platFlip x ∈ platHalfEdges w) ∧ platFlip (platFlip x) = x ∧
        platFlip x ≠ x := by
    rintro ⟨l, p, s⟩
    refine ⟨fun hx => ?_, by simp [platFlip], by simp [platFlip]⟩
    rw [hmem] at hx ⊢
    exact hx
  -- vertical segments, caps and cups
  have hacross : ∀ x ∈ platHalfEdges w,
      platAcross w x ∈ platHalfEdges w ∧ platAcross w x ≠ x ∧
        (platIsDart w x = false →
          platAcross w (platAcross w x) = x ∧ platIsDart w (platAcross w x) = false) := by
    rintro ⟨l, p, s⟩ hx
    rw [hmem] at hx
    obtain ⟨h1, h2⟩ := hx
    simp only at h1 h2
    have hm := hmate p
    have hnone : ∀ q : ℕ, platTouches w w.length q = false := fun q => by
      simp [platTouches]
    cases s
    · by_cases h : 0 < l
      · have e : platAcross w (l, p, false) = (l - 1, p, true) := by simp [platAcross, h]
        have h' : l - 1 < w.length := by omega
        have hl : l - 1 + 1 = l := by omega
        rw [e]
        refine ⟨(hmem _).2 ⟨by simp only; omega, h2⟩, by simp, fun hd => ⟨?_, ?_⟩⟩
        · simp [platAcross, h', hl]
        · have hl0 : (l != 0) = true := by simp; omega
          simpa [platIsDart, hl0] using hd
      · have hl : l = 0 := by omega
        subst hl
        have e : platAcross w (0, p, false) = (0, platMate p, false) := by simp [platAcross]
        rw [e]
        refine ⟨(hmem _).2 ⟨h1, hm.2.2 h2⟩, by simp [hm.2.1], fun _ => ⟨?_, ?_⟩⟩
        · simp [platAcross, hm.1]
        · simp [platIsDart]
    · by_cases h : l < w.length
      · have e : platAcross w (l, p, true) = (l + 1, p, false) := by simp [platAcross, h]
        rw [e]
        refine ⟨(hmem _).2 ⟨by simp only; omega, h2⟩, by simp, fun hd => ⟨?_, ?_⟩⟩
        · simp [platAcross]
        · simpa [platIsDart] using hd
      · have hl : l = w.length := by omega
        subst hl
        have e : platAcross w (w.length, p, true) = (w.length, platMate p, true) := by
          simp [platAcross]
        rw [e]
        refine ⟨(hmem _).2 ⟨h1, hm.2.2 h2⟩, by simp [hm.2.1], fun _ => ⟨?_, ?_⟩⟩
        · simp [platAcross, hm.1]
        · simpa [platIsDart] using hnone _
  -- the four ends of the crossing of a letter
  have d0 : ∀ j : Fin w.length, platDart w (j, 0) = (j.val + 1, (w.get j).1.val + 1, false) :=
    fun _ => rfl
  have d1 : ∀ j : Fin w.length, platDart w (j, 1) = (j.val, (w.get j).1.val + 1, true) :=
    fun _ => rfl
  have d2 : ∀ j : Fin w.length, platDart w (j, 2) = (j.val, (w.get j).1.val, true) :=
    fun _ => rfl
  have d3 : ∀ j : Fin w.length, platDart w (j, 3) = (j.val + 1, (w.get j).1.val, false) :=
    fun _ => rfl
  have hdart : ∀ (j : Fin w.length) (s : ZMod 4),
      platDart w (j, s) ∈ platHalfEdges w ∧ platIsDart w (platDart w (j, s)) = true ∧
        platSlot w (platDart w (j, s)) = (j.val, s) := by
    intro j s
    have hi : (w.get j).1.val + 1 < 2 * n := by have := (w.get j).1.isLt; omega
    have h4 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by revert s; decide
    have hj : w[j.val]? = some (w.get j) := List.getElem?_eq_getElem j.isLt
    have hlt := j.isLt
    rw [hmem]
    rcases h4 with rfl | rfl | rfl | rfl
    · rw [d0]
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
      · simp only [platIsDart, platTouches, Nat.add_sub_cancel, hj]
        simp
      · simp only [platSlot, Nat.add_sub_cancel, hj, Option.map_some]
        simp
    · rw [d1]
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
      · simp only [platIsDart, platTouches, hj]
        simp
      · simp only [platSlot, hj, Option.map_some]
        simp
    · rw [d2]
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
      · simp only [platIsDart, platTouches, hj]
        simp
      · simp only [platSlot, hj, Option.map_some]
        simp
    · rw [d3]
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ?_, ?_⟩
      · simp only [platIsDart, platTouches, Nat.add_sub_cancel, hj]
        simp
      · simp only [platSlot, Nat.add_sub_cancel, hj, Option.map_some]
        simp
  -- an end of a crossing is the end of a letter that `platSlot` names
  have hslot : ∀ x : ℕ × ℕ × Bool, platIsDart w x = true →
      ∃ h : (platSlot w x).1 < w.length,
        platDart w (⟨(platSlot w x).1, h⟩, (platSlot w x).2) = x := by
    rintro ⟨l, p, s⟩ hd
    cases s
    · simp only [platIsDart, Bool.and_eq_true, platTouches] at hd
      obtain ⟨hl, hd⟩ := hd
      have hlt : l - 1 < w.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hd
        simp at hd
      have hl' : l - 1 + 1 = l := by
        have : l ≠ 0 := by simpa using hl
        omega
      have hg : w[l - 1]? = some (w.get ⟨l - 1, hlt⟩) := List.getElem?_eq_getElem hlt
      refine ⟨hlt, ?_⟩
      rw [hg] at hd
      simp only [Bool.or_eq_true, beq_iff_eq] at hd
      rcases hd with h | h
      · subst h
        have e : platSlot w (l, (w.get ⟨l - 1, hlt⟩).1.val, false) = (l - 1, 3) := by
          simp only [platSlot, hg, Option.map_some, if_true]
        simp only [e]
        rw [d3, hl']
      · subst h
        have hne : (w.get ⟨l - 1, hlt⟩).1.val ≠ (w.get ⟨l - 1, hlt⟩).1.val + 1 := by omega
        have e : platSlot w (l, (w.get ⟨l - 1, hlt⟩).1.val + 1, false) = (l - 1, 0) := by
          simp only [platSlot, hg, Option.map_some, Option.some.injEq, hne, if_false]
        simp only [e]
        rw [d0, hl']
    · simp only [platIsDart, platTouches] at hd
      have hlt : l < w.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hd
        simp at hd
      have hg : w[l]? = some (w.get ⟨l, hlt⟩) := List.getElem?_eq_getElem hlt
      refine ⟨hlt, ?_⟩
      rw [hg] at hd
      simp only [Bool.or_eq_true, beq_iff_eq] at hd
      rcases hd with h | h
      · subst h
        have e : platSlot w (l, (w.get ⟨l, hlt⟩).1.val, true) = (l, 2) := by
          simp only [platSlot, hg, Option.map_some, if_true]
        simp only [e]
        rw [d2]
      · subst h
        have hne : (w.get ⟨l, hlt⟩).1.val ≠ (w.get ⟨l, hlt⟩).1.val + 1 := by omega
        have e : platSlot w (l, (w.get ⟨l, hlt⟩).1.val + 1, true) = (l, 1) := by
          simp only [platSlot, hg, Option.map_some, Option.some.injEq, hne, if_false]
        simp only [e]
        rw [d1]
  -- the walk from an end of a crossing
  have hF0 : ∀ x, follow platFlip (platAcross w) (platIsDart w) 0 x = x := fun _ => rfl
  have hFs : ∀ k x, follow platFlip (platAcross w) (platIsDart w) (k + 1) x =
      if platIsDart w x = true then x
      else follow platFlip (platAcross w) (platIsDart w) k (platFlip (platAcross w x)) :=
    fun _ _ => rfl
  have hN : (platHalfEdges w).card ≤ 4 * n * (w.length + 1) := hcard.le
  have a1 : ∀ x ∈ platHalfEdges w, platFlip x ∈ platHalfEdges w := fun x h => (hflip x).1 h
  have a2 : ∀ x ∈ platHalfEdges w, platAcross w x ∈ platHalfEdges w :=
    fun x h => (hacross x h).1
  have a3 : ∀ x ∈ platHalfEdges w, platFlip (platFlip x) = x := fun x _ => (hflip x).2.1
  have a4 : ∀ x ∈ platHalfEdges w, platFlip x ≠ x := fun x _ => (hflip x).2.2
  have a5 : ∀ x ∈ platHalfEdges w, platIsDart w x = false → platAcross w (platAcross w x) = x :=
    fun x h hx => ((hacross x h).2.2 hx).1
  have a6 : ∀ x ∈ platHalfEdges w, platIsDart w x = false → platAcross w x ≠ x :=
    fun x h _ => (hacross x h).2.1
  have a7 : ∀ x ∈ platHalfEdges w, platIsDart w x = false →
      platIsDart w (platAcross w x) = false :=
    fun x h hx => ((hacross x h).2.2 hx).2
  have hd := (hdart e.1 e.2).1
  have hdd := (hdart e.1 e.2).2.1
  have h1 := (strandWalk_isDart hF0 hFs a1 a2 a3 a5 a7 hd hdd hN).1
  have h3 := strandWalk_ne hF0 hFs a1 a2 a3 a4 a5 a6 a7 hd hdd hN
  have h4 := strandWalk_strandWalk hF0 hFs a1 a2 a3 a5 a7 hd hdd hN
  obtain ⟨hlt, hds⟩ := hslot _ h1
  refine ⟨hlt, ?_, ?_⟩
  · have e1 : platStrand w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) =
        platSlot w (follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
          (platFlip (platDart w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2)))) := rfl
    rw [e1]
    have e2 : platDart w (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) =
        follow platFlip (platAcross w) (platIsDart w) (4 * n * (w.length + 1))
          (platFlip (platDart w e)) := hds
    rw [e2, h4]
    exact (hdart e.1 e.2).2.2
  · intro h
    apply h3
    rw [← hds]
    have h5 : (platStrand w e).1 = e.1.val := congrArg Prod.fst h
    have h6 : (platStrand w e).2 = e.2 := congrArg Prod.snd h
    have e3 : (⟨(platStrand w e).1, hlt⟩, (platStrand w e).2) = e := Prod.ext (Fin.ext h5) h6
    exact congrArg (platDart w) e3

/-- For every word, the arcs of the plat closure are found by following the strands: the
second branch of `Braid.platEdge` is never taken. -/
theorem platClosure_edge (d : Fin w.length × ZMod 4) :
    ((platClosure n w).edge d).1.val = (platStrand w d).1 ∧
      ((platClosure n w).edge d).2 = (platStrand w d).2 := by
  have h : (platClosure n w).edge d =
      (⟨(platStrand w d).1, (platStrand_spec w d).elim fun hlt _ => hlt⟩, (platStrand w d).2) :=
    dif_pos (platStrand_spec w)
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The crossings of the plat closure are the letters of the word, in their order, and at the
crossing of a letter the strand through the upper right and the lower left end is the
overcrossing exactly when the letter is a generator. -/
theorem platClosure_crossings (c : Fin w.length) :
    (platClosure n w).numCrossings = w.length ∧
      (platClosure n w).isOver (c, 1) = (w.get c).2 ∧
      (platClosure n w).isOver (c, 3) = (w.get c).2 ∧
      (platClosure n w).isOver (c, 0) = !(w.get c).2 ∧
      (platClosure n w).isOver (c, 2) = !(w.get c).2 := by
  have key : ∀ t : Bool,
      (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == t) = t ∧
      (decide ((3 : ZMod 4) = 1 ∨ (3 : ZMod 4) = 3) == t) = t ∧
      (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == t) = !t ∧
      (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == t) = !t := by decide
  exact ⟨rfl, (key _).1, (key _).2.1, (key _).2.2.1, (key _).2.2.2⟩

end Strands

end PlatSanity

end Braid

namespace Braid

namespace PlatSanity

open Diagram

/-! ### Words of the same braid -/

/-- The three changes of a braid word that generate the equality of braids, made at any place of
a word on `2n` strands, for every `n`. Removing a letter followed by its inverse changes the plat
closure by a second Reidemeister move; exchanging two far generators, of either sign, relabels
it; and replacing `σ i σ j σ i` by `σ j σ i σ j`, where `j = i + 1`, changes it by a third
Reidemeister move. -/
theorem platClosure_word_moves (n : ℕ) :
    (∀ (u v : List (Fin (2 * n - 1) × Bool)) (i : Fin (2 * n - 1)) (b : Bool),
        (platClosure n (u ++ v)).IsOmega2 (platClosure n (u ++ (i, b) :: (i, !b) :: v))) ∧
      (∀ (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1)) (a b : Bool),
        i.val + 2 ≤ j.val →
          (platClosure n (u ++ (i, a) :: (j, b) :: v)).Iso
            (platClosure n (u ++ (j, b) :: (i, a) :: v))) ∧
      ∀ (u v : List (Fin (2 * n - 1) × Bool)) (i j : Fin (2 * n - 1)), i.val + 1 = j.val →
        (platClosure n (u ++ (i, true) :: (j, true) :: (i, true) :: v)).IsOmega3
          (platClosure n (u ++ (j, true) :: (i, true) :: (j, true) :: v)) :=
  ⟨platClosure_isOmega2_cancel, platClosure_iso_comm, platClosure_isOmega3_braid⟩

/-- Two words that represent the same braid of the braid group on `2n` strands have plat closures
that differ by a finite sequence of relabellings and Reidemeister moves: up to these moves the
plat closure depends on the braid only, not on the word chosen for it. -/
theorem platClosure_same_braid {n : ℕ} {w w' : List (Fin (2 * n - 1) × Bool)}
    (h : BraidGroup.mk (2 * n) (FreeGroup.mk w) = BraidGroup.mk (2 * n) (FreeGroup.mk w')) :
    (platClosure n w).ReidemeisterEquivalent (platClosure n w') :=
  platClosure_reidemeisterEquivalent_of_mk_eq h

end PlatSanity

end Braid

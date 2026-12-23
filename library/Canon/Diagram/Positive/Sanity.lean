/-
Tests for positive diagrams.
-/
import Canon.Diagram.Positive
import Canon.Diagram.Witnesses.Standard
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.LinkPoly.JonesPositive
import Mathlib.Tactic

namespace Diagram

namespace PD

namespace PositiveSanity

open Example

/-! ### Examples -/

/-- The standard diagram of the right-handed trefoil is positive. -/
theorem isPositive_trefoilRight : trefoilRight.IsPositive trefoilRightOrientation := by decide

/-- The standard diagram of the right-handed trefoil is positive for its other orientation
too. -/
theorem isPositive_trefoilRight_rev : trefoilRight.IsPositive trefoilRightOrientationRev := by
  decide

/-- The standard diagram of the left-handed trefoil is not positive, whichever way it is
oriented: all of its crossings are negative. -/
theorem not_isPositive_trefoilLeft :
    ¬ trefoilLeft.IsPositive trefoilLeftOrientation ∧
      ¬ trefoilLeft.IsPositive trefoilLeftOrientationRev := by
  decide

/-- The standard diagram of the knot `8_19` is positive. -/
theorem isPositive_knot819 : knot819.IsPositive knot819Orientation := by decide

/-- The standard diagram of the figure-eight knot, which has two positive and two negative
crossings, is not positive. -/
theorem not_isPositive_figureEight : ¬ figureEight.IsPositive figureEightOrientation := by decide

/-- The Hopf link diagram is positive when its two components are oriented so that both
crossings are positive. -/
theorem isPositive_hopf : hopf.IsPositive hopfOrientation := by decide

/-- Reversing one component of the positive Hopf link diagram gives a diagram that is not
positive. -/
theorem not_isPositive_hopfNeg : ¬ hopf.IsPositive hopfOrientationNeg := by decide

/-- The diagram of the unknot with one positive crossing is positive. -/
theorem isPositive_kink : kink.IsPositive kinkOrientation := by decide

/-- The diagram of the unknot with one negative crossing is not positive. -/
theorem not_isPositive_kinkNeg : ¬ kinkNeg.IsPositive kinkNegOrientation := by decide

/-- The diagram of the unknot with one positive and one negative crossing is not positive. -/
theorem not_isPositive_twoCrossingUnknot :
    ¬ twoCrossingUnknot.IsPositive twoCrossingUnknotOrientation := by decide

/-- A diagram without crossings is positive. -/
theorem isPositive_unlink (k : ℕ) (dir : Fin k → Bool) :
    (unlink k).IsPositive (unlinkOrientation k dir) := fun c => c.elim0

/-! ### Characterisations -/

/-- An oriented diagram is positive exactly when its writhe equals its number of crossings. -/
theorem isPositive_iff_writhe (D : PD) (o : D.Orientation) :
    D.IsPositive o ↔ D.writhe o = D.numCrossings := by
  have hle : ∀ c : D.Crossing, D.sign o c ≤ 1 := by
    intro c
    rcases D.sign_eq_one_or o c with h | h <;> rw [h]
    norm_num
  constructor
  · intro h
    unfold writhe
    rw [Finset.sum_congr rfl fun c _ => h c]
    simp
  · intro h c
    by_contra hc
    have hlt : D.sign o c < 1 := lt_of_le_of_ne (hle c) hc
    have h1 : ∑ c : D.Crossing, D.sign o c < ∑ _c : D.Crossing, (1 : ℤ) :=
      Finset.sum_lt_sum (fun c _ => hle c) ⟨c, Finset.mem_univ c, hlt⟩
    have h2 : ∑ _c : D.Crossing, (1 : ℤ) = D.numCrossings := by simp
    unfold writhe at h
    omega

/-- An oriented diagram is positive exactly when the `A`-smoothing of every crossing respects the
orientation, joining each end at which a strand arrives to an end at which a strand leaves: the
oriented resolution of a positive diagram is its all-`A` state. -/
theorem isPositive_iff_out_smooth (D : PD) (o : D.Orientation) :
    D.IsPositive o ↔ ∀ d : D.Dart, o.out (D.smooth (fun _ => false) d) = !o.out d := by
  constructor
  · rintro h ⟨c, i⟩
    exact (D.sign_eq_one_iff o c).1 (h c) i
  · intro h c
    exact (D.sign_eq_one_iff o c).2 fun i => h (c, i)

/-- At every crossing of a positive diagram the direction of the under strand is that of the
over strand turned counterclockwise by a quarter turn: if the over strand leaves the crossing at
a dart, the under strand leaves it at the next dart counterclockwise. -/
theorem IsPositive.out_rot {D : PD} {o : D.Orientation} (h : D.IsPositive o) (d : D.Dart)
    (hd : D.isOver d = true) : o.out (D.rot d) = o.out d := by
  obtain ⟨c, i⟩ := d
  have h1 := (D.sign_eq_one_iff o c).1 (h c) (i + 1)
  have hov : D.isOver (c, i + 1) = false := by rw [D.isOver_rot c i, hd]; rfl
  have hs : D.smooth (fun _ => false) (c, i + 1) = (c, i + 1 + 1) := if_pos hov
  rw [hs] at h1
  have h2 := o.out_opp (c, i)
  have e : ((c, i + 1 + 1) : D.Dart) = D.opp (c, i) := by
    show ((c, i + 1 + 1) : D.Dart) = (c, i + 2)
    rw [add_assoc]; rfl
  rw [e, h2] at h1
  show o.out (c, i + 1) = o.out (c, i)
  revert h1
  cases o.out (c, i + 1) <;> cases o.out (c, i) <;> simp

/-- In the standard diagram of the left-handed trefoil, on the contrary, the under strand leaves
every crossing at the dart before the one at which the over strand leaves. -/
theorem out_rot_trefoilLeft (d : trefoilLeft.Dart) (hd : trefoilLeft.isOver d = true) :
    trefoilLeftOrientation.out (trefoilLeft.rot d) = !trefoilLeftOrientation.out d := by
  revert d; decide

/-! ### Reversal, mirror image, relabelling -/

/-- The orientation with every component reversed. -/
def rev {D : PD} (o : D.Orientation) : D.Orientation where
  out d := !o.out d
  out_edge d := by rw [o.out_edge]
  out_opp d := by rw [o.out_opp]
  loopDir i := !o.loopDir i

/-- Reversing every component does not change the local writhe of a crossing. -/
theorem sign_rev (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.sign (rev o) c = D.sign o c := by
  have key : ∀ x y v : Bool, (if (((!x) == (!y)) != v) = true then (1 : ℤ) else -1) =
      if ((x == y) != v) = true then (1 : ℤ) else -1 := by decide
  exact key _ _ _

/-- A diagram is positive exactly when the diagram with every component reversed is. -/
theorem isPositive_rev (D : PD) (o : D.Orientation) : D.IsPositive (rev o) ↔ D.IsPositive o := by
  unfold IsPositive
  simp only [sign_rev]

/-- On a diagram of a knot, a code with one component, positivity does not depend on the
orientation: the two orientations of the diagram give every crossing the same sign.  For a link
with several components the orientation matters, as the two orientations of the Hopf link diagram
above show. -/
theorem isPositive_iff_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1)
    (o o' : D.Orientation) : D.IsPositive o ↔ D.IsPositive o' := by
  unfold IsPositive
  simp only [D.sign_eq_of_numComponents_eq_one h o o']

/-- The Jones polynomial of a positive diagram of a knot has no negative power of `t ^ (1 / 2)`:
it is a polynomial in that variable. -/
theorem exists_jones_eq_toLaurent_of_isPositive (D : PD) (o : D.Orientation)
    (h1 : D.numComponentsB = 1) (h : D.IsPositive o) :
    ∃ q : Polynomial ℤ, LinkPoly.jones D o = Polynomial.toLaurent q :=
  LinkPoly.exists_jones_eq_toLaurent o h1 h

/-- The mirror image of a positive diagram with at least one crossing is not positive. -/
theorem not_isPositive_mirror (D : PD) (o : D.Orientation) (o' : D.mirror.Orientation)
    (ho : o'.out = o.out) (h : D.IsPositive o) (hc : 0 < D.numCrossings) :
    ¬ D.mirror.IsPositive o' := by
  intro h'
  let c : D.Crossing := ⟨0, hc⟩
  have key : ∀ x y v : Bool, (if ((x == y) != !v) = true then (1 : ℤ) else -1) =
      -(if ((x == y) != v) = true then (1 : ℤ) else -1) := by decide
  have e : D.mirror.sign o' c =
      if ((o'.out (c, 0) == o'.out (c, 1)) != !D.oddOver c) = true then (1 : ℤ) else -1 := rfl
  have h1 : D.mirror.sign o' c = -D.sign o c := by
    rw [e, ho]
    exact key _ _ _
  have h2 : D.mirror.sign o' c = 1 := h' c
  rw [h c] at h1
  omega

/-- Positivity does not depend on the labelling of the crossings and darts. -/
theorem isPositive_mapOrientation {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) (o : D.Orientation) :
    D'.IsPositive (h.mapOrientation o) ↔ D.IsPositive o := by
  constructor
  · intro hp c
    rw [← h.sign_mapOrientation o c]
    exact hp (e c)
  · intro hp c'
    obtain ⟨c, rfl⟩ := e.surjective c'
    rw [h.sign_mapOrientation o c]
    exact hp c

/-- Changing a crossing of a positive diagram gives a diagram that is not positive. -/
theorem not_isPositive_crossingChange_knot819 (c : knot819.Crossing) :
    ¬ (knot819.crossingChange c).IsPositive
      ⟨knot819Orientation.out, knot819Orientation.out_edge, knot819Orientation.out_opp,
        knot819Orientation.loopDir⟩ := by
  revert c; decide

/-! ### Closed braids -/

/-- With the strands directed down the braid, the crossing of a letter of a closed braid word has
local writhe `+1` when the letter is a generator and `-1` when it is the inverse of one. -/
theorem sign_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (Braid.closureDiagram w).sign (Braid.closureOrientation w) j =
      if (w.get j).2 then 1 else -1 := by
  have h3 : (Braid.closureDiagram w).oddOver j = (w.get j).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2) = (w.get j).2
    cases (w.get j).2 <;> decide
  change (if ((true == false) != (Braid.closureDiagram w).oddOver j) = true then (1 : ℤ)
    else -1) = _
  rw [h3]
  cases (w.get j).2 <;> rfl

/-- The closure of a braid word, directed down the braid, is a positive diagram exactly when the
word is positive: all of its letters are generators and none is the inverse of a generator. -/
theorem isPositive_closureDiagram_iff {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Braid.closureDiagram w).IsPositive (Braid.closureOrientation w) ↔ ∀ a ∈ w, a.2 = true := by
  constructor
  · intro h a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
    have h1 := h j
    rw [sign_closureDiagram] at h1
    by_contra hb
    rw [if_neg hb] at h1
    omega
  · intro h j
    exact (sign_closureDiagram w j).trans (if_pos (h _ (List.get_mem w j)))

/-- The braid word `(σ₁ σ₂ ⋯ σₚ₋₁)^q` on `p` strands, whose closure is the torus link of type
`(p, q)`. -/
def torusWord (p q : ℕ) : List (Fin (p - 1) × Bool) :=
  (List.replicate q ((List.finRange (p - 1)).map fun i => (i, true))).flatten

/-- The closed braid diagrams of the torus links, directed down the braid, are positive. -/
theorem isPositive_closureDiagram_torusWord (p q : ℕ) :
    (Braid.closureDiagram (torusWord p q)).IsPositive
      (Braid.closureOrientation (torusWord p q)) := by
  rw [isPositive_closureDiagram_iff]
  intro a ha
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
  rw [List.eq_of_mem_replicate hl] at hal
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hal
  rfl

/-- The closure of the braid word `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` on three strands, a diagram of the
figure-eight knot, is not positive. -/
theorem not_isPositive_closureDiagram :
    ¬ (Braid.closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false)]).IsPositive
      (Braid.closureOrientation _) := by
  rw [isPositive_closureDiagram_iff]
  decide

end PositiveSanity

end PD

end Diagram

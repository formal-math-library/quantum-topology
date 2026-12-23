import Canon.Braid.ClosureDiagram
import Canon.Diagram.Linking
import Canon.Diagram.ReidemeisterEquivalence.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Knot.DoubleTwist
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Diagram.ConjPlanar
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.ModifiedTrace.ColoredUnit
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.RibbonDiagram.LinkCode
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the closure of a braid word as a link diagram

Closed braid diagrams of short words are computed and compared with the standard diagrams of the
unknot, the Hopf link, the two trefoils, the figure-eight knot, the knots `5_1` and `5_2`, the
Whitehead link and the knot `8_19`, and the general facts about closures of braids are recorded.

* Values: crossings, components without crossings, components, planarity, arcs, writhe, linking
  number and Kauffman bracket of the closures of short words.
* Relabellings: the closures of these words are the standard diagrams `Diagram.Example.kink`,
  `Diagram.Example.hopf`, `Diagram.Example.trefoilRight`, `Diagram.Example.trefoilLeft`,
  `Diagram.Example.figureEight`, `Diagram.Example.whitehead` and `Diagram.Example.knot819`, and
  the closure of the fifth power of the generator on two strands is the 2-bridge diagram
  `Diagram.twoBridge [5]` of the knot `5_1`.
* The knot `5_2`: the closure of `σ₀³ σ₁ σ₀⁻¹ σ₁` has six crossings; two third Reidemeister moves
  and the removal of a curl turn it into the diagram with five crossings of the twist knot
  `J(2, -3)`, `Knot.doubleTwistDiagram 2 (-3)`.
* Which strands a letter crosses: the arcs of the closure of `σ₀ σ₁` on three strands, and the
  closure of `σ₀ σ₂ σ₀ σ₂` on four strands, two Hopf links that are not linked with each other.
* Words of one braid and Markov moves, on examples: exchanging two far letters, moving the first
  letter to the end and passing to the other side of the braid relation only relabel the closure;
  a generator followed by its inverse closes to a diagram with the bracket of two circles; a new
  strand with a new generator adds a curl.
* Components without crossings run counterclockwise, against the circle that a cap closes above a
  cup.
* General facts: the closure of the empty word on `n` strands is `n` circles; the closure of a
  word is planar and has as many components as the permutation of its braid has cycles; with the
  strands directed down the braid a generator is a positive crossing, and the writhe is the
  exponent sum.
* The torus links of type `(2, k)`: the closure of the `k`-th power of the generator on two
  strands has `k` crossings and writhe `k`, and it is a knot exactly when `k` is odd.
* The torus words `(σ₀ σ₁ ⋯ σ_{q-2}) ^ p` on `q` strands: for `p` and `q` coprime the closure is
  a diagram of the torus knot `T(p, q)`, with one component; the closure of `(σ₀ σ₁)⁴` is a knot
  with eight crossings, and that of `(σ₀ σ₁)³` has three components, any two with linking number
  `1`.
* The closure of a braid: the closures of `u ++ v` and `v ++ u` differ by a relabelling, the
  closures of two words of one braid by relabellings and Reidemeister moves, and so do the
  closures of Markov equivalent braids, with the directions of the strands kept.
* The closed braid in space: the closure diagram of a word, directed along the braid, is a
  diagram of every closed braid of the word (`Braid.IsClosedBraid`), and a link that is a closure
  of a braid (`Braid.IsClosure`) has the closure diagram of a word of the braid as a diagram. Seen
  from above, the strands of the closed braid travel counterclockwise about the axis, through the
  letters in their order, and the closure diagram has no other direction with this property.
* What it is not: the closures of the cube of the generator on two strands and of the cube of its
  inverse are different diagrams, not related by Reidemeister moves, and neither the closure of
  the cube nor that of the square of the generator is related to circles without crossings; the
  square of the generator does not close to a knot.
-/

namespace Braid

namespace ClosureDiagramSanity

open Diagram LaurentPolynomial

open scoped Manifold

variable {n : ℕ}

/-- The empty word on one strand. -/
def unknotWord : List (Fin (1 - 1) × Bool) := []

/-- The empty word on three strands. -/
def unlinkWord : List (Fin (3 - 1) × Bool) := []

/-- The generator on two strands. -/
def kinkWord : List (Fin (2 - 1) × Bool) := [(0, true)]

/-- The first generator on three strands. -/
def splitWord : List (Fin (3 - 1) × Bool) := [(0, true)]

/-- The square of the generator on two strands. -/
def hopfWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

/-- The cube of the generator on two strands. -/
def trefoilWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]

/-- The cube of the inverse of the generator on two strands. -/
def leftTrefoilWord : List (Fin (2 - 1) × Bool) := [(0, false), (0, false), (0, false)]

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands. -/
def figureEightWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, false), (0, true), (1, false)]

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻²` on three strands. -/
def whiteheadWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false), (1, false)]

/-- The word `σ₀³ σ₁² σ₀² σ₁` on three strands. -/
def knot819Word : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (1, true), (1, true), (0, true), (0, true), (1, true)]

/-- The fifth power of the generator on two strands. -/
def fiveOneWord : List (Fin (2 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (0, true), (0, true)]

/-- The word `σ₀³ σ₁ σ₀⁻¹ σ₁` on three strands. -/
def fiveTwoWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (0, true), (0, true), (1, true), (0, false), (1, true)]

/-- The word `σ₀ σ₁` on three strands. -/
def twoCurlsWord : List (Fin (3 - 1) × Bool) := [(0, true), (1, true)]

/-- The word `σ₀ σ₂ σ₀ σ₂` on four strands. -/
def twoHopfWord : List (Fin (4 - 1) × Bool) := [(0, true), (2, true), (0, true), (2, true)]

/-- The torus word `(σ₀ σ₁ ⋯ σ_{q-2}) ^ p` on `q` strands. -/
def torusWord (p q : ℕ) : List (Fin (q - 1) × Bool) :=
  (List.replicate p ((List.finRange (q - 1)).map fun i => (i, true))).flatten

/-! ### The empty word -/

/-- The closure of the empty word on one strand is a single circle without crossings. -/
theorem closureDiagram_unknotWord :
    (closureDiagram unknotWord).numCrossings = 0 ∧ (closureDiagram unknotWord).loops = 1 ∧
      (closureDiagram unknotWord).numComponentsB = 1 := by
  decide

/-- The closure of the empty word on three strands consists of three circles. -/
theorem closureDiagram_unlinkWord :
    (closureDiagram unlinkWord).numCrossings = 0 ∧ (closureDiagram unlinkWord).loops = 3 ∧
      (closureDiagram unlinkWord).numComponentsB = 3 := by
  decide

/-- The closure of the empty word on `n` strands has no crossings and consists of `n` circles. -/
theorem closureDiagram_nil :
    (closureDiagram ([] : List (Fin (n - 1) × Bool))).numCrossings = 0 ∧
      (closureDiagram ([] : List (Fin (n - 1) × Bool))).loops = n ∧
      (closureDiagram ([] : List (Fin (n - 1) × Bool))).numComponentsB = n := by
  have hloops : (closureDiagram ([] : List (Fin (n - 1) × Bool))).loops = n := by
    simp [closureDiagram]
  refine ⟨rfl, hloops, ?_⟩
  have hempty : IsEmpty (closureDiagram ([] : List (Fin (n - 1) × Bool))).Dart :=
    inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
  rw [PD.numComponentsB, numCycles_eq_natCard, hloops, Nat.card_of_isEmpty]
  simp

/-- The circles without crossings of a closed braid run counterclockwise, as its other strands do:
their direction is opposite to that of the circle that a cap closes above a cup, which is run
through clockwise. -/
theorem loopDir_closureOrientation (w : List (Fin (n - 1) × Bool))
    (i : Fin (closureDiagram w).loops) :
    let row := RibbonDiagramB.draw (RibbonDiagramB.cup (⟨true⟩ : ModifiedTrace.ColoredUnit ℤ)) []
      (0, [], fun x => x, [], true)
    ∃ x ∈ (RibbonDiagramB.draw (RibbonDiagramB.cap (⟨true⟩ : ModifiedTrace.ColoredUnit ℤ))
        row.1 row.2).2.toCode (fun _ => by decide),
      x.1.loops = 1 ∧ ∀ j, x.2.1.loopDir j = !(closureOrientation w).loopDir i := by
  rw [show (closureOrientation w).loopDir i = true from rfl]
  decide +kernel

/-! ### One and two crossings -/

/-- The closure of the generator on two strands is the diagram of the unknot with one positive
crossing. -/
theorem closureDiagram_kinkWord :
    (closureDiagram kinkWord).numCrossings = 1 ∧ (closureDiagram kinkWord).loops = 0 ∧
      (closureDiagram kinkWord).numComponentsB = 1 ∧ (closureDiagram kinkWord).IsPlanar ∧
      (closureDiagram kinkWord).writhe (closureOrientation kinkWord) = 1 := by
  decide

/-- The closure of the generator on two strands is the standard diagram of the unknot with one
positive crossing. -/
theorem closureDiagram_kinkWord_iso : (closureDiagram kinkWord).Iso Example.kink := by
  refine ⟨by decide, Equiv.refl _, fun _ => 0, ?_, ?_⟩ <;> decide

/-- A strand that meets no letter closes to a circle of its own: the first generator on three
strands gives the unknot with one crossing and one more circle. -/
theorem closureDiagram_splitWord :
    (closureDiagram splitWord).numCrossings = 1 ∧ (closureDiagram splitWord).loops = 1 ∧
      (closureDiagram splitWord).numComponentsB = 2 := by
  decide

/-- The closure of the square of the generator on two strands is a planar diagram with two
components and writhe `2`; in particular it is not a diagram of a knot. -/
theorem closureDiagram_hopfWord :
    (closureDiagram hopfWord).numCrossings = 2 ∧ (closureDiagram hopfWord).loops = 0 ∧
      (closureDiagram hopfWord).numComponentsB = 2 ∧ (closureDiagram hopfWord).IsPlanar ∧
      (closureDiagram hopfWord).writhe (closureOrientation hopfWord) = 2 := by
  decide

/-- The closure of the square of the generator on two strands is the standard diagram of the
Hopf link. -/
theorem closureDiagram_hopfWord_iso : (closureDiagram hopfWord).Iso Example.hopf := by
  refine ⟨by decide, Equiv.refl _, ![0, 2], ?_, ?_⟩ <;> decide

/-! ### Which strands a letter crosses -/

/-- The strands are numbered from the left and the letter `(i, b)` crosses the strands at the
positions `i` and `i + 1`. In the closure of `σ₀ σ₁` on three strands the strand at the middle
position runs from below the first crossing, on its right, to above the second crossing, on its
left; the left position closes up from below the first crossing to above it, the right position
from below the second crossing to above it, and the middle position from below the second
crossing, on its left, to above the first crossing, on its right. The closure has one
component. -/
theorem closureDiagram_twoCurlsWord :
    (closureDiagram twoCurlsWord).numCrossings = 2 ∧ (closureDiagram twoCurlsWord).loops = 0 ∧
      (closureDiagram twoCurlsWord).numComponentsB = 1 ∧
      (closureDiagram twoCurlsWord).edge (⟨0, by decide⟩, 0) = (⟨1, by decide⟩, 2) ∧
      (closureDiagram twoCurlsWord).edge (⟨0, by decide⟩, 3) = (⟨0, by decide⟩, 2) ∧
      (closureDiagram twoCurlsWord).edge (⟨1, by decide⟩, 0) = (⟨1, by decide⟩, 1) ∧
      (closureDiagram twoCurlsWord).edge (⟨1, by decide⟩, 3) = (⟨0, by decide⟩, 1) := by
  decide

set_option maxRecDepth 8000 in
/-- Letters with the indices `0` and `2` cross disjoint pairs of strands: the closure of
`σ₀ σ₂ σ₀ σ₂` on four strands has four crossings, no circle without crossings and four
components. -/
theorem closureDiagram_twoHopfWord :
    (closureDiagram twoHopfWord).numCrossings = 4 ∧ (closureDiagram twoHopfWord).loops = 0 ∧
      (closureDiagram twoHopfWord).numComponentsB = 4 := by
  decide

set_option maxRecDepth 20000 in
/-- The closure of `σ₀ σ₂ σ₀ σ₂` on four strands is two Hopf links that are not linked with each
other: every component has linking number `1` with exactly one component and linking number `0`
with exactly two other components. -/
theorem linking_twoHopfWord :
    ∀ a, (Finset.univ.filter fun b =>
        (closureDiagram twoHopfWord).linking (closureOrientation twoHopfWord) a b = 1).card = 1 ∧
      (Finset.univ.filter fun b => b ≠ a ∧
        (closureDiagram twoHopfWord).linking (closureOrientation twoHopfWord) a b = 0).card
          = 2 := by
  decide

/-! ### The trefoils -/

/-- The closure of the trefoil word is a planar diagram of a knot with three crossings, and its
first crossing is joined to the second below and to the third above, on both sides. -/
theorem closureDiagram_trefoilWord :
    (closureDiagram trefoilWord).numCrossings = 3 ∧ (closureDiagram trefoilWord).loops = 0 ∧
      (closureDiagram trefoilWord).numComponentsB = 1 ∧ (closureDiagram trefoilWord).IsPlanar ∧
      (closureDiagram trefoilWord).edge (⟨0, by decide⟩, 0) = (⟨1, by decide⟩, 1) ∧
      (closureDiagram trefoilWord).edge (⟨0, by decide⟩, 3) = (⟨1, by decide⟩, 2) ∧
      (closureDiagram trefoilWord).edge (⟨0, by decide⟩, 1) = (⟨2, by decide⟩, 0) ∧
      (closureDiagram trefoilWord).edge (⟨0, by decide⟩, 2) = (⟨2, by decide⟩, 3) := by
  decide

/-- The closure of the cube of the generator has writhe `3` and that of its inverse `-3`. -/
theorem writhe_trefoilWord :
    (closureDiagram trefoilWord).writhe (closureOrientation trefoilWord) = 3 ∧
      (closureDiagram leftTrefoilWord).writhe (closureOrientation leftTrefoilWord) = -3 := by
  decide

/-- The orientation runs along the word: the arc that leaves a crossing of the trefoil word ends
at the crossing of the next letter, and after the last letter at the first. -/
theorem closureOrientation_trefoilWord :
    ∀ d, (closureOrientation trefoilWord).out d = true →
      ((closureDiagram trefoilWord).edge d).1.val = (d.1.val + 1) % 3 := by
  decide

set_option maxRecDepth 4000 in
/-- The closure of the cube of the generator on two strands is the standard diagram of the
right-handed trefoil. -/
theorem closureDiagram_trefoilWord_iso :
    (closureDiagram trefoilWord).Iso Example.trefoilRight := by
  refine ⟨by decide, Equiv.refl _, fun _ => 1, ?_, ?_⟩ <;> decide

set_option maxRecDepth 4000 in
/-- The closure of the cube of the inverse of the generator on two strands is the standard
diagram of the left-handed trefoil. -/
theorem closureDiagram_leftTrefoilWord_iso :
    (closureDiagram leftTrefoilWord).Iso Example.trefoilLeft := by
  refine ⟨by decide, Equiv.refl _, fun _ => 1, ?_, ?_⟩ <;> decide

/-- The Kauffman bracket of the closure of the cube of the generator on two strands is
`δ * (A ^ (-7) - A ^ (-3) - A ^ 5)`, the bracket of the trefoil of writhe `3`. -/
theorem kauffmanBracket_trefoilWord :
    LinkPoly.kauffmanBracket (closureDiagram trefoilWord) =
      (-T 2 - T (-2)) * (T (-7) - T (-3) - T 5) := by
  rw [LinkPoly.kauffmanBracket_eq_of_iso closureDiagram_trefoilWord_iso]
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilRight

/-- The Kauffman bracket of the closure of the cube of the inverse of the generator is
`δ * (A ^ 7 - A ^ 3 - A ^ (-5))`. -/
theorem kauffmanBracket_leftTrefoilWord :
    LinkPoly.kauffmanBracket (closureDiagram leftTrefoilWord) =
      (-T 2 - T (-2)) * (T 7 - T 3 - T (-5)) := by
  rw [LinkPoly.kauffmanBracket_eq_of_iso closureDiagram_leftTrefoilWord_iso]
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilLeft

/-- The closures of a word and of the word of the inverse letters are different diagrams: the
two trefoil words do not differ by a relabelling. -/
theorem not_iso_trefoilWord_leftTrefoilWord :
    ¬ (closureDiagram trefoilWord).Iso (closureDiagram leftTrefoilWord) := by
  intro h
  have h1 := LinkPoly.kauffmanBracket_eq_of_iso h
  rw [kauffmanBracket_trefoilWord, kauffmanBracket_leftTrefoilWord,
    ← LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilRight,
    ← LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilLeft] at h1
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_trefoilLeft_ne_trefoilRight h1.symm

/-! ### The figure-eight knot -/

/-- The closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is a planar diagram of a knot with four crossings and
writhe `0`. -/
theorem closureDiagram_figureEightWord :
    (closureDiagram figureEightWord).numCrossings = 4 ∧
      (closureDiagram figureEightWord).loops = 0 ∧
      (closureDiagram figureEightWord).numComponentsB = 1 ∧
      (closureDiagram figureEightWord).IsPlanar ∧
      (closureDiagram figureEightWord).writhe (closureOrientation figureEightWord) = 0 := by
  decide

set_option maxRecDepth 4000 in
/-- The closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is the standard diagram of the figure-eight knot. -/
theorem closureDiagram_figureEightWord_iso :
    (closureDiagram figureEightWord).Iso Example.figureEight := by
  refine ⟨by decide, Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, ![0, 1, 0, 1], ?_, ?_⟩ <;> decide

/-- The Kauffman bracket of the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is
`δ * (A ^ 8 - A ^ 4 + 1 - A ^ (-4) + A ^ (-8))`, the bracket of the figure-eight knot. -/
theorem kauffmanBracket_figureEightWord :
    LinkPoly.kauffmanBracket (closureDiagram figureEightWord) =
      (-T 2 - T (-2)) * (T 8 - T 4 + 1 - T (-4) + T (-8)) := by
  rw [LinkPoly.kauffmanBracket_eq_of_iso closureDiagram_figureEightWord_iso]
  exact LinkPoly.KauffmanBracketSanity.kauffmanBracket_figureEight

/-! ### The Whitehead link and the knot `8_19` -/

set_option maxRecDepth 8000 in
/-- The closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻²` has two components and writhe `-1`. -/
theorem closureDiagram_whiteheadWord :
    (closureDiagram whiteheadWord).numComponentsB = 2 ∧
      (closureDiagram whiteheadWord).writhe (closureOrientation whiteheadWord) = -1 := by
  decide

set_option maxRecDepth 8000 in
/-- The closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻²` is the standard diagram of the Whitehead link. -/
theorem closureDiagram_whiteheadWord_iso :
    (closureDiagram whiteheadWord).Iso Example.whitehead := by
  refine ⟨by decide, Equiv.swap ⟨3, by decide⟩ ⟨4, by decide⟩, ![2, 3, 0, 3, 1], ?_, ?_⟩ <;> decide

set_option maxRecDepth 8000 in
/-- The two components of the closure of `σ₀ σ₁⁻¹ σ₀ σ₁⁻²` have linking number `0`. -/
theorem linking_whiteheadWord :
    ∀ a b, a ≠ b →
      (closureDiagram whiteheadWord).linking (closureOrientation whiteheadWord) a b = 0 := by
  decide

set_option maxRecDepth 20000 in
/-- The closure of `σ₀³ σ₁² σ₀² σ₁` is the standard diagram with eight crossings of the knot
`8_19`. -/
theorem closureDiagram_knot819Word_iso : (closureDiagram knot819Word).Iso Example.knot819 := by
  refine ⟨by decide,
    (⟨![5, 6, 2, 1, 7, 4, 3, 0], ![7, 3, 2, 6, 5, 0, 1, 4], by decide, by decide⟩ : Fin 8 ≃ Fin 8),
    fun _ => 0, ?_, ?_⟩ <;> decide

/-! ### The knots `5_1` and `5_2` -/

set_option maxRecDepth 8000 in
/-- The closures of `σ₀⁵` and of `σ₀³ σ₁ σ₀⁻¹ σ₁` are knots, with five and six crossings and with
writhe `5` and `4`. -/
theorem closureDiagram_fiveOneWord_fiveTwoWord :
    (closureDiagram fiveOneWord).numCrossings = 5 ∧
      (closureDiagram fiveOneWord).numComponentsB = 1 ∧
      (closureDiagram fiveOneWord).writhe (closureOrientation fiveOneWord) = 5 ∧
      (closureDiagram fiveTwoWord).numCrossings = 6 ∧
      (closureDiagram fiveTwoWord).numComponentsB = 1 ∧
      (closureDiagram fiveTwoWord).writhe (closureOrientation fiveTwoWord) = 4 := by
  decide

set_option maxRecDepth 20000 in
/-- The closure of `σ₀⁵` is the 2-bridge diagram `K[5]`, a single band of five crossings: the
standard diagram of the knot `5_1`, the torus knot of type `(2, 5)`. -/
theorem closureDiagram_fiveOneWord_iso : (closureDiagram fiveOneWord).Iso (twoBridge [5]) := by
  refine ⟨by decide, finCongr (by decide), fun _ => 0, ?_, ?_⟩ <;> decide

/-- The diagram `D` with its arcs carried along by a permutation `ρ` of the darts that keeps it on
the sphere, written without a test of that condition. -/
def conjOf (D : PD) (ρ : Equiv.Perm D.Dart) (hp : D.ConjPlanar ρ) : PD :=
  { D with
    edge := fun d => ρ (D.edge (ρ.symm d))
    edge_edge := fun d => by rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
    edge_ne := fun d h => D.edge_ne _ (ρ.eq_symm_apply.mpr h)
    planar := ⟨⟨_, hp⟩⟩ }

/-- Carrying the arcs along by the exchange of passages at a triangle moves a strand across the
triangle. -/
theorem flipsAt_conjOf (D : PD) (a b c : D.Dart) (ρ : Equiv.Perm D.Dart)
    (hρ : ρ = D.trianglePerm a b c) (hp : D.ConjPlanar ρ) : D.FlipsAt a b c (conjOf D ρ hp) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun x i => ?_, fun x i => ?_⟩
  · simp only [add_zero, PD.flipEdge, ← hρ]
    rfl
  · simp only [add_zero]
    rfl

set_option maxRecDepth 20000 in
/-- The exchange of passages at the triangle of the closure of `σ₀³ σ₁ σ₀⁻¹ σ₁` with corners at
the crossings `0`, `4`, `5` keeps the diagram on the sphere. -/
theorem conjPlanar_fiveTwoWord : (closureDiagram fiveTwoWord).ConjPlanar
    ((closureDiagram fiveTwoWord).trianglePerm ((0 : Fin 6), 1) ((4 : Fin 6), 3)
      ((5 : Fin 6), 2)) :=
  PD.conjPlanar_trianglePerm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 20000 in
/-- After that exchange, the exchange of passages at the triangle with corners at the crossings
`0`, `3`, `4` keeps the diagram on the sphere. -/
theorem conjPlanar_conjOf_fiveTwoWord :
    (conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord).ConjPlanar
      ((conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord).trianglePerm
        ((0 : Fin 6), 0) ((3 : Fin 6), 0) ((4 : Fin 6), 0)) :=
  PD.conjPlanar_trianglePerm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

set_option maxRecDepth 20000 in
/-- The closure of `σ₀³ σ₁ σ₀⁻¹ σ₁`, a diagram with six crossings, is a diagram of the knot
`5_2`: two third Reidemeister moves and the removal of a curl turn it into the alternating diagram
with five crossings of the twist knot `J(2, -3)`, a clasp joined to a band of three crossings. -/
theorem reidemeisterEquivalent_fiveTwoWord :
    (closureDiagram fiveTwoWord).ReidemeisterEquivalent (Knot.doubleTwistDiagram 2 (-3)) := by
  have h₁ : (closureDiagram fiveTwoWord).IsReidemeisterMove
      (conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord) :=
    Or.inr (Or.inr (Or.inl ⟨((0 : Fin 6), 1), ((4 : Fin 6), 3), ((5 : Fin 6), 2),
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      flipsAt_conjOf _ _ _ _ _ rfl conjPlanar_fiveTwoWord⟩))
  have h₂ : (conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord).IsReidemeisterMove
      (conjOf (conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord) _
        conjPlanar_conjOf_fiveTwoWord) :=
    Or.inr (Or.inr (Or.inl ⟨((0 : Fin 6), 0), ((3 : Fin 6), 0), ((4 : Fin 6), 0),
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      flipsAt_conjOf _ _ _ _ _ rfl conjPlanar_conjOf_fiveTwoWord⟩))
  have h₃ : (conjOf (conjOf (closureDiagram fiveTwoWord) _ conjPlanar_fiveTwoWord) _
      conjPlanar_conjOf_fiveTwoWord).IsReidemeisterMove (Knot.doubleTwistDiagram 2 (-3)) := by
    refine Or.inl (Or.inr ⟨false, ((4 : Fin 6), 0), by decide, by decide,
      fun x => Fin.cast (by decide) ((![0, 3, 5, 1, 2] : Fin 5 → Fin 6) (Fin.cast (by decide) x)),
      fun x => (![0, 2, 0, 0, 0] : Fin 5 → ZMod 4) (Fin.cast (by decide) x),
      ?_, ?_, ?_, ?_, ?_⟩) <;> decide
  exact Relation.ReflTransGen.trans
    (PD.ReidemeisterEquivalence.reidemeisterEquivalent_of_move (Or.inr h₁))
    (Relation.ReflTransGen.trans
      (PD.ReidemeisterEquivalence.reidemeisterEquivalent_of_move (Or.inr h₂))
      (PD.ReidemeisterEquivalence.reidemeisterEquivalent_of_move (Or.inr h₃)))

/-! ### Words of one braid, conjugate words, one more strand -/

/-- Two letters on four strands that cross at different positions give two unknots, each with one
crossing, and exchanging the two letters only renumbers the crossings. -/
theorem closureDiagram_far_letters :
    (closureDiagram (n := 4) [(0, true), (2, false)]).numComponentsB = 2 ∧
      (closureDiagram (n := 4) [(0, true), (2, false)]).IsPlanar ∧
      (closureDiagram (n := 4) [(0, true), (2, false)]).writhe
        (closureOrientation [(0, true), (2, false)]) = 0 ∧
      (closureDiagram (n := 4) [(0, true), (2, false)]).Iso
        (closureDiagram (n := 4) [(2, false), (0, true)]) := by
  refine ⟨by decide, by decide, by decide, by decide, Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩,
    fun _ => 0, ?_, ?_⟩ <;> decide

/-- Moving the first letter of a word to its end, which gives a conjugate braid, only renumbers
the crossings of the closure. -/
theorem closureDiagram_rotate_iso :
    (closureDiagram (n := 3) [(1, false), (0, true), (1, false), (0, true)]).Iso
      (closureDiagram figureEightWord) := by
  refine ⟨by decide, finRotate 4, fun _ => 0, ?_, ?_⟩ <;> decide

/-- The two sides of the braid relation on three strands have the same closure, up to a
renumbering of the crossings and a half turn of the picture. -/
theorem closureDiagram_braid_relation_iso :
    (closureDiagram (n := 3) [(0, true), (1, true), (0, true)]).Iso
      (closureDiagram (n := 3) [(1, true), (0, true), (1, true)]) := by
  refine ⟨by decide, Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩, fun _ => 2, ?_, ?_⟩ <;> decide

/-- A generator followed by its inverse closes to a diagram with the bracket of two circles. -/
theorem kauffmanBracket_cancel :
    LinkPoly.kauffmanBracket (closureDiagram (n := 2) [(0, true), (0, false)]) =
      (-T 2 - T (-2)) ^ 2 := by
  have h : LinkPoly.KauffmanBracketSanity.profile
      (closureDiagram (n := 2) [(0, true), (0, false)]) = {(0, 1), (1, 2), (1, 2), (2, 1)} := by
    decide
  rw [LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_profile _ 2 rfl, h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- One more strand with its generator adds a curl: the closure of `σ₀ σ₁` on three strands is
an unknot with two curls, and its bracket is `A ^ 6` times that of the circle. -/
theorem kauffmanBracket_two_curls :
    (closureDiagram (n := 3) [(0, true), (1, true)]).numComponentsB = 1 ∧
      LinkPoly.kauffmanBracket (closureDiagram (n := 3) [(0, true), (1, true)]) =
        T 6 * (-T 2 - T (-2)) := by
  refine ⟨by decide, ?_⟩
  have h : LinkPoly.KauffmanBracketSanity.profile
      (closureDiagram (n := 3) [(0, true), (1, true)]) = {(0, 3), (1, 2), (1, 2), (2, 1)} := by
    decide
  rw [LinkPoly.KauffmanBracketSanity.kauffmanBracket_eq_profile _ 2 rfl, h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-! ### Signs of crossings and the exponent sum -/

/-- With the strands directed down the braid, the two components of the closure of the square of
the generator have linking number `1`. -/
theorem linking_hopfWord :
    ∀ a b, a ≠ b → (closureDiagram hopfWord).linking (closureOrientation hopfWord) a b = 1 := by
  decide

/-- The two components of the closure of the square of the inverse of the generator have linking
number `-1`. -/
theorem linking_inverse_hopf :
    ∀ a b, a ≠ b → (closureDiagram (n := 2) [(0, false), (0, false)]).linking
      (closureOrientation [(0, false), (0, false)]) a b = -1 := by
  decide

/-- The crossings carry the signs of the letters in the order of the word: in the closure of
`σ₀ σ₀⁻¹` on two strands, with the strands directed down the braid, the first crossing is
positive and the second is negative. -/
theorem sign_closureOrientation_cancel :
    (closureDiagram (n := 2) [(0, true), (0, false)]).sign
        (closureOrientation [(0, true), (0, false)]) ⟨0, by decide⟩ = 1 ∧
      (closureDiagram (n := 2) [(0, true), (0, false)]).sign
        (closureOrientation [(0, true), (0, false)]) ⟨1, by decide⟩ = -1 := by
  decide

/-- With the strands directed down the braid, the crossing of a generator is positive and the
crossing of the inverse of a generator is negative. -/
theorem sign_closureOrientation (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    (closureDiagram w).sign (closureOrientation w) j = if (w.get j).2 then 1 else -1 :=
  Braid.sign_closureOrientation w j

/-- The writhe of the closure of a braid word, with the strands directed down the braid, is the
exponent sum of the braid of the word. -/
theorem writhe_closureOrientation (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).writhe (closureOrientation w) =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) :=
  Braid.writhe_closureOrientation w

/-! ### Planarity and the number of components -/

/-- The closure of a braid word is a planar diagram. -/
theorem isPlanar_closureDiagram (w : List (Fin (n - 1) × Bool)) : (closureDiagram w).IsPlanar :=
  Braid.isPlanar_closureDiagram w

/-- The closure of a braid word has as many components as the permutation of its braid has
cycles. -/
theorem numComponents_closureDiagram (w : List (Fin (n - 1) × Bool)) :
    (closureDiagram w).numComponentsB =
      numCycles (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) :=
  Braid.numComponents_closureDiagram w

/-- The torus links of type `(2, k)`. The closure of the `k`-th power of the generator on two
strands is a planar diagram with `k` crossings, all of them positive, so that its writhe is `k`;
it has no circle without crossings unless `k = 0`; and it is a knot exactly when `k` is odd: it
has one component for odd `k` and two components for even `k`. The closure of the `k`-th power
of the inverse of the generator has writhe `-k`. -/
theorem closureDiagram_replicate (k : ℕ) :
    (closureDiagram (n := 2) (List.replicate k (0, true))).numCrossings = k ∧
      (closureDiagram (n := 2) (List.replicate k (0, true))).loops = (if k = 0 then 2 else 0) ∧
      (closureDiagram (n := 2) (List.replicate k (0, true))).numComponentsB =
        (if Even k then 2 else 1) ∧
      (closureDiagram (n := 2) (List.replicate k (0, true))).IsPlanar ∧
      (closureDiagram (n := 2) (List.replicate k (0, true))).writhe
        (closureOrientation (List.replicate k (0, true))) = k ∧
      (closureDiagram (n := 2) (List.replicate k (0, false))).writhe
        (closureOrientation (List.replicate k (0, false))) = -k := by
  have hmk : ∀ (b : Bool) (m : ℕ),
      BraidGroup.mk 2 (FreeGroup.mk (List.replicate m ((0 : Fin (2 - 1)), b))) =
        BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), b)]) ^ m := by
    intro b m
    induction m with
    | zero => exact map_one (BraidGroup.mk 2)
    | succ m ih =>
      have h : FreeGroup.mk (List.replicate (m + 1) ((0 : Fin (2 - 1)), b)) =
          FreeGroup.mk [((0 : Fin (2 - 1)), b)] *
            FreeGroup.mk (List.replicate m ((0 : Fin (2 - 1)), b)) := by
        rw [List.replicate_succ]; rfl
      rw [h, map_mul, ih, pow_succ']
  have hσ : BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true)]) = BraidGroup.σ 0 := rfl
  have hσ' : BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), false)]) =
      (BraidGroup.σ 0)⁻¹ := rfl
  refine ⟨List.length_replicate, ?_, ?_, isPlanar_closureDiagram _, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · rw [if_neg (by omega)]
      have hmem : ((0 : Fin (2 - 1)), true) ∈ List.replicate k ((0 : Fin (2 - 1)), true) :=
        List.mem_replicate.2 ⟨by omega, rfl⟩
      change (Finset.univ.filter fun p : Fin 2 =>
        ∀ a ∈ List.replicate k ((0 : Fin (2 - 1)), true),
          p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = 0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have h := hp _ hmem
      have hp2 := p.isLt
      simp only [Fin.val_zero] at h
      omega
  · rw [numComponents_closureDiagram, hmk, hσ, map_pow, BraidGroup.toPerm_σ]
    have hsq : BraidGroup.adjSwap 2 0 * BraidGroup.adjSwap 2 0 = 1 := by decide
    rcases Nat.even_or_odd k with hk | hk
    · obtain ⟨m, rfl⟩ := hk
      rw [if_pos ⟨m, rfl⟩, ← two_mul, pow_mul, pow_two, hsq, one_pow]
      decide
    · obtain ⟨m, rfl⟩ := hk
      rw [if_neg (by simp), pow_succ, pow_mul, pow_two, hsq, one_pow, one_mul]
      decide
  · rw [writhe_closureOrientation, hmk, hσ, map_pow, BraidGroup.exponentSum_σ]
    simp
  · rw [writhe_closureOrientation, hmk, hσ', map_pow, map_inv, BraidGroup.exponentSum_σ]
    simp

/-! ### Torus words -/

set_option maxRecDepth 20000 in
/-- The closure of `(σ₀ σ₁)³` on three strands, the torus link of type `(3, 3)`, has six
crossings and three components, and any two of its components have linking number `1`. -/
theorem closureDiagram_torusWord_three_three :
    (closureDiagram (torusWord 3 3)).numCrossings = 6 ∧
      (closureDiagram (torusWord 3 3)).numComponentsB = 3 ∧
      ∀ a b, a ≠ b →
        (closureDiagram (torusWord 3 3)).linking (closureOrientation (torusWord 3 3)) a b = 1 := by
  decide

set_option maxRecDepth 40000 in
/-- The closure of `(σ₀ σ₁)⁴` on three strands is a diagram of a knot with eight crossings, all
of them positive, and no circle without crossings. -/
theorem closureDiagram_torusWord_four_three :
    (closureDiagram (torusWord 4 3)).numCrossings = 8 ∧
      (closureDiagram (torusWord 4 3)).loops = 0 ∧
      (closureDiagram (torusWord 4 3)).numComponentsB = 1 ∧
      (closureDiagram (torusWord 4 3)).writhe (closureOrientation (torusWord 4 3)) = 8 := by
  decide

/-- The torus knots. For `p ≥ 1` and `q ≥ 2` coprime, the closure of the torus word
`(σ₀ σ₁ ⋯ σ_{q-2}) ^ p` on `q` strands has `(q - 1) * p` crossings and a single component, and,
directed along the braid, it is a diagram of the torus knot `T(p, q)` in the three-sphere. -/
theorem closureDiagram_torusWord {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Int.gcd (p : ℤ) (q : ℤ) = 1) :
    (closureDiagram (torusWord p q)).numCrossings = (q - 1) * p ∧
      (closureDiagram (torusWord p q)).numComponentsB = 1 ∧
      (closureDiagram (torusWord p q)).IsDiagramOfSphere (closureOrientation (torusWord p q))
        (Knot.torusKnot (p : ℤ) (q : ℤ) h) := by
  have hd := Knot.isDiagramOfSphere_closureDiagram_torusKnot hp hq h
  refine ⟨?_, hd.numComponents_eq, hd⟩
  rw [show (closureDiagram (torusWord p q)).numCrossings = (torusWord p q).length from rfl,
    torusWord, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
    List.length_finRange, smul_eq_mul, mul_comm]

/-! ### The closure of a braid and of its Markov class -/

/-- The closures of the words `u ++ v` and `v ++ u`, two words of conjugate braids, differ by a
relabelling that carries the directions of the strands. -/
theorem isoCarrying_append_comm (u v : List (Fin (n - 1) × Bool)) :
    PD.IsoCarrying (closureDiagram (u ++ v)) (closureDiagram (v ++ u))
      (closureOrientation (u ++ v)).out (closureOrientation (v ++ u)).out :=
  Braid.isoCarrying_closureOrientation_append_comm u v

/-- The closures of two words of the same braid differ by relabellings and Reidemeister moves. -/
theorem reidemeisterEquivalent_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    (closureDiagram w).ReidemeisterEquivalent (closureDiagram w') :=
  Braid.reidemeisterEquivalent_of_mk_eq h

/-- The closures of words of Markov equivalent braids, on any numbers of strands, differ by
relabellings and Reidemeister moves that keep the directions of the strands. -/
theorem orientedReidemeisterEquivalent_of_markovEquiv {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (m - 1) × Bool)}
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨m, BraidGroup.mk m (FreeGroup.mk w')⟩) :
    PD.OrientedReidemeisterEquivalent Set.univ ⟨closureDiagram w, closureOrientation w⟩
      ⟨closureDiagram w', closureOrientation w'⟩ :=
  Braid.orientedReidemeisterEquivalent_of_markovEquiv (fun _ => Set.mem_univ _)
    (fun _ => Set.mem_univ _) (Set.mem_univ _) h

/-! ### The closed braid in space -/

/-- The closure diagram of a word, directed along the braid, is a diagram of every closed braid
of the word in space. -/
theorem isDiagramOf_of_isClosedBraid {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) : (closureDiagram w).IsDiagramOf (closureOrientation w) L :=
  h.isDiagramOf

/-- The direction of the strands. Seen from above, a closed braid of the word `w` in space is a
plane picture from which the closure diagram, directed by `closureOrientation`, is read off. All its
strands travel counterclockwise about the axis, which is seen as the origin, and they pass the
crossings in the order of the letters: the crossing of the letter with index `j` lies at the part
`(j + 1 / 2) / ℓ` of a full turn, where `ℓ` is the length of `w`. -/
theorem exists_isMarking_counterclockwise {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid w L) :
    ∃ (D : PlaneDiagram m) (comp : (closureDiagram w).Dart → Fin m)
      (par : (closureDiagram w).Dart → ℝ), D.IsProjectionOf L ∧
      (closureDiagram w).IsMarking (closureOrientation w) D comp par ∧
      (∀ i t, 0 < planeDet (D i t) (deriv (D i) t)) ∧
      ∀ d, ∃ r > 0, D (comp d) (par d) =
        !₂[r * Real.cos (2 * Real.pi * ((d.1.val + 1 / 2) / w.length)),
          r * Real.sin (2 * Real.pi * ((d.1.val + 1 / 2) / w.length))] := by
  have hpos := h.angular_velocity_pos
  obtain ⟨f, hf⟩ := h
  have hD := hf.isProjectionOf_planeDiagram
  refine ⟨hf.planeDiagram, hf.dartComp, hf.dartParam, hD, hf.isMarking hD, fun i t => ?_,
    fun d => ⟨_, IsClosedBraidFrom.strandPos_fst_pos w _ _, hf.diagram_paramOf hD _ _⟩⟩
  rw [show (hf.planeDiagram i : ℝ → _) = fun t => vertProj (L i t) from rfl,
    deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
  exact hpos i t

open ClosedBraid in
/-- The direction of the strands is the only one: if the closure diagram of the cube of the
generator on two strands, with any direction `o`, is read off the closed braid seen from above, each
crossing at the angle of its letter, then `o` is the direction down the braid. In particular the
opposite direction is excluded. -/
theorem out_eq_of_isMarking_trefoilWord {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraid trefoilWord L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L)
    {o : (closureDiagram trefoilWord).Orientation}
    {comp : (closureDiagram trefoilWord).Dart → Fin m}
    {par : (closureDiagram trefoilWord).Dart → ℝ}
    (hm : (closureDiagram trefoilWord).IsMarking o D comp par)
    (hd : ∀ d, ∃ r > 0, D (comp d) (par d) =
      !₂[r * Real.cos (2 * Real.pi * ((d.1.val + 1 / 2) / 3)),
        r * Real.sin (2 * Real.pi * ((d.1.val + 1 / 2) / 3))]) :
    o.out = (closureOrientation trefoilWord).out := by
  obtain ⟨f, hf⟩ := h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the angle of a marked point is that of its letter, up to full turns
  have hang : ∀ d c t, D c t = D (comp d) (par d) →
      ∃ a : ℤ, (Function.minimalPeriod (strandPerm trefoilWord) (f c) : ℝ) * t -
        2 * Real.pi * ((d.1.val + 1 / 2) / 3) = a * (2 * Real.pi) := by
    intro d c t e
    obtain ⟨r, hr, hd⟩ := hd d
    rw [hD.1, hf.2, hd] at e
    exact ((vertProj_cyl_eq_iff (p' := (r, 0))
      (IsClosedBraidFrom.strandPos_fst_pos trefoilWord (f c) _) hr).1 e).2
  -- at the angle of a letter both strands pass a crossing
  have hcross : ∀ (j : ℕ) (c : Fin m) (t : ℝ) (a : ℤ),
      (Function.minimalPeriod (strandPerm trefoilWord) (f c) : ℝ) * t =
        2 * Real.pi * ((j + 1 / 2) / 3) + a * (2 * Real.pi) → D c t ∈ D.crossings := by
    intro j c t a e
    obtain ⟨i, q, rfl⟩ : ∃ (i : Fin trefoilWord.length) (q : ℕ), j = i.val + 3 * q :=
      ⟨⟨j % 3, Nat.mod_lt j (by decide)⟩, j / 3, (Nat.mod_add_div j 3).symm⟩
    have e' : (Function.minimalPeriod (strandPerm trefoilWord) (f c) : ℝ) * t =
        letterAngle trefoilWord i + (q + a : ℤ) * (2 * Real.pi) := by
      rw [e, letterAngle, show (trefoilWord.length : ℝ) = 3 from by norm_num [trefoilWord]]
      push_cast
      ring
    rw [hf.mem_crossings_iff hD, isCrossPt_iff]
    refine ⟨i, by rw [e', lapDepth_add_int_mul, lapDepth_letterAngle], ?_⟩
    have := (trefoilWord.get i).1.isLt
    omega
  -- no strand leaves a crossing upwards
  have key : ∀ d, ¬ (d.2 = 0 ∨ d.2 = 3) → o.out d = false := by
    intro d hd2
    by_contra ho
    obtain ⟨-, -, -, -, -, h6, -⟩ := hm
    obtain ⟨δ, hδ, hs, hfree⟩ := h6 d (by simpa using ho)
    obtain ⟨a, ha⟩ := hang d (comp d) (par d) rfl
    obtain ⟨b, hb⟩ := hang _ (comp d) (par d + δ) (D.apply_eq_of_sameParam hs).symm
    have hp := hf.period_pos (comp d)
    have hedge : ∀ d : (closureDiagram trefoilWord).Dart, ¬ (d.2 = 0 ∨ d.2 = 3) →
        ((closureDiagram trefoilWord).edge d).1.val = (d.1.val + 2) % 3 := by decide
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (((closureDiagram trefoilWord).edge d).1.val : ℤ) =
        d.1.val - 1 + 3 * q := ⟨1 - (d.1.val + 2) / 3, by rw [hedge d hd2]; omega⟩
    have hq' : (((closureDiagram trefoilWord).edge d).1.val : ℝ) = d.1.val - 1 + 3 * q := by
      exact_mod_cast hq
    have hlt := mul_pos hp hδ
    have hpδ : (Function.minimalPeriod (strandPerm trefoilWord) (f (comp d)) : ℝ) * δ =
        (3 * (q + b - a) - 1 : ℤ) * (2 * Real.pi / 3) := by
      rw [hq'] at hb
      push_cast
      linarith
    have hz : 2 ≤ 3 * (q + b - a) - 1 := by
      rw [hpδ] at hlt
      have : 0 < 3 * (q + b - a) - 1 := by
        exact_mod_cast (mul_pos_iff_of_pos_right (by positivity)).1 hlt
      omega
    refine hfree (2 * Real.pi / 3 / Function.minimalPeriod (strandPerm trefoilWord) (f (comp d)))
      ⟨by positivity, ?_⟩ (hcross (d.1.val + 1) _ _ a ?_)
    · rw [div_lt_iff₀' hp, hpδ]
      have : (2 : ℝ) ≤ (3 * (q + b - a) - 1 : ℤ) := by exact_mod_cast hz
      nlinarith
    · rw [mul_add, mul_div_cancel₀ _ hp.ne']
      push_cast
      linarith
  have hopp : ∀ i : ZMod 4, (i = 0 ∨ i = 3) → ¬ (i + 2 = 0 ∨ i + 2 = 3) := by decide
  refine funext fun d => ?_
  by_cases hd2 : d.2 = 0 ∨ d.2 = 3
  · have := o.out_opp d
    rw [key _ (hopp d.2 hd2)] at this
    exact (by simpa using this : o.out d = true).trans (decide_eq_true hd2).symm
  · exact (key d hd2).trans (decide_eq_false hd2).symm

/-- Every word has a closed braid in space, and its closure diagram is a diagram of it. -/
theorem exists_isClosedBraid_isDiagramOf (w : List (Fin (n - 1) × Bool)) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosedBraid w L ∧ (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨L, hL⟩ := ClosedBraid.exists_isClosedBraid w
  exact ⟨_, L, hL, hL.isDiagramOf⟩

/-- A link that is a closure of a braid has the closure diagram of a word of the braid as a
diagram. -/
theorem exists_isDiagramOf_of_isClosure {m : ℕ} {β : BraidGroup n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosure β L) : ∃ w : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk w) = β ∧
        (closureDiagram w).IsDiagramOf (closureOrientation w) L :=
  h.exists_isDiagramOf

/-! ### Closures that are not equivalent -/

/-- Exchanging the generators and their inverses changes the link: the closures of the cube of
the generator and of the cube of its inverse are not related by relabellings and Reidemeister
moves. -/
theorem not_reidemeisterEquivalent_trefoilWord_leftTrefoilWord :
    ¬ (closureDiagram trefoilWord).ReidemeisterEquivalent (closureDiagram leftTrefoilWord) := by
  intro h
  have h1 : Example.trefoilLeft.ReidemeisterEquivalent (closureDiagram leftTrefoilWord) :=
    Relation.ReflTransGen.single (Or.inl closureDiagram_leftTrefoilWord_iso.symm)
  have h2 : (closureDiagram trefoilWord).ReidemeisterEquivalent Example.trefoilRight :=
    Relation.ReflTransGen.single (Or.inl closureDiagram_trefoilWord_iso)
  exact PD.ReidemeisterEquivalence.not_reidemeisterEquivalent_trefoilLeft_trefoilRight
    (h1.trans (h.symm.trans h2))

/-- The closure of the cube of the generator on two strands is knotted: it is not related by
relabellings and Reidemeister moves to the closure of the empty word on one strand. -/
theorem not_reidemeisterEquivalent_trefoilWord_unknotWord :
    ¬ (closureDiagram trefoilWord).ReidemeisterEquivalent (closureDiagram unknotWord) := by
  intro h
  have h1 : Example.trefoilRight.ReidemeisterEquivalent (closureDiagram trefoilWord) :=
    Relation.ReflTransGen.single (Or.inl closureDiagram_trefoilWord_iso.symm)
  have h2 : (closureDiagram unknotWord).ReidemeisterEquivalent Example.unknot :=
    Relation.ReflTransGen.single (Or.inl ⟨by decide, Equiv.refl _, fun _ => 0, by decide,
      by decide⟩)
  exact PD.ReidemeisterEquivalence.not_reidemeisterEquivalent_trefoil_unknot.2
    (h1.trans (h.trans h2))

/-- The closure of the square of the generator on two strands is linked: it is not related by
relabellings and Reidemeister moves to the closure of the empty word on two strands. -/
theorem not_reidemeisterEquivalent_hopfWord_nil :
    ¬ (closureDiagram hopfWord).ReidemeisterEquivalent
      (closureDiagram ([] : List (Fin (2 - 1) × Bool))) := by
  intro h
  have h1 : Example.hopf.ReidemeisterEquivalent (closureDiagram hopfWord) :=
    Relation.ReflTransGen.single (Or.inl closureDiagram_hopfWord_iso.symm)
  have h2 : (closureDiagram ([] : List (Fin (2 - 1) × Bool))).ReidemeisterEquivalent
      (Example.unlink 2) :=
    Relation.ReflTransGen.single (Or.inl ⟨by decide, Equiv.refl _, fun _ => 0, by decide,
      by decide⟩)
  exact PD.ReidemeisterEquivalence.not_reidemeisterEquivalent_hopf.1 (h1.trans (h.trans h2))

end ClosureDiagramSanity

end Braid

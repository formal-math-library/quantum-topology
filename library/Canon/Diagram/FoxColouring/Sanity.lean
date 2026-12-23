/-
Tests for Fox colourings of link diagrams and for their number.
-/
import Canon.Diagram.FoxColouring
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Jones.Sanity
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.KauffmanWitness
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Coset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Prime.Basic

namespace Diagram

namespace PD

open Example

/-! ### General properties of Fox colourings -/

namespace FoxColouring

/-- The colouring that gives the colour `a` to every dart and to every component without
crossings. -/
def const (D : PD) {p : ℕ} (a : ZMod p) : D.FoxColouring p :=
  ⟨fun _ => a, fun _ => a, fun _ => rfl, fun _ _ => rfl, fun _ _ => (two_mul a).symm⟩

/-- Every diagram can be coloured with a single colour, whatever the colour. -/
theorem exists_const (D : PD) (p : ℕ) (a : ZMod p) :
    ∃ c : D.FoxColouring p, (∀ d, c.dart d = a) ∧ ∀ i, c.loop i = a :=
  ⟨const D a, fun _ => rfl, fun _ => rfl⟩

/-- The Fox colourings modulo `p` of a diagram form a module over `ℤ/p`: a linear combination of
two colourings, taken dart by dart and loop by loop, is a colouring. -/
theorem exists_linearCombination {D : PD} {p : ℕ} (a b : ZMod p)
    (c c' : D.FoxColouring p) :
    ∃ c'' : D.FoxColouring p, (∀ d, c''.dart d = a * c.dart d + b * c'.dart d) ∧
      ∀ i, c''.loop i = a * c.loop i + b * c'.loop i :=
  ⟨⟨fun d => a * c.dart d + b * c'.dart d, fun i => a * c.loop i + b * c'.loop i,
    fun d => by
      show a * c.dart (D.edge d) + b * c'.dart (D.edge d) = a * c.dart d + b * c'.dart d
      rw [c.dart_edge, c'.dart_edge],
    fun d h => by
      show a * c.dart (D.opp d) + b * c'.dart (D.opp d) = a * c.dart d + b * c'.dart d
      rw [c.dart_opp d h, c'.dart_opp d h],
    fun d h => by
      show a * c.dart d + b * c'.dart d + (a * c.dart (D.opp d) + b * c'.dart (D.opp d)) =
        2 * (a * c.dart (D.rot d) + b * c'.dart (D.rot d))
      linear_combination a * c.dart_add d h + b * c'.dart_add d h⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Modulo `3` the condition at a crossing says that the three colours met there are all equal or
all different: these are the colourings with three colours in the original sense. -/
theorem eq_or_ne_of_three {D : PD} (c : D.FoxColouring 3) (d : D.Dart)
    (h : D.isOver d = false) :
    (c.dart d = c.dart (D.rot d) ∧ c.dart (D.opp d) = c.dart (D.rot d)) ∨
      (c.dart d ≠ c.dart (D.rot d) ∧ c.dart (D.opp d) ≠ c.dart (D.rot d) ∧
        c.dart d ≠ c.dart (D.opp d)) := by
  have key : ∀ x y z : ZMod 3, x + y = 2 * z → (x = z ∧ y = z) ∨ (x ≠ z ∧ y ≠ z ∧ x ≠ y) := by
    decide
  exact key _ _ _ (c.dart_add d h)

/-- Modulo a positive number a diagram has finitely many Fox colourings. -/
theorem finite (D : PD) (p : ℕ) [NeZero p] : Finite (D.FoxColouring p) :=
  Finite.of_injective (fun c : D.FoxColouring p => (c.dart, c.loop)) fun _ _ h =>
    FoxColouring.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### Colourings of the standard diagrams -/

/-- Every Fox colouring of the diagram of the unknot with one positive crossing has the same colour
at all darts. -/
theorem kink_dart {p : ℕ} (c : kink.FoxColouring p)
    (d : Fin 1 × ZMod 4) : c.dart d = c.dart ((0 : Fin 1), 1) := by
  have e00 : c.dart ((0 : Fin 1), 1) = c.dart ((0 : Fin 1), 0) := c.dart_edge ((0 : Fin 1), 0)
  have e02 : c.dart ((0 : Fin 1), 3) = c.dart ((0 : Fin 1), 2) := c.dart_edge ((0 : Fin 1), 2)
  have o01 : c.dart ((0 : Fin 1), 3) = c.dart ((0 : Fin 1), 1) := c.dart_opp ((0 : Fin 1), 1) rfl
  fin_cases d
  · show c.dart ((0 : Fin 1), 0) = c.dart ((0 : Fin 1), 1)
    linear_combination -e00
  · show c.dart ((0 : Fin 1), 1) = c.dart ((0 : Fin 1), 1)
    rfl
  · show c.dart ((0 : Fin 1), 2) = c.dart ((0 : Fin 1), 1)
    linear_combination -e02 + o01
  · show c.dart ((0 : Fin 1), 3) = c.dart ((0 : Fin 1), 1)
    linear_combination o01

/-- The Fox colourings of the diagram of the unknot with one positive crossing correspond to the
colours: all are constant. -/
def kinkEquiv (p : ℕ) : kink.FoxColouring p ≃ ZMod p where
  toFun c := c.dart ((0 : Fin 1), 1)
  invFun a := const kink a
  left_inv c :=
    FoxColouring.ext (funext fun d => (kink_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := rfl

/-- Every Fox colouring of the diagram of the unknot with one negative crossing has the same colour
at all darts. -/
theorem kinkNeg_dart {p : ℕ} (c : kinkNeg.FoxColouring p)
    (d : Fin 1 × ZMod 4) : c.dart d = c.dart ((0 : Fin 1), 0) := by
  have e00 : c.dart ((0 : Fin 1), 1) = c.dart ((0 : Fin 1), 0) := c.dart_edge ((0 : Fin 1), 0)
  have e02 : c.dart ((0 : Fin 1), 3) = c.dart ((0 : Fin 1), 2) := c.dart_edge ((0 : Fin 1), 2)
  have o00 : c.dart ((0 : Fin 1), 2) = c.dart ((0 : Fin 1), 0) := c.dart_opp ((0 : Fin 1), 0) rfl
  fin_cases d
  · show c.dart ((0 : Fin 1), 0) = c.dart ((0 : Fin 1), 0)
    rfl
  · show c.dart ((0 : Fin 1), 1) = c.dart ((0 : Fin 1), 0)
    linear_combination e00
  · show c.dart ((0 : Fin 1), 2) = c.dart ((0 : Fin 1), 0)
    linear_combination o00
  · show c.dart ((0 : Fin 1), 3) = c.dart ((0 : Fin 1), 0)
    linear_combination e02 + o00

/-- The Fox colourings of the diagram of the unknot with one negative crossing correspond to the
colours: all are constant. -/
def kinkNegEquiv (p : ℕ) : kinkNeg.FoxColouring p ≃ ZMod p where
  toFun c := c.dart ((0 : Fin 1), 0)
  invFun a := const kinkNeg a
  left_inv c :=
    FoxColouring.ext (funext fun d => (kinkNeg_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := rfl

/-- Every Fox colouring of the diagram of the unknot with two crossings has the same colour at all
darts. -/
theorem twoCrossingUnknot_dart {p : ℕ} (c : twoCrossingUnknot.FoxColouring p)
    (d : Fin 2 × ZMod 4) : c.dart d = c.dart ((0 : Fin 2), 1) := by
  have e00 : c.dart ((1 : Fin 2), 2) = c.dart ((0 : Fin 2), 0) := c.dart_edge ((0 : Fin 2), 0)
  have e01 : c.dart ((1 : Fin 2), 1) = c.dart ((0 : Fin 2), 1) := c.dart_edge ((0 : Fin 2), 1)
  have e02 : c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 2) := c.dart_edge ((0 : Fin 2), 2)
  have e10 : c.dart ((1 : Fin 2), 3) = c.dart ((1 : Fin 2), 0) := c.dart_edge ((1 : Fin 2), 0)
  have o01 : c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 1) := c.dart_opp ((0 : Fin 2), 1) rfl
  have o11 : c.dart ((1 : Fin 2), 3) = c.dart ((1 : Fin 2), 1) := c.dart_opp ((1 : Fin 2), 1) rfl
  have a00 : c.dart ((0 : Fin 2), 0) + c.dart ((0 : Fin 2), 2) = 2 * c.dart ((0 : Fin 2), 1) :=
    c.dart_add ((0 : Fin 2), 0) rfl
  fin_cases d
  · show c.dart ((0 : Fin 2), 0) = c.dart ((0 : Fin 2), 1)
    linear_combination a00 + e02 - o01
  · show c.dart ((0 : Fin 2), 1) = c.dart ((0 : Fin 2), 1)
    rfl
  · show c.dart ((0 : Fin 2), 2) = c.dart ((0 : Fin 2), 1)
    linear_combination -e02 + o01
  · show c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 1)
    linear_combination o01
  · show c.dart ((1 : Fin 2), 0) = c.dart ((0 : Fin 2), 1)
    linear_combination e01 - e10 + o11
  · show c.dart ((1 : Fin 2), 1) = c.dart ((0 : Fin 2), 1)
    linear_combination e01
  · show c.dart ((1 : Fin 2), 2) = c.dart ((0 : Fin 2), 1)
    linear_combination a00 + e00 + e02 - o01
  · show c.dart ((1 : Fin 2), 3) = c.dart ((0 : Fin 2), 1)
    linear_combination e01 + o11

/-- The Fox colourings of the diagram of the unknot with two crossings correspond to the colours:
all are constant. -/
def twoCrossingUnknotEquiv (p : ℕ) : twoCrossingUnknot.FoxColouring p ≃ ZMod p where
  toFun c := c.dart ((0 : Fin 2), 1)
  invFun a := const twoCrossingUnknot a
  left_inv c :=
    FoxColouring.ext (funext fun d => (twoCrossingUnknot_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := rfl

/-- The colours at the darts of the standard diagram of the Hopf link when the overcrossing strands
at the first two crossings have the colours `a` and `b`. -/
def hopfTable {p : ℕ} (a b : ZMod p) : Fin 2 × ZMod 4 → ZMod p
  | (0, 0) => b
  | (0, 1) => a
  | (0, 2) => b
  | (0, 3) => a
  | (1, 0) => a
  | (1, 1) => b
  | (1, 2) => a
  | (1, 3) => b

/-- A Fox colouring of the standard diagram of the Hopf link is determined by the colours of the
overcrossing strands at the first two crossings. -/
theorem hopf_dart {p : ℕ} (c : hopf.FoxColouring p)
    (d : Fin 2 × ZMod 4) :
    c.dart d = hopfTable (c.dart ((0 : Fin 2), 1)) (c.dart ((1 : Fin 2), 1)) d := by
  have e00 : c.dart ((1 : Fin 2), 3) = c.dart ((0 : Fin 2), 0) := c.dart_edge ((0 : Fin 2), 0)
  have e01 : c.dart ((1 : Fin 2), 2) = c.dart ((0 : Fin 2), 1) := c.dart_edge ((0 : Fin 2), 1)
  have e02 : c.dart ((1 : Fin 2), 1) = c.dart ((0 : Fin 2), 2) := c.dart_edge ((0 : Fin 2), 2)
  have e03 : c.dart ((1 : Fin 2), 0) = c.dart ((0 : Fin 2), 3) := c.dart_edge ((0 : Fin 2), 3)
  have o01 : c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 1) := c.dart_opp ((0 : Fin 2), 1) rfl
  have o11 : c.dart ((1 : Fin 2), 3) = c.dart ((1 : Fin 2), 1) := c.dart_opp ((1 : Fin 2), 1) rfl
  fin_cases d
  · show c.dart ((0 : Fin 2), 0) = c.dart ((1 : Fin 2), 1)
    linear_combination -e00 + o11
  · show c.dart ((0 : Fin 2), 1) = c.dart ((0 : Fin 2), 1)
    rfl
  · show c.dart ((0 : Fin 2), 2) = c.dart ((1 : Fin 2), 1)
    linear_combination -e02
  · show c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 1)
    linear_combination o01
  · show c.dart ((1 : Fin 2), 0) = c.dart ((0 : Fin 2), 1)
    linear_combination e03 + o01
  · show c.dart ((1 : Fin 2), 1) = c.dart ((1 : Fin 2), 1)
    rfl
  · show c.dart ((1 : Fin 2), 2) = c.dart ((0 : Fin 2), 1)
    linear_combination e01
  · show c.dart ((1 : Fin 2), 3) = c.dart ((1 : Fin 2), 1)
    linear_combination o11

/-- In a Fox colouring of the standard diagram of the Hopf link the colours of the overcrossing
strands at the first two crossings differ by an element killed by `2`. -/
theorem hopf_rel {p : ℕ} (c : hopf.FoxColouring p) :
    2 * c.dart ((0 : Fin 2), 1) - 2 * c.dart ((1 : Fin 2), 1) = 0 := by
  have e01 : c.dart ((1 : Fin 2), 2) = c.dart ((0 : Fin 2), 1) := c.dart_edge ((0 : Fin 2), 1)
  have e03 : c.dart ((1 : Fin 2), 0) = c.dart ((0 : Fin 2), 3) := c.dart_edge ((0 : Fin 2), 3)
  have o01 : c.dart ((0 : Fin 2), 3) = c.dart ((0 : Fin 2), 1) := c.dart_opp ((0 : Fin 2), 1) rfl
  have a10 : c.dart ((1 : Fin 2), 0) + c.dart ((1 : Fin 2), 2) = 2 * c.dart ((1 : Fin 2), 1) :=
    c.dart_add ((1 : Fin 2), 0) rfl
  linear_combination a10 - e01 - e03 - o01

/-- The Fox colouring of the standard diagram of the Hopf link with the colours `a` and `b` on the
overcrossing strands at the first two crossings. -/
def hopfColouring {p : ℕ} (a b : ZMod p) (h : 2 * a - 2 * b = 0) :
    hopf.FoxColouring p where
  dart := hopfTable a b
  loop i := i.elim0
  dart_edge d := by fin_cases d <;> rfl
  dart_opp d := by
    fin_cases d
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
  dart_add d := by
    fin_cases d
    · intro _
      show b + (b) = 2 * (a)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (b) = 2 * (a)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (a) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (a) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)

/-- The Fox colourings of the standard diagram of the Hopf link correspond to the pairs of colours
whose difference is killed by `2`. -/
def hopfEquiv (p : ℕ) :
    hopf.FoxColouring p ≃ {x : ZMod p × ZMod p // 2 * x.1 - 2 * x.2 = 0} where
  toFun c := ⟨(c.dart ((0 : Fin 2), 1), c.dart ((1 : Fin 2), 1)), hopf_rel c⟩
  invFun x := hopfColouring x.1.1 x.1.2 x.2
  left_inv c :=
    FoxColouring.ext (funext fun d => (hopf_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- The colours at the darts of the standard diagram of the left-handed trefoil when the
overcrossing strands at the first two crossings have the colours `a` and `b`. -/
def trefoilLeftTable {p : ℕ} (a b : ZMod p) : Fin 3 × ZMod 4 → ZMod p
  | (0, 0) => b
  | (0, 1) => a
  | (0, 2) => 2 * a - b
  | (0, 3) => a
  | (1, 0) => 2 * a - b
  | (1, 1) => b
  | (1, 2) => a
  | (1, 3) => b
  | (2, 0) => a
  | (2, 1) => 2 * a - b
  | (2, 2) => b
  | (2, 3) => 2 * a - b

/-- A Fox colouring of the standard diagram of the left-handed trefoil is determined by the colours
of the overcrossing strands at the first two crossings. -/
theorem trefoilLeft_dart {p : ℕ} (c : trefoilLeft.FoxColouring p)
    (d : Fin 3 × ZMod 4) :
    c.dart d = trefoilLeftTable (c.dart ((0 : Fin 3), 1)) (c.dart ((1 : Fin 3), 1)) d := by
  have e00 : c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0) := c.dart_edge ((0 : Fin 3), 0)
  have e01 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1) := c.dart_edge ((0 : Fin 3), 1)
  have e02 : c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 2) := c.dart_edge ((0 : Fin 3), 2)
  have e03 : c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 3) := c.dart_edge ((0 : Fin 3), 3)
  have e10 : c.dart ((2 : Fin 3), 3) = c.dart ((1 : Fin 3), 0) := c.dart_edge ((1 : Fin 3), 0)
  have e11 : c.dart ((2 : Fin 3), 2) = c.dart ((1 : Fin 3), 1) := c.dart_edge ((1 : Fin 3), 1)
  have o01 : c.dart ((0 : Fin 3), 3) = c.dart ((0 : Fin 3), 1) := c.dart_opp ((0 : Fin 3), 1) rfl
  have o11 : c.dart ((1 : Fin 3), 3) = c.dart ((1 : Fin 3), 1) := c.dart_opp ((1 : Fin 3), 1) rfl
  have o21 : c.dart ((2 : Fin 3), 3) = c.dart ((2 : Fin 3), 1) := c.dart_opp ((2 : Fin 3), 1) rfl
  have a00 : c.dart ((0 : Fin 3), 0) + c.dart ((0 : Fin 3), 2) = 2 * c.dart ((0 : Fin 3), 1) :=
    c.dart_add ((0 : Fin 3), 0) rfl
  fin_cases d
  · show c.dart ((0 : Fin 3), 0) = c.dart ((1 : Fin 3), 1)
    linear_combination -e00 + o11
  · show c.dart ((0 : Fin 3), 1) = c.dart ((0 : Fin 3), 1)
    rfl
  · show c.dart ((0 : Fin 3), 2) = 2 * c.dart ((0 : Fin 3), 1) - c.dart ((1 : Fin 3), 1)
    linear_combination a00 + e00 - o11
  · show c.dart ((0 : Fin 3), 3) = c.dart ((0 : Fin 3), 1)
    linear_combination o01
  · show c.dart ((1 : Fin 3), 0) = 2 * c.dart ((0 : Fin 3), 1) - c.dart ((1 : Fin 3), 1)
    linear_combination a00 + e00 + e02 - e10 - o11 + o21
  · show c.dart ((1 : Fin 3), 1) = c.dart ((1 : Fin 3), 1)
    rfl
  · show c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1)
    linear_combination e01
  · show c.dart ((1 : Fin 3), 3) = c.dart ((1 : Fin 3), 1)
    linear_combination o11
  · show c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 1)
    linear_combination e03 + o01
  · show c.dart ((2 : Fin 3), 1) = 2 * c.dart ((0 : Fin 3), 1) - c.dart ((1 : Fin 3), 1)
    linear_combination a00 + e00 + e02 - o11
  · show c.dart ((2 : Fin 3), 2) = c.dart ((1 : Fin 3), 1)
    linear_combination e11
  · show c.dart ((2 : Fin 3), 3) = 2 * c.dart ((0 : Fin 3), 1) - c.dart ((1 : Fin 3), 1)
    linear_combination a00 + e00 + e02 - o11 + o21

/-- In a Fox colouring of the standard diagram of the left-handed trefoil the colours of the
overcrossing strands at the first two crossings differ by an element killed by `3`. -/
theorem trefoilLeft_rel {p : ℕ} (c : trefoilLeft.FoxColouring p) :
    3 * c.dart ((0 : Fin 3), 1) - 3 * c.dart ((1 : Fin 3), 1) = 0 := by
  have e00 : c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0) := c.dart_edge ((0 : Fin 3), 0)
  have e01 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1) := c.dart_edge ((0 : Fin 3), 1)
  have e02 : c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 2) := c.dart_edge ((0 : Fin 3), 2)
  have e10 : c.dart ((2 : Fin 3), 3) = c.dart ((1 : Fin 3), 0) := c.dart_edge ((1 : Fin 3), 0)
  have o11 : c.dart ((1 : Fin 3), 3) = c.dart ((1 : Fin 3), 1) := c.dart_opp ((1 : Fin 3), 1) rfl
  have o21 : c.dart ((2 : Fin 3), 3) = c.dart ((2 : Fin 3), 1) := c.dart_opp ((2 : Fin 3), 1) rfl
  have a00 : c.dart ((0 : Fin 3), 0) + c.dart ((0 : Fin 3), 2) = 2 * c.dart ((0 : Fin 3), 1) :=
    c.dart_add ((0 : Fin 3), 0) rfl
  have a10 : c.dart ((1 : Fin 3), 0) + c.dart ((1 : Fin 3), 2) = 2 * c.dart ((1 : Fin 3), 1) :=
    c.dart_add ((1 : Fin 3), 0) rfl
  linear_combination -a00 + a10 - e00 - e01 - e02 + e10 + o11 - o21

/-- The Fox colouring of the standard diagram of the left-handed trefoil with the colours `a` and
`b` on the overcrossing strands at the first two crossings. -/
def trefoilLeftColouring {p : ℕ} (a b : ZMod p) (h : 3 * a - 3 * b = 0) :
    trefoilLeft.FoxColouring p where
  dart := trefoilLeftTable a b
  loop i := i.elim0
  dart_edge d := by fin_cases d <;> rfl
  dart_opp d := by
    fin_cases d
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
  dart_add d := by
    fin_cases d
    · intro _
      show b + (2 * a - b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show 2 * a - b + (b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show 2 * a - b + (a) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (2 * a - b) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (b) = 2 * (2 * a - b)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (a) = 2 * (2 * a - b)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)

/-- The Fox colourings of the standard diagram of the left-handed trefoil correspond to the pairs of
colours whose difference is killed by `3`. -/
def trefoilLeftEquiv (p : ℕ) :
    trefoilLeft.FoxColouring p ≃ {x : ZMod p × ZMod p // 3 * x.1 - 3 * x.2 = 0} where
  toFun c := ⟨(c.dart ((0 : Fin 3), 1), c.dart ((1 : Fin 3), 1)), trefoilLeft_rel c⟩
  invFun x := trefoilLeftColouring x.1.1 x.1.2 x.2
  left_inv c :=
    FoxColouring.ext (funext fun d => (trefoilLeft_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- The colours at the darts of the standard diagram of the right-handed trefoil when the
overcrossing strands at the first two crossings have the colours `a` and `b`. -/
def trefoilRightTable {p : ℕ} (a b : ZMod p) : Fin 3 × ZMod 4 → ZMod p
  | (0, 0) => a
  | (0, 1) => b
  | (0, 2) => a
  | (0, 3) => 2 * a - b
  | (1, 0) => b
  | (1, 1) => 2 * a - b
  | (1, 2) => b
  | (1, 3) => a
  | (2, 0) => 2 * a - b
  | (2, 1) => a
  | (2, 2) => 2 * a - b
  | (2, 3) => b

/-- A Fox colouring of the standard diagram of the right-handed trefoil is determined by the colours
of the overcrossing strands at the first two crossings. -/
theorem trefoilRight_dart {p : ℕ} (c : trefoilRight.FoxColouring p)
    (d : Fin 3 × ZMod 4) :
    c.dart d = trefoilRightTable (c.dart ((0 : Fin 3), 0)) (c.dart ((1 : Fin 3), 0)) d := by
  have e00 : c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0) := c.dart_edge ((0 : Fin 3), 0)
  have e01 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1) := c.dart_edge ((0 : Fin 3), 1)
  have e02 : c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 2) := c.dart_edge ((0 : Fin 3), 2)
  have e03 : c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 3) := c.dart_edge ((0 : Fin 3), 3)
  have e10 : c.dart ((2 : Fin 3), 3) = c.dart ((1 : Fin 3), 0) := c.dart_edge ((1 : Fin 3), 0)
  have e11 : c.dart ((2 : Fin 3), 2) = c.dart ((1 : Fin 3), 1) := c.dart_edge ((1 : Fin 3), 1)
  have o00 : c.dart ((0 : Fin 3), 2) = c.dart ((0 : Fin 3), 0) := c.dart_opp ((0 : Fin 3), 0) rfl
  have o10 : c.dart ((1 : Fin 3), 2) = c.dart ((1 : Fin 3), 0) := c.dart_opp ((1 : Fin 3), 0) rfl
  have o20 : c.dart ((2 : Fin 3), 2) = c.dart ((2 : Fin 3), 0) := c.dart_opp ((2 : Fin 3), 0) rfl
  have a01 : c.dart ((0 : Fin 3), 1) + c.dart ((0 : Fin 3), 3) = 2 * c.dart ((0 : Fin 3), 2) :=
    c.dart_add ((0 : Fin 3), 1) rfl
  fin_cases d
  · show c.dart ((0 : Fin 3), 0) = c.dart ((0 : Fin 3), 0)
    rfl
  · show c.dart ((0 : Fin 3), 1) = c.dart ((1 : Fin 3), 0)
    linear_combination -e01 + o10
  · show c.dart ((0 : Fin 3), 2) = c.dart ((0 : Fin 3), 0)
    linear_combination o00
  · show c.dart ((0 : Fin 3), 3) = 2 * c.dart ((0 : Fin 3), 0) - c.dart ((1 : Fin 3), 0)
    linear_combination a01 + e01 + 2 * o00 - o10
  · show c.dart ((1 : Fin 3), 0) = c.dart ((1 : Fin 3), 0)
    rfl
  · show c.dart ((1 : Fin 3), 1) = 2 * c.dart ((0 : Fin 3), 0) - c.dart ((1 : Fin 3), 0)
    linear_combination a01 + e01 + e03 - e11 + 2 * o00 - o10 + o20
  · show c.dart ((1 : Fin 3), 2) = c.dart ((1 : Fin 3), 0)
    linear_combination o10
  · show c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0)
    linear_combination e00
  · show c.dart ((2 : Fin 3), 0) = 2 * c.dart ((0 : Fin 3), 0) - c.dart ((1 : Fin 3), 0)
    linear_combination a01 + e01 + e03 + 2 * o00 - o10
  · show c.dart ((2 : Fin 3), 1) = c.dart ((0 : Fin 3), 0)
    linear_combination e02 + o00
  · show c.dart ((2 : Fin 3), 2) = 2 * c.dart ((0 : Fin 3), 0) - c.dart ((1 : Fin 3), 0)
    linear_combination a01 + e01 + e03 + 2 * o00 - o10 + o20
  · show c.dart ((2 : Fin 3), 3) = c.dart ((1 : Fin 3), 0)
    linear_combination e10

/-- In a Fox colouring of the standard diagram of the right-handed trefoil the colours of the
overcrossing strands at the first two crossings differ by an element killed by `3`. -/
theorem trefoilRight_rel {p : ℕ} (c : trefoilRight.FoxColouring p) :
    3 * c.dart ((0 : Fin 3), 0) - 3 * c.dart ((1 : Fin 3), 0) = 0 := by
  have e00 : c.dart ((1 : Fin 3), 3) = c.dart ((0 : Fin 3), 0) := c.dart_edge ((0 : Fin 3), 0)
  have e01 : c.dart ((1 : Fin 3), 2) = c.dart ((0 : Fin 3), 1) := c.dart_edge ((0 : Fin 3), 1)
  have e03 : c.dart ((2 : Fin 3), 0) = c.dart ((0 : Fin 3), 3) := c.dart_edge ((0 : Fin 3), 3)
  have e11 : c.dart ((2 : Fin 3), 2) = c.dart ((1 : Fin 3), 1) := c.dart_edge ((1 : Fin 3), 1)
  have o00 : c.dart ((0 : Fin 3), 2) = c.dart ((0 : Fin 3), 0) := c.dart_opp ((0 : Fin 3), 0) rfl
  have o10 : c.dart ((1 : Fin 3), 2) = c.dart ((1 : Fin 3), 0) := c.dart_opp ((1 : Fin 3), 0) rfl
  have o20 : c.dart ((2 : Fin 3), 2) = c.dart ((2 : Fin 3), 0) := c.dart_opp ((2 : Fin 3), 0) rfl
  have a01 : c.dart ((0 : Fin 3), 1) + c.dart ((0 : Fin 3), 3) = 2 * c.dart ((0 : Fin 3), 2) :=
    c.dart_add ((0 : Fin 3), 1) rfl
  have a11 : c.dart ((1 : Fin 3), 1) + c.dart ((1 : Fin 3), 3) = 2 * c.dart ((1 : Fin 3), 2) :=
    c.dart_add ((1 : Fin 3), 1) rfl
  linear_combination -a01 + a11 - e00 - e01 - e03 + e11 - 2 * o00 + 3 * o10 - o20

/-- The Fox colouring of the standard diagram of the right-handed trefoil with the colours `a` and
`b` on the overcrossing strands at the first two crossings. -/
def trefoilRightColouring {p : ℕ} (a b : ZMod p) (h : 3 * a - 3 * b = 0) :
    trefoilRight.FoxColouring p where
  dart := trefoilRightTable a b
  loop i := i.elim0
  dart_edge d := by fin_cases d <;> rfl
  dart_opp d := by
    fin_cases d
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
  dart_add d := by
    fin_cases d
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (2 * a - b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show 2 * a - b + (b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show 2 * a - b + (a) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (2 * a - b) = 2 * (b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (b) = 2 * (2 * a - b)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (a) = 2 * (2 * a - b)
      linear_combination -h

/-- The Fox colourings of the standard diagram of the right-handed trefoil correspond to the pairs
of colours whose difference is killed by `3`. -/
def trefoilRightEquiv (p : ℕ) :
    trefoilRight.FoxColouring p ≃ {x : ZMod p × ZMod p // 3 * x.1 - 3 * x.2 = 0} where
  toFun c := ⟨(c.dart ((0 : Fin 3), 0), c.dart ((1 : Fin 3), 0)), trefoilRight_rel c⟩
  invFun x := trefoilRightColouring x.1.1 x.1.2 x.2
  left_inv c :=
    FoxColouring.ext (funext fun d => (trefoilRight_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- The colours at the darts of the standard diagram of the figure-eight knot when the overcrossing
strands at the first two crossings have the colours `a` and `b`. -/
def figureEightTable {p : ℕ} (a b : ZMod p) : Fin 4 × ZMod 4 → ZMod p
  | (0, 0) => 2 * a - b
  | (0, 1) => a
  | (0, 2) => b
  | (0, 3) => a
  | (1, 0) => -a + 2 * b
  | (1, 1) => b
  | (1, 2) => a
  | (1, 3) => b
  | (2, 0) => b
  | (2, 1) => 2 * a - b
  | (2, 2) => -a + 2 * b
  | (2, 3) => 2 * a - b
  | (3, 0) => a
  | (3, 1) => -a + 2 * b
  | (3, 2) => 2 * a - b
  | (3, 3) => -a + 2 * b

/-- A Fox colouring of the standard diagram of the figure-eight knot is determined by the colours of
the overcrossing strands at the first two crossings. -/
theorem figureEight_dart {p : ℕ} (c : figureEight.FoxColouring p)
    (d : Fin 4 × ZMod 4) :
    c.dart d = figureEightTable (c.dart ((0 : Fin 4), 1)) (c.dart ((1 : Fin 4), 1)) d := by
  have e00 : c.dart ((2 : Fin 4), 3) = c.dart ((0 : Fin 4), 0) := c.dart_edge ((0 : Fin 4), 0)
  have e01 : c.dart ((3 : Fin 4), 0) = c.dart ((0 : Fin 4), 1) := c.dart_edge ((0 : Fin 4), 1)
  have e02 : c.dart ((1 : Fin 4), 3) = c.dart ((0 : Fin 4), 2) := c.dart_edge ((0 : Fin 4), 2)
  have e03 : c.dart ((1 : Fin 4), 2) = c.dart ((0 : Fin 4), 3) := c.dart_edge ((0 : Fin 4), 3)
  have e10 : c.dart ((3 : Fin 4), 3) = c.dart ((1 : Fin 4), 0) := c.dart_edge ((1 : Fin 4), 0)
  have e11 : c.dart ((2 : Fin 4), 0) = c.dart ((1 : Fin 4), 1) := c.dart_edge ((1 : Fin 4), 1)
  have e21 : c.dart ((3 : Fin 4), 2) = c.dart ((2 : Fin 4), 1) := c.dart_edge ((2 : Fin 4), 1)
  have e22 : c.dart ((3 : Fin 4), 1) = c.dart ((2 : Fin 4), 2) := c.dart_edge ((2 : Fin 4), 2)
  have o01 : c.dart ((0 : Fin 4), 3) = c.dart ((0 : Fin 4), 1) := c.dart_opp ((0 : Fin 4), 1) rfl
  have o11 : c.dart ((1 : Fin 4), 3) = c.dart ((1 : Fin 4), 1) := c.dart_opp ((1 : Fin 4), 1) rfl
  have o21 : c.dart ((2 : Fin 4), 3) = c.dart ((2 : Fin 4), 1) := c.dart_opp ((2 : Fin 4), 1) rfl
  have o31 : c.dart ((3 : Fin 4), 3) = c.dart ((3 : Fin 4), 1) := c.dart_opp ((3 : Fin 4), 1) rfl
  have a00 : c.dart ((0 : Fin 4), 0) + c.dart ((0 : Fin 4), 2) = 2 * c.dart ((0 : Fin 4), 1) :=
    c.dart_add ((0 : Fin 4), 0) rfl
  have a10 : c.dart ((1 : Fin 4), 0) + c.dart ((1 : Fin 4), 2) = 2 * c.dart ((1 : Fin 4), 1) :=
    c.dart_add ((1 : Fin 4), 0) rfl
  fin_cases d
  · show c.dart ((0 : Fin 4), 0) = 2 * c.dart ((0 : Fin 4), 1) - c.dart ((1 : Fin 4), 1)
    linear_combination a00 + e02 - o11
  · show c.dart ((0 : Fin 4), 1) = c.dart ((0 : Fin 4), 1)
    rfl
  · show c.dart ((0 : Fin 4), 2) = c.dart ((1 : Fin 4), 1)
    linear_combination -e02 + o11
  · show c.dart ((0 : Fin 4), 3) = c.dart ((0 : Fin 4), 1)
    linear_combination o01
  · show c.dart ((1 : Fin 4), 0) = -c.dart ((0 : Fin 4), 1) + 2 * c.dart ((1 : Fin 4), 1)
    linear_combination a10 - e03 - o01
  · show c.dart ((1 : Fin 4), 1) = c.dart ((1 : Fin 4), 1)
    rfl
  · show c.dart ((1 : Fin 4), 2) = c.dart ((0 : Fin 4), 1)
    linear_combination e03 + o01
  · show c.dart ((1 : Fin 4), 3) = c.dart ((1 : Fin 4), 1)
    linear_combination o11
  · show c.dart ((2 : Fin 4), 0) = c.dart ((1 : Fin 4), 1)
    linear_combination e11
  · show c.dart ((2 : Fin 4), 1) = 2 * c.dart ((0 : Fin 4), 1) - c.dart ((1 : Fin 4), 1)
    linear_combination a00 + e00 + e02 - o11 - o21
  · show c.dart ((2 : Fin 4), 2) = -c.dart ((0 : Fin 4), 1) + 2 * c.dart ((1 : Fin 4), 1)
    linear_combination a10 - e03 + e10 - e22 - o01 - o31
  · show c.dart ((2 : Fin 4), 3) = 2 * c.dart ((0 : Fin 4), 1) - c.dart ((1 : Fin 4), 1)
    linear_combination a00 + e00 + e02 - o11
  · show c.dart ((3 : Fin 4), 0) = c.dart ((0 : Fin 4), 1)
    linear_combination e01
  · show c.dart ((3 : Fin 4), 1) = -c.dart ((0 : Fin 4), 1) + 2 * c.dart ((1 : Fin 4), 1)
    linear_combination a10 - e03 + e10 - o01 - o31
  · show c.dart ((3 : Fin 4), 2) = 2 * c.dart ((0 : Fin 4), 1) - c.dart ((1 : Fin 4), 1)
    linear_combination a00 + e00 + e02 + e21 - o11 - o21
  · show c.dart ((3 : Fin 4), 3) = -c.dart ((0 : Fin 4), 1) + 2 * c.dart ((1 : Fin 4), 1)
    linear_combination a10 - e03 + e10 - o01

/-- In a Fox colouring of the standard diagram of the figure-eight knot the colours of the
overcrossing strands at the first two crossings differ by an element killed by `5`. -/
theorem figureEight_rel {p : ℕ} (c : figureEight.FoxColouring p) :
    5 * c.dart ((0 : Fin 4), 1) - 5 * c.dart ((1 : Fin 4), 1) = 0 := by
  have e00 : c.dart ((2 : Fin 4), 3) = c.dart ((0 : Fin 4), 0) := c.dart_edge ((0 : Fin 4), 0)
  have e01 : c.dart ((3 : Fin 4), 0) = c.dart ((0 : Fin 4), 1) := c.dart_edge ((0 : Fin 4), 1)
  have e02 : c.dart ((1 : Fin 4), 3) = c.dart ((0 : Fin 4), 2) := c.dart_edge ((0 : Fin 4), 2)
  have e03 : c.dart ((1 : Fin 4), 2) = c.dart ((0 : Fin 4), 3) := c.dart_edge ((0 : Fin 4), 3)
  have e10 : c.dart ((3 : Fin 4), 3) = c.dart ((1 : Fin 4), 0) := c.dart_edge ((1 : Fin 4), 0)
  have e21 : c.dart ((3 : Fin 4), 2) = c.dart ((2 : Fin 4), 1) := c.dart_edge ((2 : Fin 4), 1)
  have o01 : c.dart ((0 : Fin 4), 3) = c.dart ((0 : Fin 4), 1) := c.dart_opp ((0 : Fin 4), 1) rfl
  have o11 : c.dart ((1 : Fin 4), 3) = c.dart ((1 : Fin 4), 1) := c.dart_opp ((1 : Fin 4), 1) rfl
  have o21 : c.dart ((2 : Fin 4), 3) = c.dart ((2 : Fin 4), 1) := c.dart_opp ((2 : Fin 4), 1) rfl
  have o31 : c.dart ((3 : Fin 4), 3) = c.dart ((3 : Fin 4), 1) := c.dart_opp ((3 : Fin 4), 1) rfl
  have a00 : c.dart ((0 : Fin 4), 0) + c.dart ((0 : Fin 4), 2) = 2 * c.dart ((0 : Fin 4), 1) :=
    c.dart_add ((0 : Fin 4), 0) rfl
  have a10 : c.dart ((1 : Fin 4), 0) + c.dart ((1 : Fin 4), 2) = 2 * c.dart ((1 : Fin 4), 1) :=
    c.dart_add ((1 : Fin 4), 0) rfl
  have a30 : c.dart ((3 : Fin 4), 0) + c.dart ((3 : Fin 4), 2) = 2 * c.dart ((3 : Fin 4), 1) :=
    c.dart_add ((3 : Fin 4), 0) rfl
  linear_combination -a00 + 2 * a10 + a30 - e00 - e01 - e02 - 2 * e03 + 2 * e10 - e21 - 2 * o01
    + o11 + o21 - 2 * o31

/-- The Fox colouring of the standard diagram of the figure-eight knot with the colours `a` and `b`
on the overcrossing strands at the first two crossings. -/
def figureEightColouring {p : ℕ} (a b : ZMod p) (h : 5 * a - 5 * b = 0) :
    figureEight.FoxColouring p where
  dart := figureEightTable a b
  loop i := i.elim0
  dart_edge d := by fin_cases d <;> rfl
  dart_opp d := by
    fin_cases d
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
    · exact fun h' => absurd h' (by decide)
    · exact fun _ => rfl
  dart_add d := by
    fin_cases d
    · intro _
      show 2 * a - b + (b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (2 * a - b) = 2 * (a)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show -a + 2 * b + (a) = 2 * (b)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (-a + 2 * b) = 2 * (b)
      ring
    · exact fun h' => absurd h' (by decide)
    · intro _
      show b + (-a + 2 * b) = 2 * (2 * a - b)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show -a + 2 * b + (b) = 2 * (2 * a - b)
      linear_combination -h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show a + (2 * a - b) = 2 * (-a + 2 * b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)
    · intro _
      show 2 * a - b + (a) = 2 * (-a + 2 * b)
      linear_combination h
    · exact fun h' => absurd h' (by decide)

/-- The Fox colourings of the standard diagram of the figure-eight knot correspond to the pairs of
colours whose difference is killed by `5`. -/
def figureEightEquiv (p : ℕ) :
    figureEight.FoxColouring p ≃ {x : ZMod p × ZMod p // 5 * x.1 - 5 * x.2 = 0} where
  toFun c := ⟨(c.dart ((0 : Fin 4), 1), c.dart ((1 : Fin 4), 1)), figureEight_rel c⟩
  invFun x := figureEightColouring x.1.1 x.1.2 x.2
  left_inv c :=
    FoxColouring.ext (funext fun d => (figureEight_dart c d).symm) (funext fun i => i.elim0)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-! ### Examples -/

/-- The standard colouring of the trefoil with three colours: the three arcs of the diagram get
the three different colours. -/
theorem exists_trefoilLeft_three :
    ∃ c : trefoilLeft.FoxColouring 3, c.dart ((0 : Fin 3), 1) = 0 ∧
      c.dart ((1 : Fin 3), 1) = 1 ∧ c.dart ((2 : Fin 3), 1) = 2 :=
  ⟨trefoilLeftColouring 0 1 (by decide), rfl, rfl, by decide⟩

/-- Two arcs of the trefoil of one colour and the third of another do not form a colouring with
three colours. -/
theorem not_exists_trefoilLeft_three :
    ¬ ∃ c : trefoilLeft.FoxColouring 3, c.dart ((0 : Fin 3), 1) = 0 ∧
      c.dart ((1 : Fin 3), 1) = 0 ∧ c.dart ((2 : Fin 3), 1) = 1 := by
  rintro ⟨c, h0, h1, h2⟩
  have h : c.dart ((2 : Fin 3), 1) = 2 * c.dart ((0 : Fin 3), 1) - c.dart ((1 : Fin 3), 1) :=
    trefoilLeft_dart c ((2 : Fin 3), 1)
  rw [h0, h1, h2] at h
  exact absurd h (by decide)

/-- A colouring of the diagram of the unknot with one crossing uses a single colour. -/
theorem dart_eq_of_kink (p : ℕ) (c : kink.FoxColouring p) (d d' : kink.Dart) :
    c.dart d = c.dart d' :=
  (kink_dart c d).trans (kink_dart c d').symm

/-- Modulo `2` a colouring of the trefoil uses a single colour. -/
theorem dart_eq_of_trefoilLeft_two (c : trefoilLeft.FoxColouring 2)
    (d d' : trefoilLeft.Dart) : c.dart d = c.dart d' := by
  have key : ∀ a b : ZMod 2, 3 * a - 3 * b = 0 →
      ∀ d d' : Fin 3 × ZMod 4, trefoilLeftTable a b d = trefoilLeftTable a b d' := by decide
  rw [trefoilLeft_dart c d, trefoilLeft_dart c d']
  exact key _ _ (trefoilLeft_rel c) d d'

/-- Modulo `5` a colouring of the trefoil uses a single colour. -/
theorem dart_eq_of_trefoilLeft_five (c : trefoilLeft.FoxColouring 5)
    (d d' : trefoilLeft.Dart) : c.dart d = c.dart d' := by
  have key : ∀ a b : ZMod 5, 3 * a - 3 * b = 0 →
      ∀ d d' : Fin 3 × ZMod 4, trefoilLeftTable a b d = trefoilLeftTable a b d' := by decide
  rw [trefoilLeft_dart c d, trefoilLeft_dart c d']
  exact key _ _ (trefoilLeft_rel c) d d'

/-- The figure-eight knot has a colouring modulo `5` with four different colours on the four arcs
of its standard diagram. -/
theorem exists_figureEight_five :
    ∃ c : figureEight.FoxColouring 5, c.dart ((0 : Fin 4), 1) = 0 ∧
      c.dart ((1 : Fin 4), 1) = 1 ∧ c.dart ((2 : Fin 4), 1) = 4 ∧ c.dart ((3 : Fin 4), 1) = 2 :=
  ⟨figureEightColouring 0 1 (by decide), rfl, rfl, by decide, by decide⟩

/-- Modulo `3` a colouring of the figure-eight knot uses a single colour. -/
theorem dart_eq_of_figureEight_three (c : figureEight.FoxColouring 3)
    (d d' : figureEight.Dart) : c.dart d = c.dart d' := by
  have key : ∀ a b : ZMod 3, 5 * a - 5 * b = 0 →
      ∀ d d' : Fin 4 × ZMod 4, figureEightTable a b d = figureEightTable a b d' := by decide
  rw [figureEight_dart c d, figureEight_dart c d']
  exact key _ _ (figureEight_rel c) d d'

end FoxColouring

/-! ### The number of colourings -/

/-- The crossingless diagram of the unlink with `k` components has `p ^ k` colourings: each
component has a colour of its own. -/
theorem numFoxColourings_unlink (k p : ℕ) : (unlink k).numFoxColourings p = p ^ k := by
  have e : (unlink k).FoxColouring p ≃ (Fin k → ZMod p) :=
    { toFun := fun c => c.loop
      invFun := fun g => ⟨fun d => d.1.elim0, g, fun d => d.1.elim0, fun d => d.1.elim0,
        fun d => d.1.elim0⟩
      left_inv := fun c => FoxColouring.ext (funext fun d => d.1.elim0) rfl
      right_inv := fun _ => rfl }
  rw [numFoxColourings, Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- A diagram without crossings has `p ^ loops` colourings: its components are coloured
independently of each other. -/
theorem numFoxColourings_of_numCrossings_eq_zero (D : PD) (h : D.numCrossings = 0) (p : ℕ) :
    D.numFoxColourings p = p ^ D.loops := by
  have hempty : IsEmpty D.Dart := by
    have : IsEmpty D.Crossing := by
      unfold Crossing
      rw [h]
      infer_instance
    infer_instance
  have e : D.FoxColouring p ≃ (Fin D.loops → ZMod p) :=
    { toFun := fun c => c.loop
      invFun := fun g => ⟨fun d => isEmptyElim d, g, fun d => isEmptyElim d,
        fun d => isEmptyElim d, fun d => isEmptyElim d⟩
      left_inv := fun c => FoxColouring.ext (funext fun d => isEmptyElim d) rfl
      right_inv := fun _ => rfl }
  rw [numFoxColourings, Nat.card_congr e, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- The round circle has `p` colourings. -/
theorem numFoxColourings_unknot (p : ℕ) : unknot.numFoxColourings p = p := by
  rw [unknot, numFoxColourings_unlink, pow_one]

/-- The empty diagram has one colouring. -/
theorem numFoxColourings_empty (p : ℕ) : Example.empty.numFoxColourings p = 1 := by
  have h := numFoxColourings_unlink 0 p
  rwa [pow_zero] at h

/-- The diagram of the unknot with one positive crossing has `p` colourings, as many as the round
circle. -/
theorem numFoxColourings_kink (p : ℕ) : kink.numFoxColourings p = p := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.kinkEquiv p), Nat.card_zmod]

/-- The diagram of the unknot with one negative crossing has `p` colourings. -/
theorem numFoxColourings_kinkNeg (p : ℕ) : kinkNeg.numFoxColourings p = p := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.kinkNegEquiv p), Nat.card_zmod]

/-- The diagram of the unknot with two crossings has `p` colourings. -/
theorem numFoxColourings_twoCrossingUnknot (p : ℕ) :
    twoCrossingUnknot.numFoxColourings p = p := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.twoCrossingUnknotEquiv p), Nat.card_zmod]

/-- The Hopf link has four colourings modulo `2`: each component has a colour of its own. -/
theorem numFoxColourings_hopf_two : hopf.numFoxColourings 2 = 4 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.hopfEquiv 2), Nat.card_eq_fintype_card]
  decide

/-- The Hopf link has only the three constant colourings modulo `3`. -/
theorem numFoxColourings_hopf_three : hopf.numFoxColourings 3 = 3 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.hopfEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- The Hopf link has only the five constant colourings modulo `5`. -/
theorem numFoxColourings_hopf_five : hopf.numFoxColourings 5 = 5 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.hopfEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- The left-handed trefoil has nine colourings modulo `3`. -/
theorem numFoxColourings_trefoilLeft_three : trefoilLeft.numFoxColourings 3 = 9 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.trefoilLeftEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- The right-handed trefoil has nine colourings modulo `3`, as its mirror image. -/
theorem numFoxColourings_trefoilRight_three : trefoilRight.numFoxColourings 3 = 9 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.trefoilRightEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- The trefoil has only the two constant colourings modulo `2`. -/
theorem numFoxColourings_trefoilLeft_two : trefoilLeft.numFoxColourings 2 = 2 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.trefoilLeftEquiv 2), Nat.card_eq_fintype_card]
  decide

/-- The trefoil has only the five constant colourings modulo `5`. -/
theorem numFoxColourings_trefoilLeft_five : trefoilLeft.numFoxColourings 5 = 5 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.trefoilLeftEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- The figure-eight knot has twenty-five colourings modulo `5`. -/
theorem numFoxColourings_figureEight_five : figureEight.numFoxColourings 5 = 25 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.figureEightEquiv 5), Nat.card_eq_fintype_card]
  decide

/-- The figure-eight knot has only the three constant colourings modulo `3`. -/
theorem numFoxColourings_figureEight_three : figureEight.numFoxColourings 3 = 3 := by
  rw [numFoxColourings, Nat.card_congr (FoxColouring.figureEightEquiv 3), Nat.card_eq_fintype_card]
  decide

/-- The relation of type `(3, ∞)` and the `3`-move on the closed diagrams with two strands
twisted `0`, `1`, `2` and `3` times (the unlink of two components, the unknot, the Hopf link and
the trefoil), where joining the strands the other way gives the round circle: modulo `3` the
numbers of colourings for `0`, `1` and `2` half twists and for the round circle are equal except
the first, which is three times the others, and three half twists give the same number as
none. -/
theorem numFoxColourings_three_twists :
    (unlink 2).numFoxColourings 3 = 3 * kink.numFoxColourings 3 ∧
      kink.numFoxColourings 3 = hopf.numFoxColourings 3 ∧
      hopf.numFoxColourings 3 = unknot.numFoxColourings 3 ∧
      trefoilLeft.numFoxColourings 3 = (unlink 2).numFoxColourings 3 := by
  rw [numFoxColourings_unlink, numFoxColourings_kink, numFoxColourings_hopf_three,
    numFoxColourings_unknot, numFoxColourings_trefoilLeft_three]
  decide

/-- A diagram that is not empty has at least the `p` constant colourings. -/
theorem le_numFoxColourings (D : PD) (p : ℕ) [NeZero p]
    (h : D.numCrossings ≠ 0 ∨ D.loops ≠ 0) : p ≤ D.numFoxColourings p := by
  have := FoxColouring.finite D p
  have hinj : Function.Injective (FoxColouring.const D (p := p)) := by
    intro a b hab
    rcases h with h | h
    · exact congrArg (fun c : D.FoxColouring p => c.dart (⟨0, Nat.pos_of_ne_zero h⟩, 0)) hab
    · exact congrArg (fun c : D.FoxColouring p => c.loop ⟨0, Nat.pos_of_ne_zero h⟩) hab
  calc p = Nat.card (ZMod p) := (Nat.card_zmod p).symm
    _ ≤ Nat.card (D.FoxColouring p) := Nat.card_le_card_of_injective _ hinj

/-- Modulo a prime `p` the number of colourings is a power of `p`: the colourings form a vector
space over the field with `p` elements. -/
theorem exists_numFoxColourings_eq_pow (D : PD) (p : ℕ) [Fact p.Prime] :
    ∃ k, D.numFoxColourings p = p ^ k := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let S : AddSubgroup ((D.Dart → ZMod p) × (Fin D.loops → ZMod p)) :=
    { carrier := {x | (∀ d, x.1 (D.edge d) = x.1 d) ∧
        (∀ d, D.isOver d = true → x.1 (D.opp d) = x.1 d) ∧
        ∀ d, D.isOver d = false → x.1 d + x.1 (D.opp d) = 2 * x.1 (D.rot d)}
      add_mem' := by
        rintro x y ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
        refine ⟨fun d => ?_, fun d h => ?_, fun d h => ?_⟩
        · show x.1 (D.edge d) + y.1 (D.edge d) = x.1 d + y.1 d
          rw [hx1, hy1]
        · show x.1 (D.opp d) + y.1 (D.opp d) = x.1 d + y.1 d
          rw [hx2 d h, hy2 d h]
        · show x.1 d + y.1 d + (x.1 (D.opp d) + y.1 (D.opp d)) = 2 * (x.1 (D.rot d) + y.1 (D.rot d))
          linear_combination hx3 d h + hy3 d h
      zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => by
        show (0 : ZMod p) + 0 = 2 * 0
        ring⟩
      neg_mem' := by
        rintro x ⟨hx1, hx2, hx3⟩
        refine ⟨fun d => ?_, fun d h => ?_, fun d h => ?_⟩
        · show -x.1 (D.edge d) = -x.1 d
          rw [hx1]
        · show -x.1 (D.opp d) = -x.1 d
          rw [hx2 d h]
        · show -x.1 d + -x.1 (D.opp d) = 2 * -x.1 (D.rot d)
          linear_combination -hx3 d h }
  have e : D.FoxColouring p ≃ S :=
    { toFun := fun c => ⟨(c.dart, c.loop), c.dart_edge, c.dart_opp, c.dart_add⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdvd : Nat.card S ∣ Nat.card ((D.Dart → ZMod p) × (Fin D.loops → ZMod p)) :=
    AddSubgroup.card_addSubgroup_dvd_card S
  have hcard : Nat.card ((D.Dart → ZMod p) × (Fin D.loops → ZMod p)) =
      p ^ (Nat.card D.Dart + D.loops) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_add]
  rw [hcard] at hdvd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 hdvd
  exact ⟨k, (Nat.card_congr e).trans hk⟩

/-- The number of colourings does not depend on the labelling of the crossings and darts. -/
theorem numFoxColourings_eq_of_iso {D D' : PD} (h : D.Iso D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings does not change when a curl is added or removed, the first
Reidemeister move. -/
theorem numFoxColourings_eq_of_isOmega1 {D D' : PD} (h : D.IsOmega1 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings does not change when a strand is pushed over another strand or
pulled off it, the second Reidemeister move. -/
theorem numFoxColourings_eq_of_isOmega2 {D D' : PD} (h : D.IsOmega2 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings does not change when a strand is moved across a crossing of two
other strands, the third Reidemeister move. -/
theorem numFoxColourings_eq_of_isOmega3 {D D' : PD} (h : D.IsOmega3 D') (p : ℕ) :
    D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings is the same for two diagrams that differ by a Reidemeister move of
any of the three kinds: it belongs to the link, not to the diagram. -/
theorem numFoxColourings_eq_of_isReidemeisterMove {D D' : PD} (h : D.IsReidemeisterMove D')
    (p : ℕ) : D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings is the same for two diagrams that are joined by a finite sequence
of relabellings and Reidemeister moves. -/
theorem numFoxColourings_eq_of_reidemeisterEquivalent {D D' : PD}
    (h : D.ReidemeisterEquivalent D') (p : ℕ) : D.numFoxColourings p = D'.numFoxColourings p :=
  h.numFoxColourings_eq p

/-- The number of colourings is an invariant of links in space: two diagrams of one link, read
off any two of its regular projections, have the same number of colourings, by Reidemeister's
theorem.  So the number of Fox colourings of a link is well defined. -/
theorem numFoxColourings_eq_of_isDiagramOf {k : ℕ}
    {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) k}
    {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) (p : ℕ) : P.numFoxColourings p = P'.numFoxColourings p :=
  (h.reidemeisterEquivalent h').numFoxColourings_eq p

/-- The number of colourings is an invariant of links in the 3-sphere: diagrams of equivalent
links have the same number of colourings. -/
theorem numFoxColourings_eq_of_isDiagramOfSphere {k : ℕ}
    {K K' : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOfSphere o K)
    (h' : P'.IsDiagramOfSphere o' K') (hK : K.Equivalent K') (p : ℕ) :
    P.numFoxColourings p = P'.numFoxColourings p :=
  (h.planarChain h' hK).orientedReidemeisterEquivalent.reidemeisterEquivalent.numFoxColourings_eq
    p

/-- Modulo `1` every diagram has exactly one colouring. -/
theorem numFoxColourings_one (D : PD) : D.numFoxColourings 1 = 1 := by
  have : Subsingleton (D.FoxColouring 1) :=
    ⟨fun c c' => FoxColouring.ext (funext fun _ => Subsingleton.elim _ _)
      (funext fun _ => Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton (FoxColouring.const D 0)

open LaurentPolynomial LinkPoly

/-! ### The Jones polynomial at a sixth root of unity -/

section Jones

variable {R : Type*} [CommRing R] (ζ : Rˣ)

/-- For a unit `ζ` with `ζ ^ 4 - ζ ^ 2 + 1 = 0`: the relations between `ζ` and its inverse that
the computations below use. -/
private theorem twelfthRoot_relations (hζ : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0) :
    (ζ : R) * ((ζ⁻¹ : Rˣ) : R) = 1 ∧ (ζ : R) ^ 2 + ((ζ⁻¹ : Rˣ) : R) ^ 2 = 1 ∧
      ((ζ⁻¹ : Rˣ) : R) ^ 4 - ((ζ⁻¹ : Rˣ) : R) ^ 2 + 1 = 0 ∧ (ζ : R) ^ 6 = -1 ∧
      ((ζ⁻¹ : Rˣ) : R) ^ 6 = -1 := by
  have h1 : (ζ : R) * ((ζ⁻¹ : Rˣ) : R) = 1 := ζ.mul_inv
  generalize (ζ : R) = u at *
  generalize ((ζ⁻¹ : Rˣ) : R) = v at *
  have h4 : v ^ 4 - v ^ 2 + 1 = 0 := by
    linear_combination v ^ 4 * hζ - (u ^ 3 * v ^ 3 + u ^ 2 * v ^ 2 + u * v + 1) * h1
      + v ^ 2 * (u * v + 1) * h1
  refine ⟨h1, ?_, h4, ?_, ?_⟩
  · linear_combination v ^ 2 * hζ + (- u ^ 3 * v - u ^ 2 + u * v + 1) * h1
  · linear_combination (u ^ 2 + 1) * hζ
  · linear_combination (v ^ 2 + 1) * h4

/-- The value of a Laurent polynomial at a unit, for the powers of the variable. -/
private theorem eval₂_T_ofNat (n : ℕ) :
    eval₂ (Int.castRingHom R) ζ (T (n : ℤ)) = (ζ : R) ^ n ∧
      eval₂ (Int.castRingHom R) ζ (T (-(n : ℤ))) = ((ζ⁻¹ : Rˣ) : R) ^ n ∧
      eval₂ (Int.castRingHom R) ζ⁻¹ (T (n : ℤ)) = ((ζ⁻¹ : Rˣ) : R) ^ n ∧
      eval₂ (Int.castRingHom R) ζ⁻¹ (T (-(n : ℤ))) = (ζ : R) ^ n := by
  refine ⟨eval₂_T_n _ _ n, eval₂_T_neg_n _ _ n, eval₂_T_n _ _ n, ?_⟩
  rw [eval₂_T_neg_n, inv_inv]

/-- A diagram with Jones polynomial `1` and three colourings satisfies the relation. -/
theorem three_eq_jones_of_eq_one {D : PD} {o : D.Orientation} (hV : jones D o = 1)
    (hc : D.numFoxColourings 3 = 3) :
    ((D.numFoxColourings 3 : ℕ) : R) = 3 * eval₂ (Int.castRingHom R) ζ (jones D o) *
      eval₂ (Int.castRingHom R) ζ⁻¹ (jones D o) := by
  rw [hV, hc, map_one, map_one]
  norm_num

/-- The trivial links: `3 ^ (k + 1)` colourings modulo `3`, and the Jones polynomial
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ k`, whose value at `ζ` has square `3 ^ k`. -/
theorem numFoxColourings_three_unlink_eq_jones (hζ : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0) (k : ℕ)
    (o : (unlink (k + 1)).Orientation) :
    (((unlink (k + 1)).numFoxColourings 3 : ℕ) : R) =
      3 * eval₂ (Int.castRingHom R) ζ (jones (unlink (k + 1)) o) *
        eval₂ (Int.castRingHom R) ζ⁻¹ (jones (unlink (k + 1)) o) := by
  obtain ⟨h1, h2, -, -, -⟩ := twelfthRoot_relations ζ hζ
  have e := eval₂_T_ofNat ζ 1
  simp only [Nat.cast_one, pow_one] at e
  rw [numFoxColourings_unlink, JonesSanity.jones_unlink, map_pow, map_pow, map_sub, map_sub,
    map_neg, map_neg, e.1, e.2.1, e.2.2.1, e.2.2.2, mul_assoc, ← mul_pow, Nat.cast_pow, pow_succ']
  have h3 : (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) * (-((ζ⁻¹ : Rˣ) : R) - (ζ : R)) = 3 := by
    linear_combination h2 + 2 * h1
  rw [h3]
  norm_num

/-- The three diagrams of the unknot, with any orientation: three colourings modulo `3`, Jones
polynomial `1`. -/
theorem numFoxColourings_three_unknot_eq_jones (o : kink.Orientation) (o' : kinkNeg.Orientation)
    (o'' : twoCrossingUnknot.Orientation) :
    ((kink.numFoxColourings 3 : ℕ) : R) =
        3 * eval₂ (Int.castRingHom R) ζ (jones kink o) *
          eval₂ (Int.castRingHom R) ζ⁻¹ (jones kink o) ∧
      ((kinkNeg.numFoxColourings 3 : ℕ) : R) =
        3 * eval₂ (Int.castRingHom R) ζ (jones kinkNeg o') *
          eval₂ (Int.castRingHom R) ζ⁻¹ (jones kinkNeg o') ∧
      ((twoCrossingUnknot.numFoxColourings 3 : ℕ) : R) =
        3 * eval₂ (Int.castRingHom R) ζ (jones twoCrossingUnknot o'') *
          eval₂ (Int.castRingHom R) ζ⁻¹ (jones twoCrossingUnknot o'') :=
  ⟨three_eq_jones_of_eq_one ζ (JonesSanity.jones_kink o).2 (numFoxColourings_kink 3),
    three_eq_jones_of_eq_one ζ (JonesSanity.jones_kinkNeg o').2 (numFoxColourings_kinkNeg 3),
    three_eq_jones_of_eq_one ζ (JonesSanity.jones_twoCrossingUnknot o'').2
      (numFoxColourings_twoCrossingUnknot 3)⟩

/-- The Hopf link, with any orientation: three colourings modulo `3`, and the value of the Jones
polynomial at `ζ` has square `1`. -/
theorem numFoxColourings_three_hopf_eq_jones (hζ : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0)
    (o : hopf.Orientation) :
    ((hopf.numFoxColourings 3 : ℕ) : R) =
      3 * eval₂ (Int.castRingHom R) ζ (jones hopf o) *
        eval₂ (Int.castRingHom R) ζ⁻¹ (jones hopf o) := by
  obtain ⟨h1, h2, h4, h6, h6'⟩ := twelfthRoot_relations ζ hζ
  rw [numFoxColourings_hopf_three]
  rcases JonesSanity.jones_hopf o with ⟨-, hV⟩ | ⟨-, hV⟩ <;> rw [hV] <;>
    simp only [map_sub, map_neg, eval₂_T, zpow_neg, zpow_ofNat, inv_inv, ← inv_pow,
      Units.val_pow_eq_pow_val, pow_one] <;>
    generalize (ζ : R) = u at * <;>
    generalize ((ζ⁻¹ : Rˣ) : R) = v at *
  · have e1 : -u - u ^ 5 = -u ^ 3 := by linear_combination (-u) * hζ
    have e2 : -v - v ^ 5 = -v ^ 3 := by linear_combination (-v) * h4
    rw [e1, e2]
    push_cast
    linear_combination (-3 * (u ^ 2 * v ^ 2 + u * v + 1)) * h1
  · have e3 : -u ^ 5 - u = -u ^ 3 := by linear_combination (-u) * hζ
    have e4 : -v ^ 5 - v = -v ^ 3 := by linear_combination (-v) * h4
    rw [e3, e4]
    push_cast
    linear_combination (-3 * (u ^ 2 * v ^ 2 + u * v + 1)) * h1

/-- The two trefoils, with any orientation: nine colourings modulo `3`, and the value of the
Jones polynomial at `ζ` has square `3`. -/
theorem numFoxColourings_three_trefoil_eq_jones (hζ : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0)
    (o : trefoilLeft.Orientation) (o' : trefoilRight.Orientation) :
    ((trefoilLeft.numFoxColourings 3 : ℕ) : R) =
        3 * eval₂ (Int.castRingHom R) ζ (jones trefoilLeft o) *
          eval₂ (Int.castRingHom R) ζ⁻¹ (jones trefoilLeft o) ∧
      ((trefoilRight.numFoxColourings 3 : ℕ) : R) =
        3 * eval₂ (Int.castRingHom R) ζ (jones trefoilRight o') *
          eval₂ (Int.castRingHom R) ζ⁻¹ (jones trefoilRight o') := by
  obtain ⟨h1, h2, h4, h6, h6'⟩ := twelfthRoot_relations ζ hζ
  rw [numFoxColourings_trefoilLeft_three, numFoxColourings_trefoilRight_three,
    (JonesSanity.jones_trefoilLeft o).2, (JonesSanity.jones_trefoilRight o').2]
  simp only [map_add, map_sub, map_neg, eval₂_T, zpow_neg, zpow_ofNat, inv_inv, ← inv_pow,
    Units.val_pow_eq_pow_val]
  generalize (ζ : R) = u at *
  generalize ((ζ⁻¹ : Rˣ) : R) = v at *
  have e1 : -u ^ 8 + u ^ 6 + u ^ 2 = 2 * u ^ 2 - 1 := by linear_combination (1 - u ^ 2) * h6
  have e2 : -v ^ 8 + v ^ 6 + v ^ 2 = 2 * v ^ 2 - 1 := by linear_combination (1 - v ^ 2) * h6'
  have e3 : u ^ 2 + u ^ 6 - u ^ 8 = 2 * u ^ 2 - 1 := by linear_combination (1 - u ^ 2) * h6
  have e4 : v ^ 2 + v ^ 6 - v ^ 8 = 2 * v ^ 2 - 1 := by linear_combination (1 - v ^ 2) * h6'
  rw [e1, e2, e3, e4]
  constructor <;> push_cast <;> linear_combination (-12 * (u * v + 1)) * h1 + 6 * h2

/-- The figure-eight knot, with any orientation: three colourings modulo `3`, and the Jones
polynomial has the value `-1` at `ζ`. -/
theorem numFoxColourings_three_figureEight_eq_jones (hζ : (ζ : R) ^ 4 - (ζ : R) ^ 2 + 1 = 0)
    (o : figureEight.Orientation) :
    ((figureEight.numFoxColourings 3 : ℕ) : R) =
      3 * eval₂ (Int.castRingHom R) ζ (jones figureEight o) *
        eval₂ (Int.castRingHom R) ζ⁻¹ (jones figureEight o) := by
  obtain ⟨h1, h2, h4, h6, h6'⟩ := twelfthRoot_relations ζ hζ
  rw [numFoxColourings_figureEight_three, (JonesSanity.jones_figureEight o).2]
  simp only [map_add, map_sub, map_one, eval₂_T, zpow_neg, zpow_ofNat, inv_inv, ← inv_pow,
    Units.val_pow_eq_pow_val]
  generalize (ζ : R) = u at *
  generalize ((ζ⁻¹ : Rˣ) : R) = v at *
  have e1 : v ^ 4 - v ^ 2 + 1 - u ^ 2 + u ^ 4 = -1 := by linear_combination hζ + h4
  have e2 : u ^ 4 - u ^ 2 + 1 - v ^ 2 + v ^ 4 = -1 := by linear_combination hζ + h4
  rw [e1, e2]
  norm_num

end Jones

/-! ### The same relation over the complex numbers -/

/-- `e ^ (π i / 6)` is a root of `x ^ 4 - x ^ 2 + 1`. -/
private theorem exp_pi_div_six_pow {z : ℂ} (hz : z = Complex.exp (Real.pi * Complex.I / 6)) :
    z ^ 4 - z ^ 2 + 1 = 0 := by
  have h6 : z ^ 6 = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : ((6 : ℕ) : ℂ) * (Real.pi * Complex.I / 6) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  have h2 : z ^ 2 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hne : z ^ 2 + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [h2, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three] at hre
    norm_num at hre
  have h0 : (z ^ 2 + 1) * (z ^ 4 - z ^ 2 + 1) = 0 := by
    linear_combination h6
  exact (mul_eq_zero.1 h0).resolve_left hne

/-- `e ^ (π i / 6)` has norm one. -/
private theorem norm_exp_pi_div_six {z : ℂ} (hz : z = Complex.exp (Real.pi * Complex.I / 6)) :
    ‖z‖ = 1 := by
  have h : (Real.pi * Complex.I / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, h, Complex.norm_exp_ofReal_mul_I]

/-- For a complex number `ζ` of norm one, the product of the values of an integer Laurent
polynomial at `ζ` and at `ζ⁻¹` is the square of the norm of its value at `ζ`. -/
private theorem eval₂_mul_eval₂_inv (ζ : ℂˣ) (h : ‖(ζ : ℂ)‖ = 1) (V : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom ℂ) ζ V * eval₂ (Int.castRingHom ℂ) ζ⁻¹ V =
      ((‖eval₂ (Int.castRingHom ℂ) ζ V‖ ^ 2 : ℝ) : ℂ) := by
  have hinv : ((ζ⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) (ζ : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, h]
    simp
  have hconj : eval₂ (Int.castRingHom ℂ) ζ⁻¹ V =
      (starRingEnd ℂ) (eval₂ (Int.castRingHom ℂ) ζ V) := by
    induction V using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      rw [eval₂_C_mul_T, eval₂_C_mul_T, map_mul, Units.val_zpow_eq_zpow_val,
        Units.val_zpow_eq_zpow_val, hinv, map_zpow₀]
      simp
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- From the algebraic form of the relation to the form with the norm. -/
private theorem natCast_eq_three_mul_norm_sq {ζ : ℂˣ} (hζ : ‖(ζ : ℂ)‖ = 1) {n : ℕ}
    {V : ℤ[T;T⁻¹]}
    (h : (n : ℂ) = 3 * eval₂ (Int.castRingHom ℂ) ζ V * eval₂ (Int.castRingHom ℂ) ζ⁻¹ V) :
    (n : ℝ) = 3 * ‖eval₂ (Int.castRingHom ℂ) ζ V‖ ^ 2 := by
  rw [mul_assoc, eval₂_mul_eval₂_inv _ hζ] at h
  exact_mod_cast h

/-- The relation between the number of Fox colourings modulo `3` and the Jones polynomial,
`col₃ = 3 |V(e ^ (π i / 3))|²`, holds on the standard diagrams with any orientation: the trivial
links, three diagrams of the unknot, the Hopf link, the two trefoils and the figure-eight knot.
The Jones polynomial is a polynomial in `t ^ (1 / 2)`, which is given the value
`ζ = e ^ (π i / 6)`. -/
theorem numFoxColourings_three_eq_norm_jones (ζ : ℂˣ)
    (hζ : (ζ : ℂ) = Complex.exp (Real.pi * Complex.I / 6)) :
    (∀ (k : ℕ) (o : (unlink (k + 1)).Orientation),
      ((unlink (k + 1)).numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones (unlink (k + 1)) o)‖ ^ 2) ∧
      (∀ o : kink.Orientation, (kink.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones kink o)‖ ^ 2) ∧
      (∀ o : kinkNeg.Orientation, (kinkNeg.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones kinkNeg o)‖ ^ 2) ∧
      (∀ o : twoCrossingUnknot.Orientation, (twoCrossingUnknot.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones twoCrossingUnknot o)‖ ^ 2) ∧
      (∀ o : hopf.Orientation, (hopf.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones hopf o)‖ ^ 2) ∧
      (∀ o : trefoilLeft.Orientation, (trefoilLeft.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones trefoilLeft o)‖ ^ 2) ∧
      (∀ o : trefoilRight.Orientation, (trefoilRight.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones trefoilRight o)‖ ^ 2) ∧
      ∀ o : figureEight.Orientation, (figureEight.numFoxColourings 3 : ℝ) =
        3 * ‖eval₂ (Int.castRingHom ℂ) ζ (jones figureEight o)‖ ^ 2 :=
  have h := exp_pi_div_six_pow hζ
  have hn := norm_exp_pi_div_six hζ
  ⟨fun k o => natCast_eq_three_mul_norm_sq hn (numFoxColourings_three_unlink_eq_jones _ h k o),
    fun o => natCast_eq_three_mul_norm_sq hn
      (numFoxColourings_three_unknot_eq_jones _ o kinkNegOrientation
        twoCrossingUnknotOrientation).1,
    fun o => natCast_eq_three_mul_norm_sq hn
      (numFoxColourings_three_unknot_eq_jones _ Example.kinkOrientation o
        twoCrossingUnknotOrientation).2.1,
    fun o => natCast_eq_three_mul_norm_sq hn
      (numFoxColourings_three_unknot_eq_jones _ Example.kinkOrientation kinkNegOrientation
        o).2.2,
    fun o => natCast_eq_three_mul_norm_sq hn (numFoxColourings_three_hopf_eq_jones _ h o),
    fun o => natCast_eq_three_mul_norm_sq hn
      (numFoxColourings_three_trefoil_eq_jones _ h o trefoilRightOrientation).1,
    fun o => natCast_eq_three_mul_norm_sq hn
      (numFoxColourings_three_trefoil_eq_jones _ h trefoilLeftOrientation o).2,
    fun o => natCast_eq_three_mul_norm_sq hn (numFoxColourings_three_figureEight_eq_jones _ h o)⟩

/-! ### The Kauffman polynomial at `a = 1` and `z = 2 cos (2π / 5)` -/

section Kauffman

/-- The number `2 cos (2π / 5)`, the sum of the fifth roots of unity `e ^ (2πi / 5)` and
`e ^ (-2πi / 5)`, is a root of `z ^ 2 + z - 1`. -/
private theorem two_cos_sq_add :
    (2 * Real.cos (2 * Real.pi / 5)) ^ 2 + 2 * Real.cos (2 * Real.pi / 5) = 1 := by
  have h5 : 4 * Real.cos (Real.pi / 5) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1 = 0 :=
    Real.quadratic_root_cos_pi_div_five
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  linear_combination (4 * Real.cos (Real.pi / 5) ^ 2 + 2 * Real.cos (Real.pi / 5) - 1) * h5

/-- The formula relating the Kauffman polynomial and the number of colourings modulo `5`, on the
standard diagrams of the unknot, without crossings and with a curl, of the unlink of two
components, of the Hopf link and of the trefoil: the number of colourings is five times the
square of the value of the Kauffman polynomial at `a = 1` and
`z = e ^ (2πi / 5) + e ^ (-2πi / 5) = 2 cos (2π / 5)`, a real number, for every function with
the properties of the Kauffman polynomial at these parameters and every direction of the
diagram. -/
theorem numFoxColourings_five_eq_kauffmanF {F : (Σ D : PD, D.Orientation) → ℝ}
    (hF : IsKauffmanF (1 : ℝˣ) (2 * Real.cos (2 * Real.pi / 5)) F) :
    (∀ o, (unknot.numFoxColourings 5 : ℝ) = 5 * F ⟨unknot, o⟩ ^ 2) ∧
      (∀ o, (kink.numFoxColourings 5 : ℝ) = 5 * F ⟨kink, o⟩ ^ 2) ∧
      (∀ o, ((unlink 2).numFoxColourings 5 : ℝ) = 5 * F ⟨unlink 2, o⟩ ^ 2) ∧
      (∀ o, (hopf.numFoxColourings 5 : ℝ) = 5 * F ⟨hopf, o⟩ ^ 2) ∧
      ∀ o, (trefoilLeft.numFoxColourings 5 : ℝ) = 5 * F ⟨trefoilLeft, o⟩ ^ 2 := by
  obtain ⟨Λ, hΛ, hFΛ⟩ := isKauffmanF_iff.1 hF
  have hΛ := isKauffmanLambda_iff.1 hΛ
  have hz := two_cos_sq_add
  set z : ℝ := 2 * Real.cos (2 * Real.pi / 5)
  have hval : ∀ (D : PD) (o : D.Orientation), D.IsPlanar → F ⟨D, o⟩ = Λ D := fun D o _ => by
    rw [hFΛ D o, one_zpow, Units.val_one, one_mul]
  obtain ⟨hk, -, hu, hh, ht⟩ := KauffmanWitness.skein_values Λ 1 1 z 1
    (fun D D' _ _ => hΛ.1 D D') hΛ.2.1
    (fun D D' _ _ hc => by simpa using hΛ.2.2.1 D D' hc)
    (fun D D' _ _ hc => by simpa using hΛ.2.2.2.1 D D' hc)
    (fun Dp Dm D0 Di _ _ _ _ hq => by
      rw [one_mul, one_mul]
      exact hΛ.2.2.2.2 Dp Dm D0 Di hq)
  have h1 : Λ unknot = 1 := hΛ.2.1 unknot rfl rfl
  have hk' : Λ kink = 1 := hk
  have hu' : Λ (unlink 2) = 2 * z + 1 := by
    have hu2 : z * Λ (unlink 2) = 1 + 1 * 1 - 1 * z := hu
    linear_combination (z + 1) * hu2 - (Λ (unlink 2) + 1) * hz
  have hh' : Λ hopf = -1 := by
    have hh2 : Λ hopf + 1 * Λ (unlink 2) = z * (1 + 1 * 1) := hh
    linear_combination hh2 - hu'
  have ht' : Λ trefoilLeft = -1 := by
    have ht2 : Λ trefoilLeft + 1 * 1 = z * (1 * 1 + 1 * Λ hopf) := ht
    linear_combination ht2 + z * hh'
  refine ⟨fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_, fun o => ?_⟩
  · rw [hval _ o (KauffmanWitness.isPlanar_unlink 1), h1, numFoxColourings_unknot]
    norm_num
  · rw [hval _ o KauffmanWitness.isPlanar_kink.1, hk', numFoxColourings_kink]
    norm_num
  · rw [hval _ o (KauffmanWitness.isPlanar_unlink 2), hu', numFoxColourings_unlink]
    push_cast
    linear_combination (-20 : ℝ) * hz
  · rw [hval _ o KauffmanWitness.isPlanar_hopf.1, hh', numFoxColourings_hopf_five]
    norm_num
  · rw [hval _ o KauffmanWitness.isPlanar_trefoilLeft.1, ht', numFoxColourings_trefoilLeft_five]
    norm_num

end Kauffman

end PD

end Diagram

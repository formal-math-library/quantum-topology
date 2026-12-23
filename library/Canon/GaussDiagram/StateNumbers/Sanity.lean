import Canon.GaussDiagram.StateNumbers
import Canon.GaussDiagram.States.Sanity
import Canon.GaussDiagram.StateCurve.Sanity

/-!
# Tests for the numbers `|s|` and `p(s)` of a state of a Gauss diagram

The table of the source for the left trefoil and the value of the state sum built from it, the
right trefoil, the unknot, the curl, the Hopf link and the figure-eight knot; the values on the
state of the signs, on the constant state and on the opposite state; bounds, parity and
positivity; the behaviour under the mirror image and under reversal of the circles; and states
that the pair does not tell apart.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The two numbers are the count `GaussDiagramB.stateCircles` and the weight. -/
theorem stateNumbers_eq (G : GaussDiagramB n) (s : G.State) :
    G.stateNumbers s = (G.stateCircles s, G.stateWeight s) :=
  Prod.ext (natCard_connectedComponent_curveGraph G s) rfl

/-! ### The examples of the source -/

/-- The table of the source for the left trefoil, whose three arrows are negative.  The state of
value `1` everywhere has two closed curves and `p = -3`; a state with one value `-1` has one
closed curve and `p = -1`; a state with two values `-1` has two closed curves and `p = 1`; the
state of value `-1` everywhere, which is the state of the signs, has three closed curves and
`p = 3`. -/
theorem stateNumbers_trefoilDiagram : ∀ s : (trefoilDiagram (-1)).State,
    (trefoilDiagram (-1)).stateNumbers s =
      if (Finset.univ.filter fun c => s c = -1).card = 0 then (2, -3)
      else if (Finset.univ.filter fun c => s c = -1).card = 1 then (1, -1)
      else if (Finset.univ.filter fun c => s c = -1).card = 2 then (2, 1) else (3, 3) := by
  simp only [stateNumbers_eq]; decide

/-- On the right trefoil, whose three arrows are positive, the closed curves are those of the left
trefoil and the second number changes sign: the state of value `1` everywhere, now the state of
the signs, has two closed curves and `p = 3`. -/
theorem stateNumbers_trefoilDiagram_pos : ∀ s : (trefoilDiagram 1).State,
    (trefoilDiagram 1).stateNumbers s =
      if (Finset.univ.filter fun c => s c = -1).card = 0 then (2, 3)
      else if (Finset.univ.filter fun c => s c = -1).card = 1 then (1, 1)
      else if (Finset.univ.filter fun c => s c = -1).card = 2 then (2, -1) else (3, -3) := by
  simp only [stateNumbers_eq]; decide

/-- The value that the source computes from its table for the left trefoil: with `(|s|, p(s))`
the pair of a state, the sum over the eight states of `T ^ (-p s) * (-T ^ (-2) - T ^ 2) ^ (|s| - 1)`,
multiplied by `(-1) ^ w * T ^ (3 * w)` with the writhe `w = -3`, is
`T ^ (-4) + T ^ (-12) - T ^ (-16)`; with `T = t ^ (1 / 4)` this is `t⁻¹ + t⁻³ - t⁻⁴`, the Jones
polynomial of the left trefoil. -/
theorem stateSum_stateNumbers_trefoilDiagram :
    (((-1 : ℤˣ) ^ (trefoilDiagram (-1)).writhe : ℤˣ) : ℤ) •
        (LaurentPolynomial.T (3 * (trefoilDiagram (-1)).writhe) *
          ∑ s : (trefoilDiagram (-1)).State,
            LaurentPolynomial.T (-((trefoilDiagram (-1)).stateNumbers s).2) *
              (-LaurentPolynomial.T (-2) - LaurentPolynomial.T 2) ^
                (((trefoilDiagram (-1)).stateNumbers s).1 - 1)) =
      (LaurentPolynomial.T (-4) + LaurentPolynomial.T (-12) - LaurentPolynomial.T (-16) :
        LaurentPolynomial ℤ) :=
  by simp only [stateNumbers_eq]; exact stateSum_trefoilDiagram

/-- The circle without arrows has one state, with one closed curve and `p = 0`. -/
theorem stateNumbers_unknotDiagram :
    ∀ s : unknotDiagram.State, unknotDiagram.stateNumbers s = (1, 0) := by
  simp only [stateNumbers_eq]; decide

/-- The curl, one arrow of sign `σ` on one circle: the value `1` cuts the circle into two closed
curves and the value `-1` leaves one; the second number is the value of the state times `σ`. -/
theorem stateNumbers_kinkDiagram : ∀ (σ : ℤˣ) (s : (kinkDiagram σ).State),
    (kinkDiagram σ).stateNumbers s = (if s 0 = 1 then 2 else 1, (s 0 : ℤ) * (σ : ℤ)) := by
  simp only [stateNumbers_eq]; decide

/-- The Hopf link with two positive crossings, a diagram on two circles: two closed curves when
the state takes the same value on the two arrows and one otherwise, and the second number is the
sum of the two values. -/
theorem stateNumbers_hopfDiagram : ∀ s : (hopfDiagram 1).State,
    (hopfDiagram 1).stateNumbers s = (if s 0 = s 1 then 2 else 1, (s 0 : ℤ) + (s 1 : ℤ)) := by
  simp only [stateNumbers_eq]; decide

/-- The figure-eight knot, with two positive and two negative arrows: the state of the signs has
three closed curves and `p = 4`, and the state of value `1` everywhere has three closed curves and
`p = 0`. -/
theorem stateNumbers_figureEightDiagram :
    figureEightDiagram.stateNumbers figureEightDiagram.sign = (3, 4) ∧
      figureEightDiagram.stateNumbers (fun _ => 1) = (3, 0) := by
  simp only [stateNumbers_eq]; decide

/-! ### Values on special states -/

/-- The signs of the arrows form a state, and its second number is the number of arrows. -/
theorem stateNumbers_sign_snd (G : GaussDiagramB n) : (G.stateNumbers G.sign).2 = G.arrows :=
  stateWeight_sign G

/-- On the state of value `1` everywhere the second number is the writhe. -/
theorem stateNumbers_one_snd (G : GaussDiagramB n) :
    (G.stateNumbers fun _ => 1).2 = G.writhe :=
  stateWeight_one G

/-- Passing to the opposite state changes the sign of the second number. -/
theorem stateNumbers_neg_snd (G : GaussDiagramB n) (s : G.State) :
    (G.stateNumbers fun c => -s c).2 = -(G.stateNumbers s).2 :=
  stateWeight_neg G s

/-- The first number is not kept by passing to the opposite state: on the left trefoil the state
of value `1` everywhere has two closed curves and the opposite state has three. -/
theorem stateNumbers_neg_fst_ne :
    ((trefoilDiagram (-1)).stateNumbers fun _ => -1).1 ≠
      ((trefoilDiagram (-1)).stateNumbers fun _ => 1).1 := by
  simp only [stateNumbers_eq]; decide

/-! ### Bounds -/

/-- The second number lies between minus the number of arrows and the number of arrows. -/
theorem abs_stateNumbers_snd_le (G : GaussDiagramB n) (s : G.State) :
    |(G.stateNumbers s).2| ≤ G.arrows :=
  abs_stateWeight_le G s

/-- The second number has the parity of the number of arrows. -/
theorem stateNumbers_snd_emod_two (G : GaussDiagramB n) (s : G.State) :
    (G.stateNumbers s).2 % 2 = (G.arrows : ℤ) % 2 :=
  stateWeight_emod_two G s

/-- On a diagram with at least one circle every state has at least one closed curve, so the
exponent `|s| - 1` of the state sum is never cut off. -/
theorem stateNumbers_fst_pos (G : GaussDiagramB n) (hn : 0 < n) (s : G.State) :
    0 < (G.stateNumbers s).1 :=
  (stateNumbers_eq G s) ▸ stateCircles_pos G hn s

/-- The diagram without circles has no closed curve. -/
theorem stateNumbers_emptyDiagram :
    ∀ s : emptyDiagram.State, emptyDiagram.stateNumbers s = (0, 0) := by
  simp only [stateNumbers_eq]; decide

/-! ### Symmetries -/

/-- The first number does not look at the signs of the arrows. -/
theorem stateNumbers_fst_sign_irrelevant (G : GaussDiagramB n) (f : Fin G.arrows → ℤˣ)
    (s : Fin G.arrows → ℤˣ) :
    (stateNumbers { G with sign := f } s).1 = (G.stateNumbers s).1 := by
  simp only [stateNumbers_eq]; rfl

/-- The mirror image, in which every arrow is reversed and every sign changed, keeps the number of
closed curves of every state and changes the sign of its second number. -/
theorem stateNumbers_mirror (G : GaussDiagramB n) (s : G.State) :
    G.mirror.stateNumbers s = ((G.stateNumbers s).1, -(G.stateNumbers s).2) :=
  by
  rw [stateNumbers_eq G.mirror s, stateNumbers_eq G s]
  exact Prod.ext (stateCircles_mirror G s) (stateWeight_mirror G s)

/-- Running through the circles in the opposite direction changes neither number. -/
theorem stateNumbers_reverse (G : GaussDiagramB n) (s : G.State) :
    G.reverse.stateNumbers s = G.stateNumbers s :=
  by
  rw [stateNumbers_eq G.reverse s, stateNumbers_eq G s]
  exact Prod.ext (stateCircles_reverse G s) rfl

/-! ### What the pair does not see -/

/-- Different states may have the same pair: on the left trefoil the three states with exactly one
value `-1` all have one closed curve and `p = -1`. -/
theorem stateNumbers_not_injective :
    ¬ Function.Injective (trefoilDiagram (-1)).stateNumbers := by
  simp only [Function.Injective, stateNumbers_eq]; decide

/-- The pair is not the same for all states. -/
theorem stateNumbers_not_constant :
    ¬ ∀ s s' : (trefoilDiagram (-1)).State,
      (trefoilDiagram (-1)).stateNumbers s = (trefoilDiagram (-1)).stateNumbers s' := by
  simp only [stateNumbers_eq]; decide

/-- Neither number determines the other: on the left trefoil the states with `p = -3` and with
`p = 1` both have two closed curves, and on the right trefoil the state of two closed curves with
all values `1` has `p = 3`. -/
theorem stateNumbers_fst_eq_snd_ne :
    ∃ s s' : (trefoilDiagram (-1)).State,
      ((trefoilDiagram (-1)).stateNumbers s).1 = ((trefoilDiagram (-1)).stateNumbers s').1 ∧
        ((trefoilDiagram (-1)).stateNumbers s).2 ≠ ((trefoilDiagram (-1)).stateNumbers s').2 := by
  simp only [stateNumbers_eq]; decide

end GaussDiagramB

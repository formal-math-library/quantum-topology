/-
Linear functionals on chord diagrams whose value depends only on the number of chords.
-/
import Canon.Lemmas.ChordDiagram.DegreeGE
import Canon.Lemmas.ChordDiagram.OrderFunctional

/-!
# Functionals of the number of chords

A function `g` of the number of chords gives a linear functional on the space of chord diagrams
on a circle, `ChordDiagram.Space.orderFunctional R g`: its value at the class of a diagram with `n`
chords is `g n`. The product of two diagrams has as many chords as the two diagrams together, so
the value at a product of two diagrams is `g (m + n)`.
-/

noncomputable section

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The linear functional on the space of chord diagrams on a circle whose value at the class of
a diagram with `n` chords is `g n`. -/
def Space.orderFunctional (g : ℕ → R) : Module.Dual R (Space R 1) :=
  (fourTerm R 1).liftQ (Finsupp.linearCombination R fun D : OnCircles 1 => g D.order)
    (fourTerm_le_ker_linearCombination_order R 1 g)

/-- The value of a functional of the number of chords at the class of a diagram. -/
theorem Space.orderFunctional_of (g : ℕ → R) (D : OnCircles 1) :
    Space.orderFunctional R g (Space.of R D) = g D.order := by
  have h : Space.orderFunctional R g (Space.of R D)
      = Finsupp.linearCombination R (fun D : OnCircles 1 => g D.order) (Finsupp.single D 1) :=
    rfl
  rw [h, Finsupp.linearCombination_single, one_smul]

/-- The value of a functional of the number of chords at the product of two diagrams. -/
theorem Space.orderFunctional_of_mul_of (g : ℕ → R) (D E : OnCircles 1) :
    Space.orderFunctional R g (Space.of R D * Space.of R E) = g (D.order + E.order) := by
  obtain ⟨F, hF, hord⟩ := Space.exists_of_mul_of R D E
  rw [hF, Space.orderFunctional_of, hord]

/-- The value of a functional of the number of chords at the unit of the algebra of chord
diagrams. -/
theorem Space.orderFunctional_one (g : ℕ → R) : Space.orderFunctional R g 1 = g 0 := by
  rw [Space.one_eq_of, Space.orderFunctional_of, OnCircles.order_mk_empty]

end ChordDiagram

end

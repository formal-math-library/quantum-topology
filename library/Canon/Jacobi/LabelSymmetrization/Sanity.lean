import Canon.Jacobi.LabelSymmetrization
import Canon.Jacobi.SymmetrizationAt.Sanity

/-!
# Tests for the symmetrization with respect to a label

* The map is the symmetrization map at a site, for a label with link relations placed on a
  circle.
* Its value on a diagram is the average, over the orderings of the legs with the label, of the
  diagrams with these legs on the new circle; a diagram with at most two such legs is sent to
  itself, its legs placed on the circle.
* The total coefficient of the diagrams without trivalent vertices is `1`: an average is taken,
  not a sum. The degree is kept, and the map is surjective.
* Examples with one label: the strut gives the circle with one chord, which is not zero; two
  struts give two thirds of two chords side by side plus one third of two crossing chords, and
  not the two chords side by side alone.
* An example with two labels: the edge between the two labels is sent to itself, and the second
  label stays a label.
-/

noncomputable section

namespace Jacobi

namespace LabelSymmetrizationSanity

open TangleSpace TangleDiagram SymmetrizationAtSanity

section general

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  (y : S) (hy : κ y = SiteKind.circledAsterisk)

/-- The symmetrization with respect to a label is the symmetrization map at the site of the
label, from a label with link relations to a circle. -/
theorem labelSymmetrization_eq_symmetrizationAt :
    labelSymmetrization k κ y hy = symmetrizationAt k y κ (Function.update κ y SiteKind.circle)
      (Or.inr ⟨Or.inr hy, Function.update_self y SiteKind.circle κ⟩)
      (fun _ ht => Function.update_of_ne ht SiteKind.circle κ) :=
  rfl

/-- In the target the label `y` has become a circle of the skeleton, and the other components
and labels are unchanged. -/
theorem update_kind (t : S) :
    Function.update κ y SiteKind.circle t = if t = y then SiteKind.circle else κ t := by
  by_cases h : t = y
  · rw [if_pos h, h, Function.update_self]
  · rw [if_neg h, Function.update_of_ne h]

/-- The value on a diagram with `n` legs labelled `y`: the sum of the diagrams with these legs
on the circle in all `n!` orders, divided by `n!`. -/
theorem labelSymmetrization_of (D : TangleDiagram S) :
    labelSymmetrization k κ y hy (of k κ D) =
      ((D.numLegs y).factorial : k)⁻¹ •
        ((D.legs y).permutations.map fun l =>
          of k (Function.update κ y SiteKind.circle) (D.setLegs y l)).sum :=
  symmetrizationAt_of _ _ D

/-- A diagram with at most two legs labelled `y` is sent to itself, with these legs on the
circle: all ways of gluing two legs to a circle agree. -/
theorem labelSymmetrization_of_numLegs_le_two (D : TangleDiagram S) (hn : D.numLegs y ≤ 2) :
    labelSymmetrization k κ y hy (of k κ D) = of k (Function.update κ y SiteKind.circle) D :=
  symmetrizationAt_of_numLegs_le_two _ _ (Function.update_self y SiteKind.circle κ) D hn

/-- The total coefficient of the diagrams without trivalent vertices in the symmetrization of
such a diagram is `1`: an average is taken, not a sum. -/
theorem vertexFree_labelSymmetrization_of (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    vertexFree k (Function.update κ y SiteKind.circle) (Fintype.card D.L)
      (labelSymmetrization k κ y hy (of k κ D)) = 1 :=
  vertexFree_symmetrizationAt_of _ _ D hD

/-- The symmetrization of a diagram without trivalent vertices is not zero. -/
theorem labelSymmetrization_of_ne_zero (D : TangleDiagram S) (hD : Fintype.card D.V = 0) :
    labelSymmetrization k κ y hy (of k κ D) ≠ 0 :=
  symmetrizationAt_of_ne_zero _ _ D hD

/-- The symmetrization keeps the degree. -/
theorem labelSymmetrization_mem_degreePart (n : ℕ) (x : TangleSpace k κ)
    (hx : x ∈ degreePart k κ n) :
    labelSymmetrization k κ y hy x ∈ degreePart k (Function.update κ y SiteKind.circle) n :=
  symmetrizationAt_mem_degreePart_of_mem _ _ n x hx

/-- The symmetrization is surjective: every diagram with legs on the new circle is, up to
diagrams with fewer legs there, the symmetrization of itself. -/
theorem labelSymmetrization_surjective : Function.Surjective (labelSymmetrization k κ y hy) :=
  symmetrizationAt_surjective _ _

end general

section examples

/-- The strut with both legs labelled: its symmetrization is the circle with one chord. -/
theorem labelSymmetrization_strut :
    labelSymmetrization ℚ (fun _ : Unit => SiteKind.circledAsterisk) () rfl
      (of ℚ _ SmallDiagram.strut) = of ℚ _ SmallDiagram.strut :=
  labelSymmetrization_of_numLegs_le_two _ _ _ SmallDiagram.strut (by decide)

/-- The symmetrization of the strut is not zero. -/
theorem labelSymmetrization_strut_ne_zero :
    labelSymmetrization ℚ (fun _ : Unit => SiteKind.circledAsterisk) () rfl
      (of ℚ _ SmallDiagram.strut) ≠ 0 :=
  labelSymmetrization_of_ne_zero _ _ _ SmallDiagram.strut rfl

/-- Two struts placed on a circle of any name: of the twenty-four orderings of the four legs,
sixteen give two chords side by side and eight give two crossing chords. -/
private theorem symmetrizationAt_parallelChords (κ κ' : Unit → SiteKind)
    (h : κ' = fun _ => SiteKind.circle)
    (hs : (κ () = SiteKind.asterisk ∧ κ' () = SiteKind.interval) ∨
      ((κ () = SiteKind.asterisk ∨ κ () = SiteKind.circledAsterisk) ∧ κ' () = SiteKind.circle))
    (hκ : ∀ t, t ≠ () → κ' t = κ t) :
    symmetrizationAt ℚ () κ κ' hs hκ (of ℚ _ SmallDiagram.parallelChords) =
      (2 / 3 : ℚ) • of ℚ _ SmallDiagram.parallelChords +
        (1 / 3 : ℚ) • of ℚ _ SmallDiagram.crossedChords := by
  subst h
  rw [symmetrizationAt_of, ← orderingSum_factorial_inv, orderingSum_parallelChords, smul_add,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- On a circle of any name, two chords side by side and two crossing chords are different. -/
private theorem of_parallelChords_sub_of_crossedChords_ne_zero' (κ' : Unit → SiteKind)
    (h : κ' = fun _ => SiteKind.circle) :
    of ℚ κ' SmallDiagram.parallelChords - of ℚ κ' SmallDiagram.crossedChords ≠ 0 := by
  subst h
  exact of_parallelChords_sub_of_crossedChords_ne_zero ℚ

/-- With one label, the kinds of the target say that the one site is a circle. -/
private theorem update_circle :
    Function.update (fun _ : Unit => SiteKind.circledAsterisk) () SiteKind.circle =
      fun _ => SiteKind.circle :=
  funext fun _ => Function.update_self _ _ _

/-- Two struts with all four legs labelled: the symmetrization is two thirds of two chords side
by side plus one third of two crossing chords. -/
theorem labelSymmetrization_parallelChords :
    labelSymmetrization ℚ (fun _ : Unit => SiteKind.circledAsterisk) () rfl
      (of ℚ _ SmallDiagram.parallelChords) =
      (2 / 3 : ℚ) • of ℚ _ SmallDiagram.parallelChords +
        (1 / 3 : ℚ) • of ℚ _ SmallDiagram.crossedChords :=
  symmetrizationAt_parallelChords _ _ update_circle _ _

/-- The symmetrization of two struts is not the diagram of two chords side by side, in which
the legs are glued to the circle in their given order only. -/
theorem labelSymmetrization_parallelChords_ne :
    labelSymmetrization ℚ (fun _ : Unit => SiteKind.circledAsterisk) () rfl
      (of ℚ _ SmallDiagram.parallelChords) ≠ of ℚ _ SmallDiagram.parallelChords := by
  rw [labelSymmetrization_parallelChords]
  intro h
  refine of_parallelChords_sub_of_crossedChords_ne_zero' _ update_circle ?_
  linear_combination (norm := module) (-3 : ℚ) • h

/-- Two labels, the first of which is symmetrized: the edge between the two labels is sent to
itself, with one end on the new circle, and the second label is still a label. -/
theorem labelSymmetrization_mixedStrut :
    labelSymmetrization ℚ ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] (0 : Fin 2) rfl
      (of ℚ _ mixedStrut) = of ℚ _ mixedStrut ∧
    Function.update ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] (0 : Fin 2)
      SiteKind.circle = ![SiteKind.circle, SiteKind.circledAsterisk] :=
  ⟨labelSymmetrization_of_numLegs_le_two _ _ _ mixedStrut (by decide), by
    funext t
    fin_cases t <;> rfl⟩

end examples

end LabelSymmetrizationSanity

end Jacobi

end

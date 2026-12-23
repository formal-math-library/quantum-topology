import Canon.Diagram.Adequate.Sanity
import Canon.Diagram.PlusMinusAdequate
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Adequate

namespace Diagram

namespace PD

namespace PlusMinusAdequateSanity

open Example

section States

/-- The state of the empty set takes the `A`-smoothing everywhere, and the state of the set of
all crossings takes the `B`-smoothing everywhere. -/
theorem stateOfSet_empty_univ (D : PD) :
    D.stateOfSet ∅ = (fun _ => false) ∧ D.stateOfSet Finset.univ = fun _ => true := by
  constructor <;> funext c <;> simp [stateOfSet]

/-- The state of a single crossing differs from the all-`A` state at that crossing only, and the
state of its complement differs from the all-`B` state at that crossing only. -/
theorem stateOfSet_singleton_erase (D : PD) (a : D.Crossing) :
    D.stateOfSet {a} = Function.update (fun _ => false) a true ∧
      D.stateOfSet (Finset.univ.erase a) = Function.update (fun _ => true) a false := by
  constructor <;> funext c <;> by_cases h : c = a <;> simp [stateOfSet, Function.update, h]

end States

section Link

/-- Adequacy by counting circles is adequacy by state graphs: no crossing joins a circle of the
all-`A` state, or of the all-`B` state, to itself. -/
theorem isPlusMinusAdequate_iff_isAdequate (D : PD) : D.IsPlusMinusAdequate ↔ D.IsAdequate := by
  rw [IsAdequate, isAAdequate_iff_numCircles, isBAdequate_iff_numCircles, IsPlusMinusAdequate,
    and_comm]
  simp only [(stateOfSet_empty_univ D).1, (stateOfSet_empty_univ D).2,
    fun a => (stateOfSet_singleton_erase D a).1, fun a => (stateOfSet_singleton_erase D a).2]

end Link

section Examples

/-- The standard diagrams of the two trefoils are adequate. -/
theorem isPlusMinusAdequate_trefoil :
    trefoilLeft.IsPlusMinusAdequate ∧ trefoilRight.IsPlusMinusAdequate := by
  decide

/-- The standard diagram of the figure-eight knot is adequate. -/
theorem isPlusMinusAdequate_figureEight : figureEight.IsPlusMinusAdequate := by
  decide

/-- The standard diagram of the Hopf link is adequate. -/
theorem isPlusMinusAdequate_hopf : hopf.IsPlusMinusAdequate := by
  decide

/-- A diagram without crossings is adequate. -/
theorem isPlusMinusAdequate_unlink (k : ℕ) : (unlink k).IsPlusMinusAdequate :=
  ⟨fun a => a.elim0, fun a => a.elim0⟩

/-- The diagram of the unknot with one positive crossing is not adequate: resolving its crossing
one way gives two circles and the other way one circle, so it is adequate on one side only. -/
theorem not_isPlusMinusAdequate_kink : ¬ kink.IsPlusMinusAdequate := by
  decide

/-- The diagram of the unknot with one negative crossing is not adequate either; it fails on the
other side. -/
theorem not_isPlusMinusAdequate_kinkNeg : ¬ kinkNeg.IsPlusMinusAdequate := by
  decide

/-- The two state diagrams of the diagram of the unknot with one positive crossing: `D(∅)` has
two circles and `D(I)` has one. -/
theorem numCircles_stateOfSet_kink :
    kink.numCircles (kink.stateOfSet ∅) = 2 ∧ kink.numCircles (kink.stateOfSet Finset.univ) = 1 := by
  decide

/-- The state diagrams of the standard diagram of the left-handed trefoil: `D(∅)` has three
circles, each `D({a})` has two, `D(I)` has two and each `D(I \ {a})` has one. -/
theorem numCircles_stateOfSet_trefoilLeft :
    trefoilLeft.numCircles (trefoilLeft.stateOfSet ∅) = 3 ∧
      (∀ a, trefoilLeft.numCircles (trefoilLeft.stateOfSet {a}) = 2) ∧
        trefoilLeft.numCircles (trefoilLeft.stateOfSet Finset.univ) = 2 ∧
          ∀ a, trefoilLeft.numCircles (trefoilLeft.stateOfSet (Finset.univ.erase a)) = 1 := by
  decide

/-- The diagram of the unknot with two crossings in which one strand passes over the other is
not adequate. -/
theorem not_isPlusMinusAdequate_twoCrossingUnknot : ¬ twoCrossingUnknot.IsPlusMinusAdequate := by
  decide

end Examples

section Properties

/-- The mirror image of an adequate diagram is adequate. -/
theorem isPlusMinusAdequate_mirror (D : PD) :
    D.mirror.IsPlusMinusAdequate ↔ D.IsPlusMinusAdequate := by
  rw [isPlusMinusAdequate_iff_isAdequate, isPlusMinusAdequate_iff_isAdequate, isAdequate_mirror]

/-- Adequacy does not depend on the labelling of the crossings. -/
theorem isPlusMinusAdequate_of_iso {D D' : PD} (h : D.Iso D') (hD : D.IsPlusMinusAdequate) :
    D'.IsPlusMinusAdequate :=
  (isPlusMinusAdequate_iff_isAdequate D').mpr
    (AdequateSanity.isAdequate_of_iso h ((isPlusMinusAdequate_iff_isAdequate D).mp hD))

/-- A reduced alternating diagram is adequate. -/
theorem isPlusMinusAdequate_of_isAlternating_of_isReduced {D : PD} (ha : D.IsAlternating)
    (hr : D.IsReduced) : D.IsPlusMinusAdequate :=
  (isPlusMinusAdequate_iff_isAdequate D).mpr
    (AdequateSanity.isAdequate_of_isAlternating_of_isReduced ha hr)

end Properties

end PlusMinusAdequateSanity

end PD

end Diagram

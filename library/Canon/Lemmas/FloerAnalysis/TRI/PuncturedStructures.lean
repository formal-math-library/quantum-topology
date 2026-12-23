/-
The structures of the spaces of the punctured strip by name.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# The structures of the spaces of the punctured strip

The sections of the punctured strip are a subspace of a space of integrable functions.  The
structures of this space and of the space of the right-hand sides get names of their own here.
Files that use both spaces much take them as local instances; terms are shorter then.

## Main definitions

* `FloerAnalysis.Punctured.sectionGroup`, `FloerAnalysis.Punctured.sectionSpace`: the normed space
  of the sections.
* `FloerAnalysis.Punctured.valueGroup`, `FloerAnalysis.Punctured.valueSpace`: that of the right-hand
  sides.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ}

/-- The norm of the sections. -/
@[reducible] def sectionGroup (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (PuncturedSections d hC p) := inferInstance

/-- The normed space of the sections. -/
@[reducible] def sectionSpace (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @NormedSpace ℝ (PuncturedSections d hC p) _ (sectionGroup d hC p).toSeminormedAddCommGroup :=
  inferInstanceAs (NormedSpace ℝ (PuncturedSections d hC p))

/-- The seminorm of the sections. -/
@[reducible] def sectionSeminorm (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SeminormedAddCommGroup (PuncturedSections d hC p) :=
  (sectionGroup d hC p).toSeminormedAddCommGroup

/-- The group of the sections. -/
@[reducible] def sectionAddGroup (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommGroup (PuncturedSections d hC p) := (sectionGroup d hC p).toAddCommGroup

/-- The addition of the sections. -/
@[reducible] def sectionMonoid (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommMonoid (PuncturedSections d hC p) :=
  (sectionGroup d hC p).toAddCommGroup.toAddCommMonoid

/-- The topology of the sections. -/
@[reducible] def sectionTopology (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TopologicalSpace (PuncturedSections d hC p) :=
  (sectionGroup d hC p).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace
    |>.toTopologicalSpace

/-- The vector space of the sections. -/
@[reducible] def sectionModule (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @Module ℝ (PuncturedSections d hC p) _ (sectionGroup d hC p).toAddCommGroup.toAddCommMonoid :=
  (sectionSpace d hC p).toModule

/-- The norm of the right-hand sides. -/
@[reducible] def valueGroup (C : Finset ℝ) (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    NormedAddCommGroup (Lp (Fin d → ℂ) p (puncturedMeasure C)) := inferInstance

/-- The normed space of the right-hand sides. -/
@[reducible] def valueSpace (C : Finset ℝ) (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @NormedSpace ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C)) _
      (valueGroup C d p).toSeminormedAddCommGroup :=
  inferInstanceAs (NormedSpace ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C)))

/-- The group of the right-hand sides. -/
@[reducible] def valueAddGroup (C : Finset ℝ) (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommGroup (Lp (Fin d → ℂ) p (puncturedMeasure C)) := (valueGroup C d p).toAddCommGroup

/-- The addition of the right-hand sides. -/
@[reducible] def valueMonoid (C : Finset ℝ) (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AddCommMonoid (Lp (Fin d → ℂ) p (puncturedMeasure C)) :=
  (valueGroup C d p).toAddCommGroup.toAddCommMonoid

/-- The vector space of the right-hand sides. -/
@[reducible] def valueModule (C : Finset ℝ) (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @Module ℝ (Lp (Fin d → ℂ) p (puncturedMeasure C)) _
      (valueGroup C d p).toAddCommGroup.toAddCommMonoid := (valueSpace C d p).toModule

end FloerAnalysis.Punctured

/-
The category 2Cob^ext on finite sequences of circles and intervals.
-/
import Canon.Bordism.OpenClosed.Category
import Canon.Bordism.OpenClosed.Sequence
import Mathlib.CategoryTheory.InducedCategory

/-!
# The category `2Cob^ext`

A sequence with entries in `{0, 1}` stands for a disjoint union of circles (for `0`) and intervals
(for `1`); the morphisms of `2Cob^ext` are the classes of open-closed cobordisms between these
standard one-manifolds.

## Main definitions

* `OpenClosedWord.toCurve`: the one-manifold of a sequence.
* `OpenClosedWord.category`: the category `2Cob^ext`.
* `OpenClosedWord.forget`: the fully faithful functor to all compact oriented one-manifolds.
-/

open CategoryTheory

noncomputable section

namespace OpenClosedWord

/-- The one-manifold of a sequence. -/
def toCurve (w : OpenClosedWord) : CompactOrientedCurve := CompactOrientedCurve.ofSeq w.seq

/-- The category `2Cob^ext`: morphisms between two sequences are the classes of open-closed
cobordisms between their one-manifolds, composed by gluing.

See more: lauda-pfeiffer-open-closed-strings p.16
Convention: a single boundary label, which is not recorded; `f ≫ g` glues `f` before `g`. -/
instance category : Category.{1} OpenClosedWord :=
  inferInstanceAs (Category (InducedCategory CompactOrientedCurve toCurve))

/-- The functor to all compact oriented one-manifolds. -/
def forget : OpenClosedWord ⥤ CompactOrientedCurve := inducedFunctor toCurve

/-- The inclusion into all compact oriented one-manifolds is fully faithful. -/
def fullyFaithfulForget : forget.FullyFaithful := fullyFaithfulInducedFunctor toCurve

instance : forget.Full := fullyFaithfulForget.full

instance : forget.Faithful := fullyFaithfulForget.faithful

/-- The morphism of sequences given by a morphism of their one-manifolds. -/
def homMk {v w : OpenClosedWord} (f : v.toCurve ⟶ w.toCurve) : v ⟶ w :=
  fullyFaithfulForget.preimage f

end OpenClosedWord

import Canon.InfinityCat.ClassifyingDiagram
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The core of a quasicategory is a Kan complex
-/

universe u

open CategoryTheory

namespace Export

/-- The simplicial subset of the simplices with invertible edges of a quasicategory is a Kan
complex.  Fillers of outer horns with an invertible end edge are part of what is proved, not
assumed.

Catalogue: qt-thm-w-export-kancomplex-core -/
theorem kanComplex_core (S : SSet.{u}) [SSet.Quasicategory S] :
    SSet.KanComplex (InfinityCat.core S : SSet.{u}) :=
  sorry

end Export

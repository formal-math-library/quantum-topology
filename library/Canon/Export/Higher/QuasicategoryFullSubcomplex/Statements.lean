import Canon.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Full simplicial subsets of quasicategories
-/

universe u

open Simplicial

namespace Export

/-- The full simplicial subset of a quasicategory spanned by any set of vertices is a
quasicategory.

Catalogue: qt-thm-w-export-quasicategory-fullsubcomplex -/
theorem quasicategory_fullSubcomplex (X : SSet.{u}) [SSet.Quasicategory X] (S : Set (X _⦋0⦌)) :
    SSet.Quasicategory (InfinityCat.fullSubcomplex X S : SSet.{u}) :=
  sorry

end Export

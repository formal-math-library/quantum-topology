import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Functor
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Sections over the trivial torsors have a tensor product

The coCartesian sections of the family of modules over the trivial torsors form a symmetric monoidal
infinity-category.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.TrivialTorsors

variable (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The coCartesian sections over the trivial torsors form a symmetric monoidal
infinity-category. -/
theorem isSymmetricMonoidal_sectionsProj : IsSymmetricMonoidal (sectionsProj k H) := by
  have := quasicategory_dgAlgebra k
  exact (isCoCartesianFamily_moduleFamilyProj k).isSymmetricMonoidal_sections (resolutionsMap k H)

end DerivedGeometry.TrivialTorsors

end

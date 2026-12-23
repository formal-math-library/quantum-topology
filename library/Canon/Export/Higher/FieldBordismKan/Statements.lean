/-
The values of bordisms with fields are Kan complexes.
-/
import Canon.Export.Higher.FieldBordism
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Bordisms with fields form Kan complexes

Every value of the simplicial presheaf of bordisms with fields is a Kan complex.
-/

open CategoryTheory Opposite

namespace Export

/-- Let `D` be a type of fields on families of `d`-manifolds: a presheaf on their fibrewise open
embeddings, in particular any sheaf.  The simplicial presheaf of bordisms with fields in `D` takes
a Kan complex as its value at every index: every cartesian base of families, every finite pointed
set and every `d`-fold multisimplex.

Catalogue: qt-thm-w-export-kancomplex-fieldstructure -/
theorem kanComplex_fieldBordism (S : Manifold.StructuredSite) (d : ℕ)
    (D : (S.FEmb d)ᵒᵖ ⥤ Type)
    (x : ((ObjectProperty.FullSubcategory S.cartesian)ᵒᵖ × FinPointed) × (Multisimplex d)ᵒᵖ) :
    SSet.KanComplex ((fieldBordismSpace S d D).obj x) :=
  sorry

end Export

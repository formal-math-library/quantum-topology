import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Whiskering

/-!
# Isomorphisms of functors on full subcategories restrict

Stated over variables, the identification of the composite inclusion with the inclusion costs
nothing; on concrete functors the kernel would unfold them.

* `CategoryTheory.ObjectProperty.isoOfLE`
-/

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] {P Q : ObjectProperty C}

/-- An isomorphism of functors on a full subcategory restricts to a smaller one. -/
def isoOfLE (le : P ≤ Q) {F G : C ⥤ D} (e : Q.ι ⋙ F ≅ Q.ι ⋙ G) : P.ι ⋙ F ≅ P.ι ⋙ G :=
  Functor.isoWhiskerLeft (ιOfLE le) e

end CategoryTheory.ObjectProperty
